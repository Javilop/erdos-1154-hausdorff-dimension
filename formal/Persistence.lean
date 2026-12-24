module

public import Arena
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite certificates for the persistent exclusion of late tests

A test of a path is local when a finite list of moves determines its truth.
Closing the list under the actual dependencies suffices to check exclusion
on a finite product of move alphabets. The same cutoff works for every path.
This is the finite mathematical step used in Proposition 10. Forcing and the
passage between models remain outside this file.
-/

@[expose] public section

namespace Erdos1154.Arena
open Finset

variable {I X : Type*} {r : I → I → Prop} {A : Offers I X}
    {alphabet : I → Finset X} {P : I → Finset I} {s : Finset I}
    {hit : (I → X) → Prop}

/-- Only entries in s are used in evaluating the test. -/
def Reads (s : Finset I) (hit : (I → X) → Prop) : Prop :=
  ∀ x y, (∀ j ∈ s, x j = y j) → (hit x ↔ hit y)

theorem reads_restrict (s : Finset I) (test : (↥s → X) → Prop) :
    Reads s (fun x => test (fun i => x i)) := by
  intro x y he
  have eq : (fun i : ↥s => x i) = (fun i : ↥s => y i) :=
    funext fun i => he i i.property
  exact iff_of_eq (congrArg test eq)

/-- A test computed from a finite prefix of digits has finite support when
each digit is read from finitely many moves. The length can vary by bucket. -/
theorem prefix_supports {Y : Type*} (digit : ℕ → (I → X) → Y)
    (localDigit : ∀ j, ∃ d : Finset I,
      ∀ x y, (∀ i ∈ d, x i = y i) → digit j x = digit j y)
    (len : ℕ → ℕ) (accept : (m : ℕ) → (Fin (len m) → Y) → Prop) :
    ∃ S : ℕ → Finset I, ∀ m, Reads (S m)
      (fun x => accept m (fun j => digit j x)) := by
  classical
  choose d hd using localDigit
  refine ⟨fun m => (range (len m)).biUnion d, ?_⟩
  intro m x y he
  have eq : (fun j : Fin (len m) => digit j x) = (fun j : Fin (len m) => digit j y) := by
    funext j
    exact hd j x y (fun i hi => he i (mem_biUnion.mpr ⟨j, mem_range.mpr j.isLt, hi⟩))
  exact iff_of_eq (congrArg (accept m) eq)

/-- P chooses a finite dependency list for every offer table. -/
def Dependencies (r : I → I → Prop) (A : Offers I X) (P : I → Finset I) : Prop :=
  ∀ i, (∀ j ∈ P i, r j i) ∧
    ∀ x y, (∀ j ∈ P i, x j = y j) → A i x = A i y

theorem choose_dependencies (based : ∀ i, Based r i (A i)) :
    ∃ P, Dependencies r A P := by
  unfold Based at based
  choose P hP using based
  exact ⟨P, hP⟩

/-- If there are moves, retain at least one of them as a source of padding
for total assignments. This also handles empty tests without assuming X inhabited. -/
structure Window (I : Type*) where
  moves : Finset I
  anchor : Nonempty I → moves.Nonempty

def Window.Closed (t : Window I) (P : I → Finset I) : Prop :=
  ∀ i ∈ t.moves, P i ⊆ t.moves

theorem close_support (wf : WellFounded r) (dep : Dependencies r A P) (s : Finset I) :
    ∃ t : Window I, s ⊆ t.moves ∧ t.Closed P := by
  classical
  have earlier : ∀ i, ∀ j ∈ P i, r j i := fun i => (dep i).1
  by_cases hs : s.Nonempty
  · obtain ⟨T, sub, hT⟩ := finite_closure wf P earlier s
    exact ⟨⟨T, fun _ => hs.mono sub⟩, sub, hT⟩
  by_cases h : Nonempty I
  · obtain ⟨i⟩ := h
    obtain ⟨T, sub, hT⟩ := finite_closure wf P earlier (insert i s)
    exact ⟨⟨T, fun _ => ⟨i, sub (mem_insert_self _ _)⟩⟩,
      fun _ h => sub (mem_insert_of_mem h), hT⟩
  · obtain ⟨T, sub, hT⟩ := finite_closure wf P earlier s
    exact ⟨⟨T, fun hi => (h hi).elim⟩, sub, hT⟩

/-- The finite product has one entry for each move, in its own alphabet. -/
abbrev Row (alphabet : I → Finset X) (t : Window I) :=
  (i : ↥t.moves) → ↥(alphabet i)

variable {t : Window I}

/-- Supply harmless padding outside the window. All tests below read inside it. -/
noncomputable def fill (z : Row alphabet t) (i : I) : X := by
  classical
  exact if h : i ∈ t.moves then (z ⟨i, h⟩).val
    else (z ⟨_, (t.anchor ⟨i⟩).choose_spec⟩).val

theorem fill_at (z : Row alphabet t) (i : I) (hi : i ∈ t.moves) :
    fill z i = (z ⟨i, hi⟩).val := by
  classical
  simp [fill, hi]

def LegalRow (A : Offers I X) (z : Row alphabet t) : Prop :=
  ∀ i ∈ t.moves, fill z i ∈ A i (fill z)

/-- A finite set of counterexamples, expressed using classical finite filtering. -/
noncomputable def badRows (A : Offers I X) (alphabet : I → Finset X)
    (t : Window I) (hit : (I → X) → Prop) : Finset (Row alphabet t) := by
  classical
  exact univ.filter fun z => LegalRow A z ∧ hit (fill z)

theorem mem_badRows (z : Row alphabet t) :
    z ∈ badRows A alphabet t hit ↔ LegalRow A z ∧ hit (fill z) := by
  classical
  simp [badRows]

/-- A concrete size bound on the finite search space for failed tests. -/
theorem row_bound (A : Offers I X) (alphabet : I → Finset X) (t : Window I)
    (hit : (I → X) → Prop) :
    (badRows A alphabet t hit).card ≤ ∏ i : ↥t.moves, (alphabet i).card := by
  classical
  simpa only [Row, Fintype.card_pi, Fintype.card_coe] using
    (badRows A alphabet t hit).card_le_univ

/-- Every bad row occurs on a genuinely hitting run. Conversely every run
matching the row forces the same verdict, regardless of the padding. -/
theorem row_iff_run (wf : WellFounded r) (dep : Dependencies r A P)
    (ne : ∀ i x, (A i x).Nonempty) (closed : t.Closed P)
    (sub : s ⊆ t.moves) (reads : Reads s hit) (z : Row alphabet t) :
    z ∈ badRows A alphabet t hit ↔
      ∃ x, Run A x ∧ hit x ∧ ∀ i ∈ t.moves, fill z i = x i := by
  rw [mem_badRows]
  constructor
  · rintro ⟨ok, bad⟩
    have based : ∀ i, Based r i (A i) := fun i => ⟨P i, dep i⟩
    have stable : ∀ i ∈ (↑t.moves : Set I), ∀ y, (∀ j ∈ (↑t.moves : Set I), fill z j = y j) →
        fill z i ∈ A i y := by
      intro i hi y eq
      rw [← (dep i).2 (fill z) y (fun j hj => eq j (closed i hi hj))]
      exact ok i hi
    obtain ⟨x, hx, eq⟩ := extend wf based ne (↑t.moves) (fill z) stable
    exact ⟨x, hx, (reads _ _ (fun j hj => eq j (sub hj))).mp bad, eq⟩
  · rintro ⟨x, hx, bad, eq⟩
    refine ⟨?_, (reads _ _ (fun j hj => eq j (sub hj))).mpr bad⟩
    intro i hi
    rw [eq i hi, (dep i).2 (fill z) x (fun j hj => eq j (closed i hi hj))]
    exact hx i

/-- Restrict a run to the row in a finite product of ambient alphabets. -/
theorem trace_row (small : ∀ i x, A i x ⊆ alphabet i) {x : I → X} (hx : Run A x)
    (t : Window I) : ∃ z : Row alphabet t, ∀ i ∈ t.moves, fill z i = x i := by
  let z : Row alphabet t := fun i => ⟨x i, small i x (hx i)⟩
  exact ⟨z, fun i hi => fill_at z i hi⟩

theorem no_hit_iff_empty (wf : WellFounded r) (dep : Dependencies r A P)
    (ne : ∀ i x, (A i x).Nonempty) (small : ∀ i x, A i x ⊆ alphabet i)
    (closed : t.Closed P) (sub : s ⊆ t.moves) (reads : Reads s hit) :
    (∀ x, Run A x → ¬ hit x) ↔ badRows A alphabet t hit = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro no z hz
    obtain ⟨x, hx, h, _⟩ := (row_iff_run wf dep ne closed sub reads z).mp hz
    exact no x hx h
  · intro no x hx h
    obtain ⟨z, eq⟩ := trace_row small hx t
    exact no z ((row_iff_run wf dep ne closed sub reads z).mpr ⟨x, hx, h, eq⟩)

/-- The finite certificate theorem for a single test. -/
theorem finite_certificate (wf : WellFounded r) (based : ∀ i, Based r i (A i))
    (ne : ∀ i x, (A i x).Nonempty) (small : ∀ i x, A i x ⊆ alphabet i)
    (reads : Reads s hit) :
    ∃ P, Dependencies r A P ∧ ∃ t : Window I, s ⊆ t.moves ∧ t.Closed P ∧
      ((∀ x, Run A x → ¬ hit x) ↔ badRows A alphabet t hit = ∅) := by
  obtain ⟨P, dep⟩ := choose_dependencies based
  obtain ⟨t, sub, closed⟩ := close_support wf dep s
  exact ⟨P, dep, t, sub, closed, no_hit_iff_empty wf dep ne small closed sub reads⟩

/-- The supports may grow with the bucket. Choose one dependency system and
one finite window per bucket, independently of the common cutoff. -/
theorem uniform_certificates (wf : WellFounded r) (based : ∀ i, Based r i (A i))
    (ne : ∀ i x, (A i x).Nonempty) (small : ∀ i x, A i x ⊆ alphabet i)
    (S : ℕ → Finset I) (test : ℕ → (I → X) → Prop)
    (reads : ∀ m, Reads (S m) (test m)) :
    ∃ P, Dependencies r A P ∧ ∃ T : ℕ → Window I,
      (∀ m, S m ⊆ (T m).moves ∧ (T m).Closed P) ∧
      ∀ m₀ : ℕ, (∀ x, Run A x → ∀ m ≥ m₀, ¬ test m x) ↔
        ∀ m ≥ m₀, badRows A alphabet (T m) (test m) = ∅ := by
  obtain ⟨P, dep⟩ := choose_dependencies based
  choose T hT using fun m => close_support wf dep (S m)
  have both := fun m => no_hit_iff_empty wf dep ne small (hT m).2 (hT m).1 (reads m)
  refine ⟨P, dep, T, hT, fun m₀ => ⟨?_, ?_⟩⟩
  · exact fun safe m hm => (both m).mp (fun x hx => safe x hx m hm)
  · exact fun empty x hx m hm => (both m).mpr (empty m hm) x hx

/-- Once certified, exclusion only requires legality at the entries in the
window. Neither well-foundedness nor a global run is needed for this direction. -/
theorem local_exclusion (dep : Dependencies r A P) (small : ∀ i x, A i x ⊆ alphabet i)
    (closed : t.Closed P) (sub : s ⊆ t.moves) (reads : Reads s hit)
    (empty : badRows A alphabet t hit = ∅)
    (x : I → X) (legal : ∀ i ∈ t.moves, x i ∈ A i x) : ¬ hit x := by
  let z : Row alphabet t := fun i => ⟨x i, small i x (legal i i.property)⟩
  have eq : ∀ i ∈ t.moves, fill z i = x i := fun i hi => fill_at z i hi
  intro bad
  apply Finset.eq_empty_iff_forall_notMem.mp empty z
  refine (mem_badRows z).mpr ⟨?_, (reads _ _ (fun j hj => eq j (sub hj))).mpr bad⟩
  intro i hi
  rw [eq i hi, (dep i).2 (fill z) x (fun j hj => eq j (closed i hi hj))]
  exact legal i hi

/-- An observation of a candidate may be different in each bucket. It only
has to obey the finitely many local tables for that bucket. Actual membership
implies a hit, and all large indices lie in certified buckets. -/
theorem eventual_miss {Z : Type*} (dep : Dependencies r A P)
    (small : ∀ i x, A i x ⊆ alphabet i)
    {S : ℕ → Finset I} {T : ℕ → Window I} {test : ℕ → (I → X) → Prop}
    (windows : ∀ m, S m ⊆ (T m).moves ∧ (T m).Closed P)
    (reads : ∀ m, Reads (S m) (test m)) {m₀ : ℕ}
    (empty : ∀ m ≥ m₀, badRows A alphabet (T m) (test m) = ∅)
    (observe : ℕ → Z → I → X)
    (legal : ∀ m ≥ m₀, ∀ z i, i ∈ (T m).moves → observe m z i ∈ A i (observe m z))
    (bucket : ℕ → ℕ) (late : ∃ n₀, ∀ n ≥ n₀, m₀ ≤ bucket n)
    (actual : ℕ → Z → Prop) (sound : ∀ n z, actual n z → test (bucket n) (observe (bucket n) z)) :
    ∃ n₀, ∀ z, ∀ n ≥ n₀, ¬ actual n z := by
  obtain ⟨n₀, hn⟩ := late
  refine ⟨n₀, fun z n h bad => ?_⟩
  exact local_exclusion dep small (windows (bucket n)).2 (windows (bucket n)).1
    (reads _) (empty _ (hn n h)) _ (legal _ (hn n h) z) (sound n z bad)

/-! ## Freezing a legal initial part of the order -/

noncomputable def splice (F : Set I) (z x : I → X) (i : I) : X := by
  classical
  exact if i ∈ F then z i else x i

theorem splice_eq {F : Set I} {z x : I → X} (he : ∀ i ∈ F, x i = z i) :
    splice F z x = x := by
  classical
  funext j
  by_cases hj : j ∈ F
  · simp [splice, hj, he j hj]
  · simp [splice, hj]

/-- Keep the same index set. At a frozen move only its prescribed value remains. -/
noncomputable def freeze (A : Offers I X) (F : Set I) (z : I → X) : Offers I X := by
  classical
  exact fun i x => if i ∈ F then {z i} else A i (splice F z x)

theorem freeze_based (based : ∀ i, Based r i (A i)) (F : Set I) (z : I → X) (i : I) :
    Based (fun j i => r j i ∧ j ∉ F) i (freeze A F z i) := by
  classical
  obtain ⟨S, earlier, same⟩ := based i
  refine ⟨S.filter (· ∉ F), fun j hj => ⟨earlier j (mem_filter.mp hj).1,
    (mem_filter.mp hj).2⟩, ?_⟩
  intro x y he
  by_cases hi : i ∈ F
  · simp [freeze, hi]
  · simp only [freeze, ite_eq_right hi]
    apply same
    intro j hj
    by_cases h : j ∈ F
    · simp [splice, h]
    · simpa only [splice, ite_eq_right h] using he j (mem_filter.mpr ⟨hj, h⟩)

theorem freeze_run (based : ∀ i, Based r i (A i)) {F : Set I} {z : I → X}
    (initial : ∀ i ∈ F, ∀ j, r j i → j ∈ F)
    (ok : ∀ i ∈ F, z i ∈ A i z) (x : I → X) :
    Run (freeze A F z) x ↔ Run A x ∧ ∀ i ∈ F, x i = z i := by
  classical
  constructor
  · intro hx
    have he : ∀ i ∈ F, x i = z i := by
      intro i hi
      simpa [freeze, hi] using hx i
    refine ⟨fun i => ?_, he⟩
    by_cases hi : i ∈ F
    · rw [he i hi, (based i).eq (x := x) (y := z) (fun j hj => he j (initial i hi j hj))]
      exact ok i hi
    · simpa [freeze, hi, splice_eq he] using hx i
  · rintro ⟨hx, he⟩ i
    by_cases hi : i ∈ F
    · simp [freeze, hi, he i hi]
    · simpa [freeze, hi, splice_eq he] using hx i

/-- A fixed prefix disappears from the supports of both the offers and the
test. The certificate concerns exactly those runs agreeing with the prefix. -/
theorem frozen_certificate (wf : WellFounded r) (based : ∀ i, Based r i (A i))
    (ne : ∀ i x, (A i x).Nonempty) (small : ∀ i x, A i x ⊆ alphabet i)
    {F : Set I} {z : I → X} (initial : ∀ i ∈ F, ∀ j, r j i → j ∈ F)
    (ok : ∀ i ∈ F, z i ∈ A i z) (reads : Reads s hit) :
    ∃ P, Dependencies (fun j i => r j i ∧ j ∉ F) (freeze A F z) P ∧
      ∃ t : Window I, (∀ i ∈ s, i ∉ F → i ∈ t.moves) ∧ t.Closed P ∧
       ((∀ x, Run A x → (∀ i ∈ F, x i = z i) → ¬ hit x) ↔
         badRows (freeze A F z) alphabet t (fun x => hit (splice F z x)) = ∅) := by
  classical
  have wf' : WellFounded (fun j i => r j i ∧ j ∉ F) :=
    Subrelation.wf (fun h => h.1) wf
  have ne' : ∀ i x, (freeze A F z i x).Nonempty := by
    intro i x
    by_cases h : i ∈ F
    · simp [freeze, h]
    · simpa [freeze, h] using ne i (splice F z x)
  have small' : ∀ i x, freeze A F z i x ⊆ alphabet i := by
    intro i x
    by_cases h : i ∈ F
    · simpa [freeze, h] using small i z (ok i h)
    · simpa [freeze, h] using small i (splice F z x)
  have reads' : Reads (s.filter (· ∉ F)) (fun x => hit (splice F z x)) := by
    intro x y he
    apply reads
    intro j hj
    by_cases h : j ∈ F
    · simp [splice, h]
    · simpa only [splice, ite_eq_right h] using he j (mem_filter.mpr ⟨hj, h⟩)
  obtain ⟨P, dep, t, sub, closed, cert⟩ :=
    finite_certificate wf' (freeze_based based F z) ne' small' reads'
  refine ⟨P, dep, t, fun i hi h => sub (mem_filter.mpr ⟨hi, h⟩), closed, ?_⟩
  rw [← cert]
  constructor
  · intro safe x hx
    obtain ⟨ha, he⟩ := (freeze_run based initial ok x).mp hx
    simpa only [splice_eq he] using safe x ha he
  · intro safe x hx he
    simpa only [splice_eq he] using safe x ((freeze_run based initial ok x).mpr ⟨hx, he⟩)

/-! ## From simultaneous strategies to uniform finite certificates -/

/-- The winning strategies for the groups are inputs. The combined thinning,
its width bound, existence of a run and all late finite certificates are outputs. -/
theorem simultaneous_certificates {W : Type*} {B : Offers I (Finset W)} {k q : I → ℕ}
    {D : ℕ → I → (I → Finset W) → Finset W}
    (wf : WellFounded r) (A : Offers I (Finset W))
    {alphabet : I → Finset (Finset W)} (small : ∀ i x, A i x ⊆ alphabet i)
    (S : ℕ → Finset I) (test : ℕ → (I → Finset W) → Prop)
    (reads : ∀ m, Reads (S m) (test m)) (group : ℕ → ℕ) (m₀ : ℕ)
    (bounds : ∀ i x, Bounded (A i x) ∧ 0 < width (A i x))
    (localB : ∀ i, Based r i (B i)) (localD : ∀ i j, Based r i (D j i))
    (keep : ∀ i x, B i x ⊆ A i x ∧ width (A i x) ≤ q i * width (B i x))
    (scale : ∀ i x, 0 < q i ∧ (2 * k i ≤ q i ∨ ∀ j < k i, D j i x = ∅))
    (cost : ∀ i x, ∀ j < k i, (D j i x).card * q i * q i ≤ width (A i x))
    (win : ∀ j x, Run A x →
      (∀ i, j = k i → x i ∈ B i x) →
      (∀ i, j < k i → D j i x ⊆ x i) →
      ∀ m ≥ m₀, group m = j → ¬ test m x) :
    ∃ C : Offers I (Finset W),
      (∀ i, Based r i (C i)) ∧
      (∀ i x, C i x ⊆ A i x ∧ (C i x).Nonempty ∧
        width (A i x) ≤ 2 * q i * width (C i x)) ∧
      (∃ x, Run C x) ∧ (∀ x, Run C x → ∀ m ≥ m₀, ¬ test m x) ∧
      ∃ P, Dependencies r C P ∧ ∃ T : ℕ → Window I,
        (∀ m, S m ⊆ (T m).moves ∧ (T m).Closed P) ∧
        ∀ m ≥ m₀, badRows C alphabet (T m) (test m) = ∅ := by
  obtain ⟨C, hc, good, runs, all⟩ := simultaneous_avoidance wf A
    (fun j x => ∀ m ≥ m₀, group m = j → ¬ test m x) bounds localB localD keep scale cost win
  have safe : ∀ x, Run C x → ∀ m ≥ m₀, ¬ test m x :=
    fun x hx m hm => all x hx (group m) m hm rfl
  have smallC : ∀ i x, C i x ⊆ alphabet i :=
    fun i x => (good i x).1.trans (small i x)
  obtain ⟨P, dep, T, windows, cert⟩ := uniform_certificates wf hc
    (fun i x => (good i x).2.1) smallC S test reads
  exact ⟨C, hc, good, runs, safe, P, dep, T, windows, (cert m₀).mp safe⟩

/-! ## Two obstructions to weaker formulations -/

/-- Move zero must be false. Every later move copies it. Testing move one
on its own produces a spurious bad row because the window omitted move zero. -/
theorem missing_dependency :
    ∃ (A : Offers ℕ Bool) (alphabet : ℕ → Finset Bool) (t : Window ℕ),
      (∀ i, Based (· < ·) i (A i)) ∧ (∀ i x, (A i x).Nonempty) ∧
      (∀ i x, A i x ⊆ alphabet i) ∧ t.moves = {1} ∧
      Reads t.moves (fun x : ℕ → Bool => x 1 = true) ∧
      (∀ x, Run A x → ¬ x 1 = true) ∧
      badRows A alphabet t (fun x => x 1 = true) ≠ ∅ ∧
      ¬ ∃ P, Dependencies (· < ·) A P ∧ t.Closed P := by
  let A : Offers ℕ Bool := fun i x => if i = 0 then {false} else {x 0}
  let alphabet : ℕ → Finset Bool := fun _ => univ
  let t : Window ℕ := ⟨{1}, fun _ => ⟨1, mem_singleton_self _⟩⟩
  have based : ∀ i, Based (· < ·) i (A i) := by
    intro i
    by_cases h : i = 0
    · exact ⟨∅, by simp, fun x y _ => by simp [A, h]⟩
    · refine ⟨{0}, ?_, ?_⟩
      · simpa using Nat.pos_of_ne_zero h
      · intro x y he
        simp [A, h, he 0 (mem_singleton_self 0)]
  have ne : ∀ i x, (A i x).Nonempty := by
    intro i x
    unfold A
    split <;> simp
  have small : ∀ i x, A i x ⊆ alphabet i := fun _ _ => subset_univ _
  have reads : Reads t.moves (fun x : ℕ → Bool => x 1 = true) := by
    intro x y he
    change x 1 = true ↔ y 1 = true
    rw [he 1 (mem_singleton_self 1)]
  have safe : ∀ x, Run A x → ¬ x 1 = true := by
    intro x hx
    have h₀ : x 0 = false := by simpa [A] using hx 0
    have h₁ : x 1 = x 0 := by simpa [A] using hx 1
    simp [h₁, h₀]
  have bad : badRows A alphabet t (fun x => x 1 = true) ≠ ∅ := by
    let z : Row alphabet t := fun _ => ⟨true, mem_univ true⟩
    have all (i : ℕ) : fill z i = true := by
      unfold fill
      split <;> rfl
    intro hempty
    apply Finset.eq_empty_iff_forall_notMem.mp hempty z
    refine (mem_badRows z).mpr ⟨?_, all 1⟩
    intro i hi
    have hi' : i = 1 := mem_singleton.mp hi
    simp [hi', A, all]
  refine ⟨A, alphabet, t, based, ne, small, rfl, reads, safe, bad, ?_⟩
  rintro ⟨P, dep, closed⟩
  exact bad ((no_hit_iff_empty Nat.lt_wfRel.wf dep ne small closed (Subset.refl _) reads).mp safe)

/-- First occurrence of a one. Even on the full binary tree, pointwise
eventual avoidance of finite tests need not have a common cutoff. -/
def firstOne (m : ℕ) (x : ℕ → Bool) : Prop :=
  x m = true ∧ ∀ k < m, x k = false

theorem pointwise_not_uniform :
    (∀ m, Reads (range (m + 1)) (firstOne m)) ∧
    (∀ x, ∃ m₀, ∀ m ≥ m₀, ¬ firstOne m x) ∧
    ¬ (∃ m₀, ∀ x, ∀ m ≥ m₀, ¬ firstOne m x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m x y he
    unfold firstOne
    rw [he m (mem_range.mpr (by omega))]
    apply and_congr_right
    intro _
    exact forall_congr' fun k => forall_congr' fun hk => by
      rw [he k (mem_range.mpr (by omega))]
  · intro x
    by_cases h : ∃ n, x n = true
    · obtain ⟨n, hn⟩ := h
      exact ⟨n + 1, fun m hm hfirst => by
        have hf := hfirst.2 n (by omega)
        simp [hn] at hf⟩
    · exact ⟨0, fun m _ hfirst => h ⟨m, hfirst.1⟩⟩
  · rintro ⟨m₀, h⟩
    exact h (fun i => decide (i = m₀)) m₀ le_rfl
      ⟨by simp, fun k hk => by simp [Nat.ne_of_lt hk]⟩

#print axioms reads_restrict
#print axioms prefix_supports
#print axioms choose_dependencies
#print axioms close_support
#print axioms fill_at
#print axioms mem_badRows
#print axioms row_bound
#print axioms row_iff_run
#print axioms trace_row
#print axioms no_hit_iff_empty
#print axioms finite_certificate
#print axioms uniform_certificates
#print axioms local_exclusion
#print axioms eventual_miss
#print axioms splice_eq
#print axioms freeze_based
#print axioms freeze_run
#print axioms frozen_certificate
#print axioms simultaneous_certificates
#print axioms missing_dependency
#print axioms pointwise_not_uniform

end Erdos1154.Arena
