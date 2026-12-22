module

public import FiniteCore

/-!
# The one-tree reading argument for problem 1154

A tree gives a finite successor family at every live node. Histories are
stored newest entry first. A level-dependent alphabet can be tagged by
the level and embedded in one type W. Since all trees considered here
are thinnings, no new options need to be introduced.

The abstract input is a dense open predicate on pointed subtrees. In
the forcing application this is the set of conditions deciding a name
for a member of a fixed ground set. This file is about trees, not a
formal construction of generic extensions.
-/

@[expose] public section

namespace Erdos1154.Reading
open Finset

abbrev Node (W : Type*) := List (Finset W)
abbrev Tree (W : Type*) := Node W → Finset (Finset W)

variable {W : Type*} {T U V : Tree W} {s t u : Node W} {a : Finset W}

/-- The subtree pointed at s includes its root and all nodes reached by legal moves. -/
inductive Live (T : Tree W) (s : Node W) : Node W → Prop
  | start : Live T s s
  | next {t : Node W} {a : Finset W} : Live T s t → a ∈ T t → Live T s (a :: t)

theorem Live.trans (h : Live T s t) (h' : Live T t u) : Live T s u := by
  induction h' with
  | start => exact h
  | next _ ha ih => exact ih.next ha

theorem Live.length_le (h : Live T s t) : s.length ≤ t.length := by
  induction h with
  | start => exact le_rfl
  | next _ _ ih => exact Nat.le_succ_of_le ih

theorem Live.first (h : Live T s t) :
    t = s ∨ ∃ a ∈ T s, Live T (a :: s) t := by
  induction h with
  | start => exact .inl rfl
  | @next t a _ ha ih =>
    right
    rcases ih with rfl | ⟨b, hb, h'⟩
    · exact ⟨a, ha, .start⟩
    · exact ⟨b, hb, h'.next ha⟩

theorem Live.deep (h : Live T s t) (hT : ∀ u, Live T s u → 0 < width (T u)) (m : ℕ) :
    ∃ u, Live T t u ∧ m ≤ u.length := by
  induction m with
  | zero => exact ⟨t, .start, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨u, h₁, h₂⟩ := ih
    obtain ⟨b, hb⟩ := width_pos_nonempty (hT u (h.trans h₁))
    exact ⟨b :: u, h₁.next hb, Nat.succ_le_succ h₂⟩

def Sub (U T : Tree W) (s : Node W) : Prop :=
  ∀ t, Live U s t → U t ⊆ T t

theorem Live.map (h : Live U s t) (hU : Sub U T s) : Live T s t := by
  induction h with
  | start => exact .start
  | next h ha ih => exact ih.next (hU _ h ha)

theorem Sub.down (h : Sub U T s) (ht : Live U s t) : Sub U T t :=
  fun _ hu => h _ (ht.trans hu)

theorem Sub.trans (h : Sub U T s) (h' : Sub T V s) : Sub U V s :=
  fun _ ht => Finset.Subset.trans (h _ ht) (h' _ (ht.map h))

/-- Two to the power (1 − 1/d)B, with the exponent
rounded up to an integer. Requiring these bounds for each d eventually
is exactly the liminf lower bound in the paper. -/
def target (B : ℕ → ℕ) (d k : ℕ) := 2 ^ (B k - B k / d)

variable {B : ℕ → ℕ} {n : ℕ}

/-- The positivity clause excludes terminal nodes even at small levels. -/
structure Condition (B : ℕ → ℕ) (s : Node W) (T : Tree W) : Prop where
  bounded : ∀ t, Live T s t → Bounded (T t)
  pos : ∀ t, Live T s t → 0 < width (T t)
  rate : ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ t, Live T s t → K ≤ t.length →
    target B d t.length ≤ width (T t)

theorem Condition.down (h : Condition B s T) (ht : Live T s t) : Condition B t T where
  bounded u hu := h.bounded u (ht.trans hu)
  pos u hu := h.pos u (ht.trans hu)
  rate d hd := by
    obtain ⟨k, hk⟩ := h.rate d hd
    exact ⟨k, fun u hu => hk u (ht.trans hu)⟩

/-- At sufficiently late levels losing one binary digit is harmless. -/
theorem target_slack {d k : ℕ} (hd : 0 < d) (hk : d ≤ B k) :
    2 * target B d k ≤ target B (d * 2) k := by
  have hp := Nat.div_pos hk hd
  have hl := Nat.div_le_self (B k) d
  unfold target
  rw [Nat.mul_comm, ← Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

theorem Condition.retain (h : Condition B s T)
    (grow : ∀ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, c ≤ B k)
    (inc : Sub U T s) (keep : ∀ t, Live U s t → width (T t) ≤ 2 * width (U t)) :
    Condition B s U where
  bounded t h₁ := (h.bounded _ (h₁.map inc)).of_subset (inc t h₁)
  pos t h₁ := by
    have := h.pos _ (h₁.map inc)
    have := keep t h₁
    omega
  rate d hd := by
    obtain ⟨i, hi⟩ := h.rate (d * 2) (by omega)
    obtain ⟨j, hj⟩ := grow d
    refine ⟨max i j, fun t ht hlen => ?_⟩
    have he := hi t (ht.map inc) ((max_le_iff.mp hlen).1)
    have hf := target_slack hd (hj _ (max_le_iff.mp hlen).2)
    have := keep t ht
    omega

/-- The allowed threshold in terms of an integral successor width. -/
noncomputable def cut (n : ℕ) (B : ℕ → ℕ) (T : Tree W) (t : Node W) :=
  min ((width (T t) + 1) / 2) (target B (8 * (n + 1)) t.length)

def Keep (n : ℕ) (B : ℕ → ℕ) (T : Tree W) (t : Node W)
    (R : Finset (Finset W)) : Prop :=
  R ⊆ T t ∧ (t.length < n → R = T t) ∧ (n ≤ t.length → cut n B T t ≤ width R)

theorem Keep.pos {R : Finset (Finset W)} (h : Keep n B T s R) (hT : 0 < width (T s)) :
    0 < width R := by
  by_cases hn : s.length < n
  · rw [h.2.1 hn]
    exact hT
  · have hq : 0 < target B (8 * (n + 1)) s.length := Nat.pow_pos (by decide)
    exact lt_of_lt_of_le (lt_min (by omega) hq) (h.2.2 (by omega))

def Pure (n : ℕ) (B : ℕ → ℕ) (T U : Tree W) (s : Node W) : Prop :=
  ∀ t, Live U s t → Keep n B T t (U t)

theorem Pure.sub (h : Pure n B T U s) : Sub U T s := fun t ht => (h t ht).1

def DenseOpen (B : ℕ → ℕ) (D : Node W → Tree W → Prop) : Prop :=
  (∀ s T, Condition B s T →
    ∃ t U, Live T s t ∧ Sub U T t ∧ Condition B t U ∧ D t U) ∧
  (∀ s T, D s T → ∀ t U, Live T s t → Sub U T t → Condition B t U → D t U)

/-- Readability is witnessed by a single uniform finite depth. -/
def Reads (n : ℕ) (B : ℕ → ℕ) (T : Tree W) (D : Node W → Tree W → Prop)
    (s : Node W) : Prop :=
  ∃ U L, Condition B s U ∧ Pure n B T U s ∧
    ∀ t, Live U s t → L ≤ t.length → D t U

/-- Indexing by the first option after s makes the pasted subtrees disjoint. -/
noncomputable def graft (s : Node W) (R : Finset (Finset W))
    (F : Finset W → Tree W) (t : Node W) : Finset (Finset W) :=
  if t.length = s.length then R else F ((t.reverse[s.length]?).getD ∅) t

theorem graft_root (R : Finset (Finset W)) (F : Finset W → Tree W) :
    graft s R F s = R := by simp [graft]

theorem Live.index (h : Live U (a :: s) t) : t.reverse[s.length]? = some a := by
  induction h with
  | start =>
    rw [List.reverse_cons]
    have := List.getElem?_concat_length (l := s.reverse) (a := a)
    simpa only [List.length_reverse] using this
  | next h _ ih =>
    rw [List.reverse_cons, List.getElem?_append_left]
    · exact ih
    · rw [List.length_reverse]
      exact Nat.lt_of_succ_le (by simpa only [List.length_cons] using h.length_le)

theorem graft_eq (R : Finset (Finset W)) (F : Finset W → Tree W)
    (h : Live U (a :: s) t) : graft s R F t = F a t := by
  have ht := h.length_le
  rw [List.length_cons] at ht
  simp [graft, show t.length ≠ s.length by omega, h.index]

theorem graft_cases {R : Finset (Finset W)} {F : Finset W → Tree W}
    (h : Live (graft s R F) s t) :
    t = s ∨ ∃ a ∈ R, Live (F a) (a :: s) t := by
  rcases h.first with h | ⟨b, hb, h'⟩
  · exact .inl h
  · rw [graft_root] at hb
    exact .inr ⟨b, hb, h'.map (fun _ hl => (graft_eq R F hl).subset)⟩

variable {D : Node W → Tree W → Prop}

theorem paste (hT : Condition B s T) (hD : DenseOpen B D)
    (R : Finset (Finset W)) (hk : Keep n B T s R)
    (h : ∀ a ∈ R, Reads n B T D (a :: s)) : Reads n B T D s := by
  classical
  have ch : ∀ a, ∃ U L, a ∈ R → Condition B (a :: s) U ∧ Pure n B T U (a :: s) ∧
      ∀ t, Live U (a :: s) t → L ≤ t.length → D t U := by
    intro a
    by_cases ha : a ∈ R
    · obtain ⟨U, L, hs⟩ := h a ha
      exact ⟨U, L, fun _ => hs⟩
    · exact ⟨T, 0, fun hbad => (ha hbad).elim⟩
  choose F l hf using ch
  let V := graft s R F
  have vp : Pure n B T V s := by
    intro t ht
    rcases graft_cases ht with rfl | ⟨a, ha, hl⟩
    · simpa only [V, graft_root] using hk
    · rw [show V t = F a t from graft_eq R F hl]
      exact (hf a ha).2.1 _ hl
  have vc : Condition B s V := by
    constructor
    · exact fun t ht => (hT.bounded _ (ht.map vp.sub)).of_subset (vp.sub _ ht)
    · exact fun t ht => (vp t ht).pos (hT.pos _ (ht.map vp.sub))
    · intro d hd
      have each : ∀ a, ∃ k, a ∈ R → ∀ u, Live (F a) (a :: s) u → k ≤ u.length →
          target B d u.length ≤ width (F a u) := by
        intro a
        by_cases ha : a ∈ R
        · obtain ⟨k, hrate⟩ := (hf a ha).1.rate d hd
          exact ⟨k, fun _ => hrate⟩
        · exact ⟨0, fun bad => (ha bad).elim⟩
      choose K hK using each
      refine ⟨max (s.length+1) (R.sup K), fun t ht hl => ?_⟩
      rcases graft_cases ht with rfl | ⟨a, ha, hx⟩
      · omega
      · rw [show V t = F a t from graft_eq R F hx]
        exact hK a ha t hx ((le_sup ha).trans (max_le_iff.mp hl).2)
  refine ⟨V, max (s.length+1) (R.sup l), vc, vp, fun t ht hl => ?_⟩
  rcases graft_cases ht with rfl | ⟨a, ha, hx⟩
  · omega
  · have hd := (hf a ha).2.2 t hx ((le_sup ha).trans (max_le_iff.mp hl).2)
    apply hD.2 t (F a) hd t V .start _ (vc.down ht)
    obtain ⟨b, hb, h'⟩ : ∃ b ∈ V s, Live V (b :: s) t := ht.first.resolve_left (by
      intro he; subst t; omega)
    have hba : b = a := Option.some.inj (h'.index.symm.trans hx.index)
    subst b
    exact fun _ hu => (graft_eq R F (h'.trans hu)).subset

/-- The subadditive width leaves at least half the old width on the
other side of each unsuccessful marking step. -/
theorem leftover {A : Finset (Finset W)} (hA : Bounded A)
    (p : Finset W → Prop) [DecidablePred p]
    (h : width (A.filter p) < (width A + 1) / 2) :
    width A ≤ 2 * width (A.filter fun a => ¬p a) := by
  classical
  have hw := width_union (hA.of_subset (filter_subset p A))
    (hA.of_subset (filter_subset (fun a => ¬p a) A))
  rw [filter_union_filter_not_eq] at hw
  omega

/-- Below a sufficiently late node of any deciding subtree, the
whole remaining subtree is already pure relative to the old tree. -/
theorem late_decision (hD : DenseOpen B D) (hs : n ≤ s.length)
    (sub : Sub U T s) (hU : Condition B s U) (dec : D s U) :
    ∃ t, Live U s t ∧ Reads n B T D t := by
  obtain ⟨K, hK⟩ := hU.rate (8 * (n + 1)) (by omega)
  obtain ⟨t, ht, ht'⟩ := (Live.start (T := U) (s := s)).deep hU.pos K
  refine ⟨t, ht, U, 0, hU.down ht, ?_, ?_⟩
  · intro u hu
    have hu' := ht.trans hu
    have hlen := hu'.length_le
    exact ⟨sub u hu', fun hsmall => by omega, fun _ =>
      (min_le_right _ _).trans (hK u hu' (ht'.trans hu.length_le))⟩
  · exact fun u hu _ => hD.2 s U dec u U (ht.trans hu) (fun _ _ => Subset.refl _)
      (hU.down (ht.trans hu))

/-- The marking argument. Use actual readability as the marker, so no
iteration of an inductive definition beyond finite ranks is required. -/
theorem read_above (hT : Condition B s T)
    (grow : ∀ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, c ≤ B k)
    (hD : DenseOpen B D) (hs : n ≤ s.length) : Reads n B T D s := by
  classical
  by_contra bad
  let mark : Node W → Finset W → Prop := fun t a => Reads n B T D (a :: t)
  let U : Tree W := fun t => (T t).filter fun a => ¬mark t a
  have inc : Sub U T s := fun t _ => filter_subset _ _
  have none : ∀ t, Live U s t → ¬ Reads n B T D t := by
    intro t ht
    cases ht with
    | start => exact bad
    | next _ ha => exact (mem_filter.mp ha).2
  have hU : Condition B s U := by
    apply hT.retain grow inc
    intro t ht
    have hTT := hT.down (ht.map inc)
    apply leftover (hT.bounded t (ht.map inc)) (mark t)
    by_contra! h
    have ht' := hs.trans ht.length_le
    exact none t ht (paste hTT hD ((T t).filter (mark t))
      ⟨filter_subset _ _, fun hh => by omega, fun _ => (min_le_left _ _).trans h⟩
      (fun a ha => (mem_filter.mp ha).2))
  obtain ⟨t, V, ht, sub, hV, dec⟩ := hD.1 s U hU
  obtain ⟨u, hu, yes⟩ := late_decision hD (hs.trans ht.length_le)
    (sub.trans (inc.down ht)) hV dec
  exact none u (ht.trans (hu.map sub)) yes

/-- A dense open set uniformly reached by a single pure strengthening.
All successor families strictly below level n are unchanged. At and
above n the estimate is the one-step estimate from the paper. -/
theorem pure_reading (n : ℕ) (hT : Condition B s T)
    (grow : ∀ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, c ≤ B k)
    (hD : DenseOpen B D) : Reads n B T D s := by
  suffices ∀ (i : ℕ) (s : Node W), n ≤ s.length + i →
      Condition B s T → Reads n B T D s from this n s (by omega) hT
  intro i
  induction i with
  | zero =>
    intro t ht hc
    exact read_above hc grow hD (by omega)
  | succ i ih =>
    intro t ht hc
    by_cases h : n ≤ t.length
    · exact read_above hc grow hD h
    · apply paste hc hD (T t) ⟨Subset.refl _, fun _ => rfl, fun hn => (h hn).elim⟩
      intro a ha
      apply ih (a :: t) _ (hc.down (Live.start.next ha))
      simp only [List.length_cons]
      omega


/-- The finite list of all live histories at a specified distance from s. -/
noncomputable def front (U : Tree W) (s : Node W) : ℕ → Finset (Node W) := by
  classical
  exact Nat.rec {s} fun _ last => last.biUnion fun t => (U t).image fun a => a :: t

theorem mem_front {m : ℕ} : t ∈ front U s m ↔ Live U s t ∧ t.length = s.length + m := by
  classical
  induction m generalizing t with
  | zero =>
    change t ∈ ({s} : Finset (Node W)) ↔ _
    simp only [mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl
      exact ⟨.start, rfl⟩
    · rintro ⟨hh, he⟩
      rcases hh.first with rfl | ⟨a, _, ht⟩
      · rfl
      · have := ht.length_le
        simp only [List.length_cons] at this
        omega
  | succ m ih =>
    change t ∈ (front U s m).biUnion (fun u => (U u).image fun a => a :: u) ↔ _
    simp only [mem_biUnion, mem_image, ih]
    constructor
    · rintro ⟨u, ⟨hu, he⟩, a, ha, rfl⟩
      exact ⟨hu.next ha, by simp only [List.length_cons]; omega⟩
    · rintro ⟨ht, he⟩
      cases ht with
      | start => omega
      | @next u a hu ha =>
        exact ⟨u, ⟨hu, by simp only [List.length_cons] at he; omega⟩, a, ha, rfl⟩

/-- A table with finite domain at exactly one depth and a value fixed on
each cylinder, for any dense set of persistent decisions. -/
theorem finite_table {X : Type*} (P : Node W → Tree W → X → Prop)
    (n : ℕ) (hT : Condition B s T)
    (grow : ∀ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, c ≤ B k)
    (dense : ∀ u V, Condition B u V →
      ∃ t U x, Live V u t ∧ Sub U V t ∧ Condition B t U ∧ P t U x)
    (persist : ∀ u V x, P u V x → ∀ t U, Live V u t → Sub U V t → Condition B t U →
      P t U x) :
    ∃ U m, Condition B s U ∧ Pure n B T U s ∧
      ∃ f : ↥(front U s m) → X, ∀ t : ↥(front U s m),
        ∀ u V, Live U t.val u → Sub V U u → Condition B u V → P u V (f t) := by
  have hd : DenseOpen B (fun t U => ∃ x, P t U x) := by
    constructor
    · intro u V hV
      obtain ⟨t, U, x, ht, hs, hc, hp⟩ := dense u V hV
      exact ⟨t, U, ht, hs, hc, x, hp⟩
    · rintro u V ⟨x, hx⟩ t U ht hs hc
      exact ⟨x, persist u V x hx t U ht hs hc⟩
  obtain ⟨U, L, hc, hp, decide⟩ := pure_reading n hT grow hd
  refine ⟨U, L, hc, hp, ?_⟩
  have fix : ∀ t : ↥(front U s L), ∃ x, P t.val U x := by
    intro t
    obtain ⟨ht, he⟩ := mem_front.mp t.property
    exact decide _ ht (by omega)
  choose f hf using fix
  exact ⟨f, fun t => persist t.val U (f t) (hf t)⟩

#print axioms target_slack
#print axioms Condition.retain
#print axioms paste
#print axioms leftover
#print axioms late_decision
#print axioms read_above
#print axioms pure_reading
#print axioms mem_front
#print axioms finite_table

end Erdos1154.Reading

