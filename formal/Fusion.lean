module

public import PureReading

/-!
# Fusion on a single coordinate

Flatten the individual strengthenings into one sequence and keep the
round number of each step. A round may contain many operations. Only
the number before a given row freezes enters the bound.

The assumptions in this file concern actual sequences of trees and
their one-step estimates. No assumption of existence of a lower bound,
preservation of the asymptotic rate, or survival of an infinite branch
is made. Passing from names in an iteration to these trees is outside
the scope of this file.
-/

@[expose] public section

namespace Erdos1154.Reading

variable {W : Type*} {B : ℕ → ℕ} {s t : Node W} {T U : Tree W}

/-- Increasing the denominator strengthens the threshold. -/
theorem target_mono {d e : ℕ} (hd : 0 < d) (he : d ≤ e) (B : ℕ → ℕ) (k : ℕ) :
    target B d k ≤ target B e k := by
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.div_le_div_left (a := B k) he hd
  omega

/-- Absorb any specified number of bits in a stronger threshold. -/
theorem budget {d k l : ℕ} (hd : 0 < d) (h : l * 2 * d ≤ B k) :
    2 ^ l * target B d k ≤ target B (d * 2) k := by
  have hp := (Nat.le_div_iff_mul_le hd).2 h
  have hl := Nat.div_le_self (B k) d
  unfold target
  rw [← Nat.pow_add, ← Nat.div_div_eq_div_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

def Negligible (L B : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ k ≥ K, L k * 2 * d ≤ B k

/-- The arithmetic of the paper's thinning lemma once the new
successor families have been selected. -/
theorem Condition.thin {L : ℕ → ℕ} (h : Condition B s T)
    (small : Negligible L B) (inc : Sub U T s)
    (loss : ∀ t, Live U s t → width (T t) ≤ 2 ^ L t.length * width (U t)) :
    Condition B s U where
  bounded t ht := (h.bounded _ (ht.map inc)).of_subset (inc t ht)
  pos t ht := by
    have hu := loss _ ht
    have hv := h.pos _ (ht.map inc)
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.mul_zero] at hu
    omega
  rate d hd := by
    obtain ⟨i, hi⟩ := h.rate (d * 2) (by omega)
    obtain ⟨j, hj⟩ := small d hd
    refine ⟨max i j, fun t ht he => ?_⟩
    have h₁ := hi t (ht.map inc) (max_le_iff.mp he).1
    have h₂ := budget hd (hj _ (max_le_iff.mp he).2)
    exact Nat.le_of_mul_le_mul_left ((h₂.trans h₁).trans (loss _ ht)) (Nat.pow_pos (by decide))

/-- The per-coordinate data at all steps after activation. -/
structure Sequence (B : ℕ → ℕ) (s : Node W) where
  tree : ℕ → Tree W
  round : ℕ → ℕ
  stop : ℕ → ℕ
  grows : Monotone round
  freeze : ∀ k, k < round (stop k)
  small : Negligible stop B
  valid : ∀ j, Condition B s (tree j)
  step : ∀ j, Pure (round j) B (tree j) (tree (j+1)) s

namespace Sequence

variable (A : Sequence B s)

def limit : Tree W := fun t => A.tree (A.stop t.length) t

theorem row (h : ∀ i, Live (A.tree i) s t) (i j : ℕ) (hij : i ≤ j) :
    A.tree j t ⊆ A.tree i t := by
  induction j, hij using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ j _ ih => exact Finset.Subset.trans ((A.step j).sub t (h _)) ih

theorem stable (h : ∀ i, Live (A.tree i) s t) {j : ℕ} (hj : A.stop t.length ≤ j) :
    A.tree j t = A.limit t := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have he := (A.freeze t.length).trans_le (A.grows hj)
    exact ((A.step j t (h _)).2.1 he).trans ih

theorem below_all (h : ∀ i, Live (A.tree i) s t) (i : ℕ) : A.limit t ⊆ A.tree i t := by
  rcases le_total i (A.stop t.length) with h₁ | h₁
  · exact A.row h _ _ h₁
  · exact (A.stable h h₁).symm.subset

theorem all_live (ht : Live A.limit s t) : ∀ i, Live (A.tree i) s t := by
  induction ht with
  | start => exact fun _ => .start
  | next _ ha ih => exact fun i => (ih i).next (A.below_all ih i ha)

theorem sub (i : ℕ) : Sub A.limit (A.tree i) s := fun _ h => A.below_all (A.all_live h) i

/-- Start the accounting at an arbitrary later step. This is important
because counting from activation alone only retains a fixed fraction. -/
theorem accumulated {d : ℕ} (ht : Live A.limit s t) (hd : 0 < d) {r : ℕ}
    (cap : d ≤ 8 * (A.round r + 1)) (h : target B d t.length ≤ width (A.tree r t))
    (l : ℕ) : target B d t.length ≤ 2 ^ l * width (A.tree (r + l) t) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    let j := r + l
    have ht' := A.all_live ht (j+1)
    have hstep := A.step j t ht'
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_assoc]
    by_cases hsh : t.length < A.round j
    · have hsame := hstep.2.1 hsh
      apply ih.trans
      apply Nat.mul_le_mul_left
      rw [hsame]
      exact Nat.le_mul_of_pos_left _ (by decide)
    · have hmin := hstep.2.2 (by omega)
      unfold cut at hmin
      rcases min_le_iff.mp hmin with hleft | hright
      · exact ih.trans (Nat.mul_le_mul_left _ (by change width (A.tree j t) ≤ 2 * width (A.tree (j+1) t); omega))
      · have hj : A.round r ≤ A.round j := A.grows (Nat.le_add_right _ _)
        have hcap : d ≤ 8 * (A.round j + 1) := by omega
        have hpos : 1 ≤ 2 ^ l := Nat.pow_pos (by decide)
        exact (target_mono hd hcap B _).trans (hright.trans
          (le_trans (by omega : width (A.tree (j+1) t) ≤ 2 * width (A.tree (j+1) t))
            (Nat.le_mul_of_pos_left _ hpos)))

/-- For d = 2 and r = 0 this gives the uniform half-rate bound as
soon as the initial three-quarter bound holds and the loss fits. -/
theorem transfer {d : ℕ} (ht : Live A.limit s t) (hd : 0 < d) {r : ℕ}
    (cap : d * 2 ≤ 8 * (A.round r + 1))
    (h : target B (d * 2) t.length ≤ width (A.tree r t))
    (loss : A.stop t.length * 2 * d ≤ B t.length) : target B d t.length ≤ width (A.limit t) := by
  have he := A.accumulated ht (by omega) cap h (A.stop t.length)
  rw [A.stable (A.all_live ht) (Nat.le_add_left _ _)] at he
  exact Nat.le_of_mul_le_mul_left ((budget hd loss).trans he) (Nat.pow_pos (by decide))

/-- The diagonal tree is a condition, below every tree in the sequence. -/
theorem fusion : Condition B s A.limit ∧ ∀ i, Sub A.limit (A.tree i) s := by
  refine ⟨?_, A.sub⟩
  constructor
  · intro t h
    exact (A.valid (A.stop t.length)).bounded t (A.all_live h _)
  · intro t h
    exact (A.valid (A.stop t.length)).pos t (A.all_live h _)
  · intro d hd
    let r := A.stop d
    have hcap : d * 2 ≤ 8 * (A.round r + 1) := by
      have : d < A.round r := A.freeze d
      omega
    obtain ⟨i, hi⟩ := (A.valid r).rate (d * 2) (by omega)
    obtain ⟨j, hj⟩ := A.small d hd
    refine ⟨max i j, fun t ht he => ?_⟩
    exact A.transfer ht hd hcap (hi t (A.all_live ht r) (max_le_iff.mp he).1)
      (hj _ (max_le_iff.mp he).2)

end Sequence


/-- Simultaneous dense-open reading for a single tree. The strengthening
is one fixed tree, and the level is uniform separately for every D i.
For this schedule we take just one operation per round. -/
theorem simultaneous (D : ℕ → Node W → Tree W → Prop)
    (hD : ∀ i, DenseOpen B (D i)) (hT : Condition B s T)
    (grow : ∀ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, c ≤ B k)
    (cost : Negligible (fun i => i + 1) B) :
    ∃ U, Condition B s U ∧ Sub U T s ∧
      ∀ i, ∃ l, ∀ t, Live U s t → l ≤ t.length → D i t U := by
  let C := {T : Tree W // Condition B s T}
  have pick : ∀ (i : ℕ) (V : C), ∃ (R : C) (l : ℕ), Pure i B V.val R.val s ∧
      ∀ t, Live R.val s t → l ≤ t.length → D i t R.val := by
    intro i V
    obtain ⟨R, l, hc, hp, hd⟩ := pure_reading i V.property grow (hD i)
    exact ⟨⟨R, hc⟩, l, hp, hd⟩
  choose F l hf using pick
  let S : ℕ → C := Nat.rec ⟨T, hT⟩ F
  let A : Sequence B s := {
    tree := fun i => (S i).val
    round := id
    stop := fun i => i+1
    grows := monotone_id
    freeze := fun i => Nat.lt_succ_self i
    small := cost
    valid := fun i => (S i).property
    step := fun i => (hf i (S i)).1 }
  obtain ⟨hc, hs⟩ := A.fusion
  refine ⟨A.limit, hc, hs 0, fun i => ⟨l i (S i), ?_⟩⟩
  intro t ht hl
  have he := (hf i (S i)).2 t (ht.map (hs (i+1))) hl
  exact (hD i).2 t (A.tree (i+1)) he t A.limit .start ((hs (i+1)).down ht) (hc.down ht)

#print axioms target_mono
#print axioms budget
#print axioms Condition.thin
#print axioms Sequence.stable
#print axioms Sequence.all_live
#print axioms Sequence.accumulated
#print axioms Sequence.transfer
#print axioms Sequence.fusion
#print axioms simultaneous

end Erdos1154.Reading

