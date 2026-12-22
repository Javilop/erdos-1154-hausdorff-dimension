module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos1154

/-- Two affine maps take values near the same targets at two separated
inputs. The slope and intercept are then close, with the scale loss made
explicit. -/
theorem inverse_diameter {u v u' v' x y a b r h : ℝ}
    (hx : |x| ≤ 1) (hs : h ≤ |x-y|) (h0 : 0 < h) (h1 : h ≤ 1)
    (hr : 0 ≤ r) (ha : |u*x+v-a| ≤ r) (ha' : |u'*x+v'-a| ≤ r)
    (hb : |u*y+v-b| ≤ r) (hb' : |u'*y+v'-b| ≤ r) :
    |u-u'| * h ≤ 4*r ∧ |v-v'| * h ≤ 6*r := by
  have hd : |u*x+v-(u'*x+v')| ≤ 2*r := by
    rw [two_mul]
    exact (abs_sub_le _ a _).trans (add_le_add ha ((abs_sub_comm a _).le.trans ha'))
  have he : |u*y+v-(u'*y+v')| ≤ 2*r := by
    rw [two_mul]
    exact (abs_sub_le _ b _).trans (add_le_add hb ((abs_sub_comm b _).le.trans hb'))
  have hu : |u-u'| * h ≤ 4*r := by
    apply (mul_le_mul_of_nonneg_left hs (abs_nonneg (u-u'))).trans
    rw [← abs_mul, abs_le]
    constructor <;> linarith [abs_le.mp hd, abs_le.mp he]
  refine ⟨hu, ?_⟩
  have hv : |v-v'| ≤ 2*r + |u-u'| := by
    have hg : |(u-u')*x| ≤ |u-u'| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hx
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hd, abs_le.mp hg]
  have hw := mul_le_mul_of_nonneg_right hv h0.le
  linarith [mul_le_mul_of_nonneg_left h1 hr]

theorem residue_inj {i j M : ℤ} (hm : 0 < M) (he : i % M = j % M)
    (h : |(i:ℝ)-(j:ℝ)| < (M:ℝ)) : i = j := by
  have hd : M ∣ j - i := (show Int.ModEq M i j from he).dvd
  have hlt : |i-j| < M := by exact_mod_cast h
  obtain ⟨k,hk⟩ := hd
  rcases lt_trichotomy k 0 with hneg|heq|hpos
  · have hh : k ≤ -1 := by omega
    linarith [(abs_lt.mp hlt).2, mul_le_mul_of_nonneg_left hh hm.le]
  · subst k
    simp at hk
    omega
  · have hh : 1 ≤ k := by omega
    linarith [(abs_lt.mp hlt).1, mul_le_mul_of_nonneg_left hh hm.le]

/-- Endpoints are included, so both adjacent cells may represent a boundary point. -/
def closedCell (δ : ℝ) (i : ℤ) (x : ℝ) : Prop := i * δ ≤ x ∧ x ≤ (i+1 : ℝ) * δ

theorem cell_residue_inj {i j M : ℤ} {δ h x y r : ℝ}
    (hδ : 0 < δ) (hh : 0 < h)
    (hi : closedCell δ i x) (hj : closedCell δ j y)
    (hd : |x-y| * h ≤ 6*r)
    (hb : 6*r + δ*h < (M:ℝ) * (δ*h)) (hm : 0 < M) (he : i % M = j % M) : i = j := by
  apply residue_inj hm he
  apply lt_of_mul_lt_mul_right _ (mul_pos hδ hh).le
  apply lt_of_le_of_lt _ hb
  have h₀ : |(i:ℝ)-(j:ℝ)| * δ ≤ |x-y| + δ := by
    conv_lhs => rhs; rw [← abs_of_pos hδ]
    rw [← abs_mul, abs_le]
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2, abs_le.mp (le_refl |x-y|)]
  linarith [mul_le_mul_of_nonneg_right h₀ hh.le]

/-- The actual two-hit condition on a square, with targets thickened by r.
The witnesses may be on the boundary of the closed square. -/
def doubleHit (T : Finset ℝ) (δ r x y : ℝ) (c : ℤ × ℤ) : Prop :=
  ∃ w : (ℝ × ℝ) × (ℝ × ℝ), w.1.1 ∈ T ∧ w.1.2 ∈ T ∧
    closedCell δ c.1 w.2.1 ∧ closedCell δ c.2 w.2.2 ∧
    |w.2.1*x+w.2.2-w.1.1| ≤ r ∧ |w.2.1*y+w.2.2-w.1.2| ≤ r

/-- Uniform two-hit bound. Label a square by its two targets and its
two coordinates modulo M. Equal labels imply coincidence of both cells.
Taking r proportional to δ gives M of order 1/h. -/
theorem double_hit_bound (T : Finset ℝ) (A : Finset (ℤ × ℤ))
    {δ r x y h : ℝ} {M : ℤ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (hx : |x| ≤ 1) (hs : h ≤ |x-y|) (h0 : 0 < h) (h1 : h ≤ 1)
    (hm : 0 < M) (hb : 6*r + δ*h < (M:ℝ) * (δ*h))
    (passes : ∀ c ∈ A, doubleHit T δ r x y c) :
    A.card ≤ T.card ^ 2 * M.toNat ^ 2 := by
  classical
  let w (c : ↥A) := Classical.choose (passes c c.property)
  have hw (c : ↥A) : (w c).1.1 ∈ T ∧ (w c).1.2 ∈ T ∧
      closedCell δ c.val.1 (w c).2.1 ∧ closedCell δ c.val.2 (w c).2.2 ∧
      |(w c).2.1*x+(w c).2.2-(w c).1.1| ≤ r ∧ |(w c).2.1*y+(w c).2.2-(w c).1.2| ≤ r :=
    Classical.choose_spec (passes c c.property)
  let f (c : ↥A) := ((w c).1, c.val.1 % M, c.val.2 % M)
  let U := Finset.Ico (0 : ℤ) M
  have res (j : ℤ) : j % M ∈ U :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩
  have hin : Set.MapsTo f (↑A.attach) (↑((T ×ˢ T) ×ˢ (U ×ˢ U))) := by
    intro c _
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(hw c).1,(hw c).2.1⟩,
      Finset.mem_product.mpr ⟨res _,res _⟩⟩
  have hfaith : Set.InjOn f (↑A.attach) := by
    intro c _ c' _ he
    have same := congrArg Prod.fst he
    change (w c).1 = (w c').1 at same
    have hxres : c.val.1 % M = c'.val.1 % M := congrArg (fun z => z.2.1) he
    have hyres : c.val.2 % M = c'.val.2 % M := congrArg (fun z => z.2.2) he
    obtain ⟨_,_,hi,hj,ha,hb'⟩ := hw c
    obtain ⟨_,_,hi',hj',ha',hb''⟩ := hw c'
    rw [same] at ha hb'
    obtain ⟨hu,hv⟩ := inverse_diameter hx hs h0 h1 hr ha ha' hb' hb''
    exact Subtype.ext (Prod.ext (cell_residue_inj hδ h0 hi hi' (hu.trans (by linarith)) hb hm hxres)
      (cell_residue_inj hδ h0 hj hj' hv hb hm hyres))
  have hcard := Finset.card_le_card_of_injOn f hin hfaith
  simpa only [Finset.card_attach, U, Finset.card_product, Int.card_Ico, sub_zero, sq] using hcard

end Erdos1154

#print axioms Erdos1154.inverse_diameter
#print axioms Erdos1154.residue_inj
#print axioms Erdos1154.cell_residue_inj
#print axioms Erdos1154.double_hit_bound
