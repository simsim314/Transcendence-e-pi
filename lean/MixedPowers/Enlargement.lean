module

public import MixedPowers.Independence

public section

/-!
# Section 8. Counting the functions needed for all transforms

At frequency u the polynomial in the two substitution parameters is
homogeneous of degree s. Its s+1 coefficients are read on the line β=1.
Extending the expression to β=0 uses continuity. A single linear map
from copies of the projected row spaces now gives the dimension bound.
-/

namespace MixedPowers.Enlargement
open Fit Rows Specialization Finset Polynomial Module ShortArc Columns
open scoped Topology
noncomputable section
variable {d k L Y G : ℕ}

@[expose] def curve (c : Col d k) (z : ℂ) : ℂ[X] :=
  C (front c (Q z)) * (X*C z+1)^(weight c.1-copies c) *
    ((X*C z+1)*C (Eis.W (Q z)) + C 12 * (X*C θ))^(copies c)

theorem curve_eval (c : Col d k) (z a : ℂ) :
    (curve c z).eval a = shape c (Q z) (a*z+1) (a*θ) := by
  simp only [curve, eval_mul, eval_add, eval_C, eval_one, eval_X, eval_pow,
    shape_formula, copies]

theorem curve_deg (c : Col d k) (z : ℂ) : (curve c z).natDegree ≤ weight c.1 := by
  have h1 (x : ℂ) : (X*C x : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_mul_le (p := X) (q := C x)).trans (by simp)
  have h2 : (X*C z+1 : ℂ[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (h1 z) (by simp)
  have h3 : ((X*C z+1)*C (Eis.W (Q z)) + C 12 * (X*C θ) : ℂ[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le
      (natDegree_mul_le.trans (by simpa using h2))
      ((natDegree_C_mul_le _ _).trans (h1 θ))
  unfold curve
  apply natDegree_mul_le.trans
  refine (Nat.add_le_add (natDegree_C_mul_le _ _) (le_refl _)).trans ?_
  rw [natDegree_pow, natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h3)).trans
    (by simp [Nat.sub_add_cancel (copies_le c)])

theorem curve_expand (c : Col d k) (z a b : ℂ) :
    shape c (Q z) (a*z+b) (a*θ) =
    ∑ j : Fin (8*d), (a^j.val * b^(weight c.1-j.val)) * (curve c z).coeff j.val := by
  let f (t : ℂ) := shape c (Q z) (a*z+t) (a*θ)
  let g (t : ℂ) := ∑ j : Fin (8*d), (a^j.val * t^(weight c.1-j.val)) * (curve c z).coeff j.val
  have he (t : ℂ) (ht : t ≠ 0) : f t = g t := by
    have hh := homogeneous (k := k) (u := idx c.1) (h := c.2.2.val) c.2.1.isLt.le
      (Eis.U (Q z)) (Eis.V (Q z)) (Eis.W (Q z)) (a/t*z+1) (a/t*θ) t
    rw [degree_eq, show t*(a/t*z+1) = a*z+t by field_simp,
      show t*(a/t*θ) = a*θ by field_simp] at hh
    have hv : f t = t^weight c.1 * (curve c z).eval (a/t) := by
      rw [curve_eval]
      exact hh
    rw [hv]
    have hn : (curve c z).natDegree < 8*d := lt_of_le_of_lt (curve_deg c z) (weight_bound c.1)
    conv_lhs => rw [(curve c z).as_sum_range_C_mul_X_pow' hn, eval_finsetSum, mul_sum]
    unfold g
    rw [Fin.sum_univ_eq_sum_range (fun j => a^j * t^(weight c.1-j) * (curve c z).coeff j)]
    apply sum_congr rfl
    intro j _
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    by_cases hj : j ≤ weight c.1
    · rw [div_pow, pow_sub₀ _ ht hj]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt ((curve_deg c z).trans_lt (lt_of_not_ge hj))]
      ring
  by_cases hb : b = 0
  · subst b
    have hf : Continuous f := by unfold f; simp only [shape_formula]; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    have htt : f =ᶠ[𝓝[≠] (0:ℂ)] g := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact he t ht
    exact tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousAt.continuousWithinAt) (hg.continuousAt.continuousWithinAt) htt
  exact he b hb

abbrev Functions := UpperHalfPlane → ℂ

@[expose] def gen (w : Weights d k) (a b : ℂ) : Functions := fun z => phi w a b z
@[expose] def generators (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) : Set Functions :=
  {f | ∃ (w : Space r p Y) (a b : ℂ), f = gen w.val a b}
@[expose] def V (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) :=
  Submodule.span ℂ (generators r p Y)
@[expose] def original (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) :=
  (evaluate d k).domRestrict (Space r p Y)

theorem original_le (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) :
    (original r p Y).range ≤ V r p Y := by
  rintro _ ⟨w,rfl⟩
  apply Submodule.subset_span
  refine ⟨w,0,1,?_⟩
  funext z
  simp [original, evaluate, gen, phi, forms, H]

theorem original_rank (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) :
    finrank ℂ (original r p Y).range = finrank ℂ (Space r p Y) := by
  apply LinearMap.finrank_range_of_inj
  intro x y he
  exact Subtype.ext (injective d k he)

abbrev Source (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) :=
  (u : Fin d) → Fin (8*d) → LinearMap.range (project r p Y u)

@[expose] def assemble (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) :
    Source r p Y →ₗ[ℂ] Functions where
  toFun v z := ∑ u : Fin d, ∑ j : Fin (8*d), ∑ i : Within d k,
    (v u j).val i * (curve (u,i) z).coeff j.val
  map_add' := by intro x y; funext z; simp [add_mul, sum_add_distrib]
  map_smul' := by intro a x; funext z; simp [mul_sum, mul_assoc]

theorem included (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) : V r p Y ≤ (assemble r p Y).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,a,b,rfl⟩
  let v : Source r p Y := fun u j =>
    (a^j.val * b^(weight u - j.val)) • (project r p Y u).rangeRestrict w
  refine ⟨v,?_⟩
  funext z
  change (∑ u : Fin d, ∑ j : Fin (8*d), ∑ i : Within d k,
    (v u j).val i * (curve (u,i) z).coeff j.val) = forms w.val (Q z) (a*z+b) (a*θ)
  rw [forms, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [curve_expand, mul_sum]
  apply sum_congr rfl
  intro j _
  change (a^j.val * b^(weight u-j.val) * w.val (u,i)) * (curve (u,i) z).coeff j.val = _
  ring

theorem finite (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) : FiniteDimensional ℂ (V r p Y) :=
  Submodule.finiteDimensional_of_le (included r p Y)

theorem size (r : ℚ) (p : Var (G*Y) k L → ℤ) (hJ : 0 < Y*L) :
    finrank ℂ (V r p Y) ≤ 8*(G*Y) * (G * finrank ℂ (Space r p Y)) := by
  refine (Submodule.finrank_mono (included r p Y)).trans
    ((LinearMap.finrank_range_le (assemble r p Y)).trans ?_)
  unfold Source
  rw [finrank_pi_fintype]
  simp_rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (rank_sum r p hJ)

end
end MixedPowers.Enlargement
