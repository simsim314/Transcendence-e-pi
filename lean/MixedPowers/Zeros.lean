module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.Linarith

public section

/-!
# Dividing out known zeros

The removable value at the center comes from the local power series.
Everywhere else the function is an ordinary quotient. After removing the
zero at one we apply the Cauchy estimate at zero.
-/

namespace MixedPowers.Zeros
open Filter Metric Finset
open scoped Topology

theorem divide {f : ℂ → ℂ} {a : ℂ} {s : ℕ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hz : ∀ j < s, iteratedDeriv j f a = 0) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ ∀ z, f z = g z * (z-a)^s := by
  classical
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt (hf a)).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf a)).mpr hz)
  let G (z : ℂ) := if z = a then g z else f z / (z-a)^s
  have heq : g =ᶠ[𝓝 a] G := by
    filter_upwards [he] with z h
    by_cases hza : z = a
    · simp [G, hza]
    · simp only [G, ite_eq_right hza, h, smul_eq_mul,
        mul_div_cancel_left₀ _ (pow_ne_zero s (sub_ne_zero.mpr hza))]
  refine ⟨G, ?_, ?_⟩
  · intro z
    by_cases hza : z = a
    · subst z
      exact hg.congr heq
    · have hd : AnalyticAt ℂ (fun t => f t / (t-a)^s) z :=
        (hf z).div (by fun_prop) (pow_ne_zero s (sub_ne_zero.mpr hza))
      apply hd.congr
      filter_upwards [eventually_ne_nhds hza] with t ht
      simp only [G, ite_eq_right ht]
  · intro z
    by_cases hza : z = a
    · subst z
      simpa [G, smul_eq_mul, mul_comm] using he.self_of_nhds
    · simp [G, hza, div_mul_cancel₀ _ (pow_ne_zero s (sub_ne_zero.mpr hza))]

/-- The first possible nonzero derivative is multiplied just by the value
of the other factor. All lower derivatives are zero. -/
theorem leading_product {g h : ℂ → ℂ} {a : ℂ} {j : ℕ}
    (hg : AnalyticAt ℂ g a) (hh : AnalyticAt ℂ h a) (hh0 : h a ≠ 0)
    (hz : ∀ i < j, iteratedDeriv i (g*h) a = 0) :
    iteratedDeriv j (g*h) a = iteratedDeriv j g a * h a := by
  have ho := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg.mul hh)).mpr hz
  rw [analyticOrderAt_mul hg hh, analyticOrderAt_eq_zero.mpr (Or.inr hh0), add_zero] at ho
  have hlow := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).mp ho
  rw [iteratedDeriv_mul hg.contDiffAt hh.contDiffAt, sum_range_succ]
  rw [sum_eq_zero (fun i hi => by rw [hlow i (mem_range.mp hi), mul_zero, zero_mul])]
  simp

/-- If the first j derivatives vanish at zero, dividing out a zero at one
makes the next derivative small. The condition j ≤ R absorbs the factorial. -/
theorem two_centers {f : ℂ → ℂ} {s j : ℕ} {R L B : ℝ}
    (hf : ∀ z, AnalyticAt ℂ f z)
    (h0 : ∀ i < j, iteratedDeriv i f 0 = 0)
    (h1 : ∀ i < s, iteratedDeriv i f 1 = 0)
    (hL : 0 < L) (hR : L + 1 ≤ R) (hj : (j : ℝ) ≤ R) (hB : 0 ≤ B)
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ B) :
    ‖iteratedDeriv j f 0‖ ≤ B / L^s := by
  obtain ⟨g, hg, he⟩ := divide hf h1
  let h : ℂ → ℂ := fun z => (z-1)^s
  have heq : f = g * h := funext he
  have hnorm : ‖h 0‖ = 1 := by simp [h, norm_pow]
  have hh : h 0 ≠ 0 := by intro hz; simp [hz] at hnorm
  have hlead : iteratedDeriv j f 0 = iteratedDeriv j g 0 * h 0 := by
    rw [heq] at h0 ⊢
    exact leading_product (hg _) (by unfold h; fun_prop) hh h0
  have hr : 0 < R := by linarith
  have hc (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ‖g z‖ ≤ B / L^s := by
    have hn : ‖z‖ = R := by simpa [mem_sphere] using hz
    have hdist : L ≤ ‖z-1‖ := by
      have ht := norm_sub_norm_le z (1 : ℂ)
      rw [hn, norm_one] at ht
      linarith
    apply (le_div_iff₀ (pow_pos hL s)).mpr
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hdist s) (norm_nonneg _))
    simpa only [he z, norm_mul, norm_pow] using hb z hn
  have hd : Differentiable ℂ g := fun z => (hg z).differentiableAt
  have hest := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    j hr hd.diffContOnCl hc
  rw [hlead, norm_mul, hnorm, mul_one]
  refine hest.trans ((div_le_iff₀ (pow_pos hr j)).mpr ?_)
  have hjf : (j.factorial : ℝ) ≤ R^j :=
    (show (j.factorial : ℝ) ≤ (j : ℝ)^j by exact_mod_cast Nat.factorial_le_pow j).trans
      (pow_le_pow_left₀ (by positivity) hj _)
  rw [mul_comm (B / L^s)]
  exact mul_le_mul_of_nonneg_right hjf (by positivity)

end MixedPowers.Zeros
