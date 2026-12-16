module

public import MixedPowers.Saving

public section

/-!
# Estimate (10) and the lower bound of Section 6

The fitted array supplies the small values near q = 0. Inversion transfers
them to an arc. The rotation product and integrality then force zeros.
-/

namespace MixedPowers.Growth
open Fit Shift Finset Real ShortArc Columns
noncomputable section

variable {d k L Y T h : ℕ} {r : ℚ}

theorem Sizes.fact_exp (s : Sizes r d k L Y T) {j : ℕ} (hj : j < Y*L) :
    (j.factorial : ℝ) ≤ exp (((Y : ℝ)+1)*k) := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast s.lpos
  have hp : (L : ℝ)^j ≤ exp k ^ Y := by
    refine (pow_le_pow_right₀ hL hj.le).trans ?_
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) s.power _
  refine (s.factorial hj).trans ((mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans ?_)
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  linarith

theorem Sizes.small (s : Sizes r d k L Y T) (ht : 2500 ≤ T)
    {p : Var d k L → ℤ} (hp : Small Y p) (hz : FittedZeros r Y T p)
    {q X : ℂ} (hq : ‖q‖ ≤ exp (-(Y : ℝ))) (hx : ‖X‖ ≤ (Y : ℝ)^15)
    {j : ℕ} (hj : j < Y*L) :
    ‖ghat r p j q X‖ ≤ exp (-(T : ℝ)*Y*k/2) := by
  have hd : Differentiable ℂ (fun t => Fhat r p t q X) :=
    fun t => (analytic_Fhat r p q X t).differentiableAt
  have hb (t : ℂ) (ht : t ∈ Metric.sphere (0 : ℂ) 1) :
      ‖Fhat r p t q X‖ ≤ exp ((600*log Y+13)*k - 3/4*(T : ℝ)*Y*k)*2 :=
    s.on_unit hp hz hx (by simpa [Metric.mem_sphere] using ht) hq
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast s.kpos
  have hy : (362880 : ℝ) ≤ Y := by exact_mod_cast s.y
  have hT : (2500 : ℝ) ≤ T := by exact_mod_cast ht
  have h2 : 2 ≤ exp (k : ℝ) := by linarith [add_one_le_exp (k : ℝ)]
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j one_pos hd.diffContOnCl hb
  rw [one_pow, div_one] at hc
  apply hc.trans
  refine (mul_le_mul (s.fact_exp hj) (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  have hv : (Y : ℝ)+1 + (600*log Y+13) + 1 ≤ (T : ℝ)*Y/4 := by
    linarith [log_le_self (Nat.cast_nonneg (α := ℝ) Y),
      mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (α := ℝ) Y)]
  linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) k)]

theorem norm_theta : ‖θ‖ = (2*π)⁻¹ := by
  rw [θ, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg pi_pos.le]

theorem Sizes.arc_input (s : Sizes r d k L Y T) {z : ℂ} (hz : ‖z‖ ≤ 2*π*Y) :
    ‖z/θ‖ ≤ (Y : ℝ)^15 := by
  have hy : (362880 : ℝ) ≤ Y := by exact_mod_cast s.y
  rw [norm_div, norm_theta, div_inv_eq_mul]
  calc
    _ ≤ (2*π*Y) * (2*π) := mul_le_mul_of_nonneg_right hz (by positivity)
    _ = (2*π)^2 * Y := by ring
    _ ≤ (Y : ℝ)*Y := mul_le_mul_of_nonneg_right
      (by nlinarith [pi_lt_four, pi_pos] : (2*π)^2 ≤ Y) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by decide)

theorem Sizes.arc_cost (_s : Sizes r d k L Y T) (ht : 2500 ≤ T) :
    12 * log (2*π*Y) ≤ (T : ℝ)*Y/6 := by
  have hT : (2500 : ℝ) ≤ T := by exact_mod_cast ht
  linarith [log_le_self (by positivity : (0 : ℝ) ≤ 2*π*Y),
    mul_le_mul_of_nonneg_right pi_lt_four.le (Nat.cast_nonneg (α := ℝ) Y),
    mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg (α := ℝ) Y), Nat.cast_nonneg (α := ℝ) Y]

theorem Sizes.lower (s : Sizes r d k L Y T) (ht : 2500 ≤ T)
    (hT : 3 * (614 * log Y + 4) < T)
    {p : Var d k L → ℤ} (hp : Small Y p) (hz : FittedZeros r Y T p)
    {j : ℕ} (hj : j < Y*L) {m : ℕ} (hm : m ≤ Y^2*k) :
    gcoeff r p j m = 0 := by
  let B (q z : ℂ) := θ^(8*d) * ghat r p j q (z/θ)
  have hθ : ‖θ‖ ≤ 1 := by
    rw [norm_theta, inv_le_one₀ (by positivity)]
    linarith [pi_gt_three]
  have trans (z : ℂ) (hz : 0 < z.im) :
      g r p j (Q (-1/z)) = z^(12*k) * B (Q z) z := by
    unfold B
    rw [g_transform r p j hz, mul_assoc]
  have hsmall (q z : ℂ) (hq : ‖q‖ ≤ exp (-(Y : ℝ))) (hz' : ‖z‖ ≤ 2*π*Y) :
      ‖B q z‖ ≤ exp (-(T : ℝ)*Y*k/2) := by
    unfold B
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg θ) hθ)).trans
      (s.small ht hp hz hq (s.arc_input hz') hj)
  have hy : 2 ≤ Y := le_trans (by decide) s.y
  apply coefficients_vanish hy (k := (k : ℝ)) (by exact_mod_cast s.kpos) (by norm_num : (0 : ℝ) ≤ 614)
    hT (g_series r p j) (fun q hq => s.outer hp hq.le hj)
    (arc_bound hy (s.arc_cost ht) trans hsmall) m
  exact_mod_cast hm

theorem Sizes.construct {G : ℕ} (s : Sizes r d k L Y T) (ht : 2500 ≤ T)
    (hT : 3 * (614 * log Y + 4) < T) (hd : d = G*Y) (hg : 18*h*T^2 ≤ G)
    (a : Fin d → Fin h → ℤ) (b : Fin h → ℂ)
    (ha : ∀ u j, |(a u j : ℝ)| ≤ L)
    (hx : ∀ u, (2*xval r)^freq u = ∑ j, (a u j : ℂ) * b j) :
    ∃ p : Var d k L → ℤ, p ≠ 0 ∧ ∀ j < Y*L, ∀ m ≤ Y^2*k, gcoeff r p j m = 0 := by
  obtain ⟨p,hp,hb,hz⟩ := s.solution hd hg a b ha hx
  exact ⟨p,hp,fun _ hj _ hm => s.lower ht hT hb hz hj hm⟩

end
end MixedPowers.Growth
