module

public import MixedPowers.Height

public section

/-!
# Section 5. A common bound on both auxiliary functions

The polynomial, exponential and algebraic scalar are bounded separately.
The value of d can be large, but it is fixed before the choice of L.
-/

namespace MixedPowers.Growth
open Fit Shift Finset Real
noncomputable section

variable {d k L Y T : ℕ} {r : ℚ}

theorem Sizes.norm_shift (s : Sizes r d k L Y T) : ‖((r : ℝ) : ℂ)‖ + 1 ≤ (L : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  linarith [s.center, abs_nonneg (r : ℝ)]

theorem Sizes.exp_bound (s : Sizes r d k L Y T) (u : Fin d) {z : ℂ} (hz : ‖z‖ ≤ 3*L) :
    ‖Complex.exp ((freq u : ℂ)*z)‖ ≤ exp k := by
  refine (Complex.norm_exp_le_exp_norm _).trans ?_
  rw [norm_mul, Complex.norm_natCast, exp_le_exp]
  have hn : (freq u : ℝ) ≤ 4*d := by exact_mod_cast freq_le u
  calc
    _ ≤ (4 * (d : ℝ)) * (3*L) := by gcongr
    _ = (L : ℝ) * (12*d) := by ring
    _ ≤ L * log L := mul_le_mul_of_nonneg_left s.rate (by positivity)
    _ ≤ _ := s.low

theorem Sizes.poly_bound (s : Sizes r d k L Y T) (l : Fin L) {t : ℂ} (ht : ‖t‖ ≤ 2*L) :
    ‖((r.den : ℂ)*t - r.num)^l.val‖ ≤ exp (2*k) := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast s.lpos
  have hh : ‖(r.den : ℂ)*t - r.num‖ ≤ (L : ℝ)*L := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast]
    calc
      _ ≤ r.den * (2*L : ℝ) + |(r.num : ℝ)| * L := by
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) h1
      _ = (2*(r.den : ℝ) + |(r.num : ℝ)|) * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right s.denom (by positivity)
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh _).trans
    ((pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h1 h1) l.isLt.le).trans ?_)
  rw [mul_pow, two_mul, exp_add]
  exact mul_le_mul s.power s.power (by positivity) (by positivity)

theorem Sizes.x_bound (s : Sizes r d k L Y T) (u : Fin d) :
    ‖(2*xval r)^freq u‖ ≤ exp k := by
  rw [norm_pow, norm_mul, Complex.norm_ofNat]
  have h1 : 1 ≤ 2 * ‖xval r‖ + 1 := by linarith [norm_nonneg (xval r)]
  exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans
    ((pow_le_pow_right₀ h1 (freq_le u)).trans (s.factor.trans s.line))

theorem Sizes.sum_bound (s : Sizes r d k L Y T) (a : Var d k L → ℂ)
    (ha : ∀ v, ‖a v‖ ≤ exp ((600*log Y+12)*k)) :
    ‖∑ v, a v‖ ≤ exp ((600*log Y+13)*k) := by
  have hc : ((d^2*k*L : ℕ) : ℝ) ≤ exp k := by
    linarith [s.count, Nat.cast_nonneg (α := ℝ) (d^2*k*L)]
  calc
    _ ≤ ∑ _ : Var d k L, exp ((600*log Y+12)*k) :=
      (norm_sum_le _ _).trans (sum_le_sum fun v _ => ha v)
    _ = ((d^2*k*L : ℕ) : ℝ) * exp ((600*log Y+12)*k) := by
      rw [sum_const, card_univ, num_cols, nsmul_eq_mul]
    _ ≤ exp k * exp ((600*log Y+12)*k) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← exp_add]; congr 1; ring

@[expose] def Small (Y : ℕ) (p : Var d k L → ℤ) :=
  ∀ v, |(p v : ℝ)| ≤ exp ((300*log Y+8)*k)

theorem Sizes.bound_F (s : Sizes r d k L Y T) {p : Var d k L → ℤ} (hp : Small Y p)
    {t q : ℂ} (ht : ‖t‖ ≤ 2*L) (hq : ‖q‖ ≤ radius Y) :
    ‖F r p t q‖ ≤ exp ((600*log Y+13)*k) := by
  apply s.sum_bound
  intro v
  have hH : ‖H v.1 q‖ ≤ exp (300*log Y*k) :=
    shape_bound v.1 s.y s.dk hq s.shape1 (by rw [norm_zero]; positivity)
  have he := s.exp_bound v.1.1 (z := t) (by linarith [norm_nonneg t])
  have hv := hp v
  have hl := s.poly_bound v.2 ht
  unfold ordinary
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (mul_le_mul hv hH (norm_nonneg _) (by positivity))
    (mul_le_mul hl he (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem Sizes.bound_Fhat (s : Sizes r d k L Y T) {p : Var d k L → ℤ} (hp : Small Y p)
    {t q X : ℂ} (ht : ‖t‖ ≤ 2*L) (hq : ‖q‖ ≤ radius Y) (hx : ‖X‖ ≤ (Y : ℝ)^15) :
    ‖Fhat r p t q X‖ ≤ exp ((600*log Y+13)*k) := by
  apply s.sum_bound
  intro v
  have hH : ‖Hhat v.1 q X‖ ≤ exp (300*log Y*k) :=
    shape_bound v.1 s.y s.dk hq hx s.shape1
  have he := s.exp_bound v.1.1 (z := t - ((r : ℝ) : ℂ))
    ((norm_sub_le _ _).trans (by linarith [s.norm_shift]))
  have hv := hp v
  have hl := s.poly_bound v.2 ht
  have hxv := s.x_bound v.1.1
  unfold fitted
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (mul_le_mul (mul_le_mul hv hxv (norm_nonneg _) (by positivity))
    hH (norm_nonneg _) (by positivity)) (mul_le_mul hl he (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith

theorem analytic_F (r : ℚ) (p : Var d k L → ℤ) (q t : ℂ) :
    AnalyticAt ℂ (fun z => F r p z q) t := by
  unfold F
  apply Finset.analyticAt_fun_sum
  intro v _
  unfold ordinary
  fun_prop

theorem analytic_Fhat (r : ℚ) (p : Var d k L → ℤ) (q X t : ℂ) :
    AnalyticAt ℂ (fun z => Fhat r p z q X) t := by
  unfold Fhat
  exact Finset.analyticAt_fun_sum _ fun v _ => analyticAt_const.mul (analytic_fitted ..)

theorem Sizes.factorial (s : Sizes r d k L Y T) {j : ℕ} (hj : j < Y*L) :
    (j.factorial : ℝ) ≤ exp k * (L : ℝ)^j := by
  have hy : 1 ≤ Y := by have := s.y; omega
  have hy' : (Y : ℝ)^j ≤ exp k := by
    apply le_trans _ s.power
    have h := Nat.pow_le_pow_right hy hj.le
    rw [pow_mul] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_left s.deriv L)
  have h : j.factorial ≤ (Y*L)^j := (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hj.le _)
  rw [mul_pow] at h
  exact le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_right hy' (by positivity : 0 ≤ (L : ℝ)^j))

/-- Estimate (9), with the absolute constant 614. -/
theorem Sizes.outer (s : Sizes r d k L Y T) {p : Var d k L → ℤ} (hp : Small Y p)
    {q : ℂ} (hq : ‖q‖ ≤ radius Y) {j : ℕ} (hj : j < Y*L) :
    ‖g r p j q‖ ≤ exp (614 * log Y * k) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast s.lpos
  have hd : Differentiable ℂ (fun t => F r p t q) :=
    fun t => (analytic_F r p q t).differentiableAt
  have hb (t : ℂ) (ht : t ∈ Metric.sphere (0 : ℂ) (L : ℝ)) :
      ‖F r p t q‖ ≤ exp ((600*log Y+13)*k) := by
    have hnorm : ‖t‖ = (L : ℝ) := by simpa [Metric.mem_sphere] using ht
    exact s.bound_F hp (by linarith) hq
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hL hd.diffContOnCl hb).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ exp k * (L : ℝ)^j * exp ((600*log Y+13)*k) :=
      mul_le_mul_of_nonneg_right (s.factorial hj) (by positivity)
    _ = exp (((600*log Y+14)*k)) * (L : ℝ)^j := by
      rw [mul_right_comm, ← exp_add]; congr 2; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by linarith [s.logY]) (by positivity)

end
end MixedPowers.Growth
