module

public import MixedPowers.Outer

public section

/-!
# The saving from the fitted zeros, Section 5

For m < M we use the S zeros in the t variable. At and beyond the cutoff,
the q power supplies the saving. We keep a factor (1/2)^m on both sides
of the cutoff, so the entire series is bounded by one geometric sum.
-/

namespace MixedPowers.Growth
open Fit Shift Finset Real ShortArc Metric
noncomputable section

variable {d k L Y T : ℕ} {r : ℚ}

@[expose] def FittedZeros (r : ℚ) (Y T : ℕ) (p : Var d k L → ℤ) : Prop :=
  ∀ m < T*k, ∀ X : ℂ, ∀ i < T*Y*L, iteratedDeriv i (part r p m X) (r : ℝ) = 0

theorem divide_bound {f : ℂ → ℂ} {a z : ℂ} {S : ℕ} {R B : ℝ}
    (hf : ∀ t, AnalyticAt ℂ f t) (hz : ∀ i < S, iteratedDeriv i f a = 0)
    (hR : 0 < R) (hb : ∀ t : ℂ, ‖t-a‖ = R → ‖f t‖ ≤ B) (ht : ‖z-a‖ ≤ R) :
    ‖f z‖ ≤ B * (‖z-a‖/R)^S := by
  obtain ⟨g,hg,he⟩ := Zeros.divide hf hz
  have hd : Differentiable ℂ (fun w => g (w+a)) :=
    fun w => (hg _).differentiableAt.comp w (by fun_prop)
  have hbound (w : ℂ) (hw : ‖w‖ = R) : ‖g (w+a)‖ ≤ B / R^S := by
    rw [le_div_iff₀ (pow_pos hR _)]
    have h := hb (w+a) (by rwa [add_sub_cancel_right])
    rwa [he, norm_mul, norm_pow, add_sub_cancel_right, hw] at h
  have h := disk_bound hR hd.differentiableOn hbound ht
  change ‖g (z-a+a)‖ ≤ _ at h
  rw [sub_add_cancel] at h
  rw [he, norm_mul, norm_pow, div_pow]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖z-a‖^S)).trans (by
    rw [div_mul_eq_mul_div, mul_div_assoc])

theorem Sizes.part_le (s : Sizes r d k L Y T) {p : Var d k L → ℤ} (hp : Small Y p)
    {X t : ℂ} (hx : ‖X‖ ≤ (Y : ℝ)^15) (ht : ‖t‖ ≤ 2*L) (m : ℕ) :
    ‖part r p m X t‖ ≤ exp ((600*log Y+13)*k) * 2^m := by
  have hh := radius_half (le_trans (by decide) s.y)
  have h := Extract.cauchy (fun q hq => Fhat_series r p t q X hq)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
    (fun q hq => s.bound_Fhat hp ht (hq.le.trans hh) hx) m
  simpa only [one_div, inv_pow, div_inv_eq_mul] using h

theorem Sizes.shift_gain (s : Sizes r d k L Y T) :
    ((1 + |(r : ℝ)|) / L)^(T*Y*L) ≤ exp (-(3/4)*(T : ℝ)*Y*k) := by
  have hl : (0 : ℝ) < L := by exact_mod_cast s.lpos
  have ha : 0 < 1 + |(r : ℝ)| := by positivity
  have hh : (L : ℝ) * (log (1+|(r : ℝ)|) - log L) ≤ -(3/4)*(k : ℝ) := by
    nlinarith [s.high, mul_le_mul_of_nonneg_left s.shift hl.le, Nat.cast_nonneg (α := ℝ) k]
  rw [← exp_log (div_pos ha hl), ← exp_nat_mul, exp_le_exp, log_div ha.ne' hl.ne']
  push_cast
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ T*Y)]

theorem Sizes.saved_part (s : Sizes r d k L Y T) {p : Var d k L → ℤ} (hp : Small Y p)
    (hz : FittedZeros r Y T p) {X t : ℂ} (hx : ‖X‖ ≤ (Y : ℝ)^15) (ht : ‖t‖ = 1)
    {m : ℕ} (hm : m < T*k) :
    ‖part r p m X t‖ ≤ exp ((600*log Y+13)*k) * 2^m * exp (-(3/4)*(T : ℝ)*Y*k) := by
  have hl : (0 : ℝ) < L := by exact_mod_cast s.lpos
  have hdet : ‖t - ((r : ℝ) : ℂ)‖ ≤ 1 + |(r : ℝ)| :=
    (norm_sub_le _ _).trans (by rw [ht, Complex.norm_real, Real.norm_eq_abs])
  have hdist : ‖t - ((r : ℝ) : ℂ)‖ ≤ (L : ℝ) := by
    linarith [s.center, abs_nonneg (r : ℝ)]
  have hb (z : ℂ) (h : ‖z-((r : ℝ) : ℂ)‖ = (L : ℝ)) :
      ‖part r p m X z‖ ≤ exp ((600*log Y+13)*k) * 2^m := by
    apply s.part_le hp hx _ m
    have hh := norm_sub_norm_le z ((r : ℝ) : ℂ)
    linarith [s.norm_shift]
  refine (divide_bound (part_analytic r p m X) (hz m hm X) hl hb hdist).trans ?_
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hdet hl.le) _).trans s.shift_gain) (by positivity)

theorem geometric {Y : ℕ} (hy : 16 ≤ Y) {q : ℂ} (hq : ‖q‖ ≤ exp (-(Y : ℝ))) :
    2*‖q‖ ≤ 1/2 * exp (-(3/4)*(Y : ℝ)) := by
  have hy' : (16 : ℝ) ≤ Y := by exact_mod_cast hy
  have ht : (4 : ℝ) ≤ exp ((Y : ℝ)/4) := by linarith [add_one_le_exp ((Y : ℝ)/4)]
  calc
    _ ≤ 2 * exp (-(Y : ℝ)) := by gcongr
    _ ≤ 1/2 * exp ((Y : ℝ)/4) * exp (-(Y : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

theorem Sizes.summand (s : Sizes r d k L Y T) {p : Var d k L → ℤ} (hp : Small Y p)
    (hz : FittedZeros r Y T p) {X t q : ℂ} (hx : ‖X‖ ≤ (Y : ℝ)^15) (ht : ‖t‖ = 1)
    (hq : ‖q‖ ≤ exp (-(Y : ℝ))) (m : ℕ) :
    ‖part r p m X t * q^m‖ ≤
      exp ((600*log Y+13)*k - 3/4*(T : ℝ)*Y*k) * (1/2)^m := by
  have hgeo := geometric (le_trans (by decide) s.y) hq
  have hle : 2 * ‖q‖ ≤ 1/2 := by
    have h := exp_le_one_iff.mpr (show -(3/4)*(Y : ℝ) ≤ 0 by
      nlinarith [Nat.cast_nonneg (α := ℝ) Y])
    linarith
  have hl : (0 : ℝ) < L := by exact_mod_cast s.lpos
  have ht' : ‖t‖ ≤ 2 * L := by have hh : (1 : ℝ) ≤ L := by exact_mod_cast s.lpos
                               linarith
  rw [norm_mul, norm_pow, sub_eq_add_neg, exp_add]
  by_cases hm : m < T*k
  · refine (mul_le_mul_of_nonneg_right (s.saved_part hp hz hx ht hm)
      (by positivity : 0 ≤ ‖q‖^m)).trans ?_
    rw [show -(3/4)*(T : ℝ)*Y*k = -(3/4*(T : ℝ)*Y*k) by ring]
    calc
      _ = exp ((600*log Y+13)*k) * exp (-(3/4*(T : ℝ)*Y*k)) * (2*‖q‖)^m := by
        rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  · have hm' : (T : ℝ)*k ≤ m := by exact_mod_cast le_of_not_gt hm
    have he : exp (-(3/4)*(Y : ℝ))^m ≤ exp (-(3/4*(T : ℝ)*Y*k)) := by
      rw [← exp_nat_mul, exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) Y)]
    refine (mul_le_mul_of_nonneg_right (s.part_le hp hx ht' m)
      (by positivity : 0 ≤ ‖q‖^m)).trans ?_
    rw [mul_assoc, ← mul_pow, mul_assoc, mul_comm (exp (-(3/4*(T : ℝ)*Y*k)))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (pow_le_pow_left₀ (by positivity) hgeo m).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left he (by positivity)

theorem Sizes.on_unit (s : Sizes r d k L Y T) {p : Var d k L → ℤ} (hp : Small Y p)
    (hz : FittedZeros r Y T p) {X t q : ℂ} (hx : ‖X‖ ≤ (Y : ℝ)^15) (ht : ‖t‖ = 1)
    (hq : ‖q‖ ≤ exp (-(Y : ℝ))) :
    ‖Fhat r p t q X‖ ≤ exp ((600*log Y+13)*k - 3/4*(T : ℝ)*Y*k) * 2 := by
  have hy : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y from lt_of_lt_of_le (by decide) s.y)
  have hq' := hq.trans_lt (exp_lt_one_iff.mpr (neg_neg_of_pos hy))
  have hs := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  rw [show ((1 : ℝ)-1/2)⁻¹ = 2 by norm_num] at hs
  exact (Fhat_series r p t q X hq').norm_le_of_bounded (hs.mul_left _)
    (s.summand hp hz hx ht hq)

end
end MixedPowers.Growth
