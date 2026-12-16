module

public import MixedPowers.Extract
public import Mathlib.Analysis.SpecificLimits.Normed

public section

/-!
# The column estimate (8)

A sixth power of n is bounded by 6! times a binomial coefficient.
Summing its generating series gives a seventh power of (1−R)⁻¹.
We use a deliberately generous constant, independent of the field degree,
the frequencies and the size of the polynomial array.
-/

namespace MixedPowers.Growth
open Fit Eis Columns Real
open scoped ArithmeticFunction.sigma
noncomputable section

theorem divisor (s n : ℕ) (hs : s ≤ 5) :
    (σ s n : ℝ) ≤ 720 * ((n+6).choose 6 : ℝ) := by
  have ha : σ s n ≤ (n+1).ascFactorial 6 := by
    calc
      _ ≤ n^(s+1) := ArithmeticFunction.sigma_le_pow_succ s n
      _ ≤ (n+1)^(s+1) := by gcongr; omega
      _ ≤ (n+1)^6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_succ_le_ascFactorial _ _
  rw [Nat.ascFactorial_eq_factorial_mul_choose, show Nat.factorial 6 = 720 by decide] at ha
  exact_mod_cast ha

theorem size (s n : ℕ) (hs : s ≤ 5) {a : ℤ} (ha : |(a : ℝ)| ≤ 504) :
    ‖((if n = 0 then 1 else a * (σ s n : ℤ) : ℤ) : ℂ)‖ ≤
      362880 * ((n+6).choose 6 : ℝ) := by
  rw [Complex.norm_intCast]
  by_cases hn : n = 0
  · subst n
    norm_num
  rw [ite_eq_right hn, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  refine (mul_le_mul ha (divisor s n hs) (by positivity) (by norm_num)).trans ?_
  linarith

theorem disk_series {a : ℕ → ℤ} {q f : ℂ} {R : ℝ} (hR : R < 1) (hq : ‖q‖ ≤ R)
    (ha : ∀ n, ‖(a n : ℂ)‖ ≤ 362880 * ((n+6).choose 6 : ℝ))
    (hs : HasSum (fun n => (a n : ℂ)*q^n) f) :
    ‖f‖ ≤ 362880 * (1 / (1-R)^7) := by
  have hp := (norm_nonneg q).trans hq
  have ht := (hasSum_choose_mul_geometric_of_norm_lt_one 6
    (show ‖R‖ < 1 by rwa [Real.norm_of_nonneg hp])).mul_left 362880
  apply hs.norm_le_of_bounded ht
  intro n
  rw [norm_mul, norm_pow, ← mul_assoc]
  exact mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg _) hq _) (by positivity) (by positivity)

@[expose] def radius (Y : ℕ) := 1 - 1 / (Y : ℝ)^2

theorem radius_lt {Y : ℕ} (hY : 0 < Y) : radius Y < 1 := sub_lt_self _ (by positivity)

theorem radius_half {Y : ℕ} (hY : 2 ≤ Y) : 1/2 ≤ radius Y := by
  have h : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hu : 1 / (Y : ℝ)^2 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  unfold radius
  linarith

theorem three_series {Y : ℕ} (hY : 362880 ≤ Y) {q : ℂ} (hq : ‖q‖ ≤ radius Y) :
    ‖U q‖ ≤ (Y : ℝ)^15 ∧ ‖V q‖ ≤ (Y : ℝ)^15 ∧ ‖W q‖ ≤ (Y : ℝ)^15 := by
  have h := radius_lt (show 0 < Y by omega)
  have hq' := hq.trans_lt h
  have hh : 362880 * (1 / (1-radius Y)^7) ≤ (Y : ℝ)^15 := by
    have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    rw [radius, sub_sub_cancel, one_div, one_div, inv_pow, inv_inv, ← pow_mul,
      show 2*7 = 14 by decide, pow_succ (Y : ℝ) 14, mul_comm _ (Y : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hY) (by positivity)
  refine ⟨(disk_series h hq ?_ (U_sum hq')).trans hh,
    (disk_series h hq ?_ (V_sum hq')).trans hh, (disk_series h hq ?_ (W_sum hq')).trans hh⟩
  · intro n
    exact size 3 n (by decide) (a := 240) (by norm_num)
  · intro n
    exact size 5 n (by decide) (a := -504) (by norm_num)
  · intro n
    exact size 1 n (by decide) (a := -24) (by norm_num)

theorem base_bound {u v : ℂ} {b : ℝ} (hb : 2 ≤ b) (hu : ‖u‖ ≤ b) (hv : ‖v‖ ≤ b)
    {k r : ℕ} (hr : r ≤ k) : ‖base u v k r‖ ≤ b^(4*k) := by
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 ≤ b := by linarith
  have h3 : ‖u^3‖ ≤ b^3 := by rw [norm_pow]; gcongr
  have h2 : ‖v^2‖ ≤ b^3 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hv _).trans (pow_le_pow_right₀ hb1 (by decide))
  have hd : ‖u^3 - v^2‖ ≤ b^4 := by
    apply (norm_sub_le _ _).trans
    rw [pow_succ b 3]
    nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ b^3 by positivity)]
  have h4 := h3.trans (pow_le_pow_right₀ hb1 (by decide : 3 ≤ 4))
  rw [base, norm_mul, norm_pow (u^3) (k-r), norm_pow (u^3-v^2) r, pow_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h4 (k-r))
    (pow_le_pow_left₀ (norm_nonneg _) hd r) (by positivity) (by positivity)).trans ?_
  rw [← pow_add, Nat.sub_add_cancel hr]

theorem pieces {u w X Z : ℂ} {b : ℝ} (hb : 12 ≤ b)
    (hu : ‖u‖ ≤ b) (hw : ‖w‖ ≤ b) (hx : ‖X‖ ≤ b) (hz : ‖Z‖ ≤ b) :
    ‖A u X‖ ≤ b^8 ∧ ‖B w X Z‖ ≤ b^8 := by
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hinner : ‖w * X + 12 * Z‖ ≤ b^3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have h1 := mul_le_mul hw hx (norm_nonneg _) hb0
    have h2 := mul_le_mul hb hz (norm_nonneg _) hb0
    rw [pow_succ b 2]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ b by linarith) (sq_nonneg b)]
  constructor
  · rw [A, norm_mul, norm_pow]
    calc
      _ ≤ b * b^4 := by gcongr
      _ = b^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ hb1 (by decide)
  · rw [B, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ b^2 * (b^3)^2 := by gcongr
      _ = _ := by ring

theorem shape_bound {d k Y : ℕ} (c : Col d k) (hY : 362880 ≤ Y) (hk : d ≤ k)
    {q X Z : ℂ} (hq : ‖q‖ ≤ radius Y) (hx : ‖X‖ ≤ (Y : ℝ)^15) (hz : ‖Z‖ ≤ (Y : ℝ)^15) :
    ‖shape c q X Z‖ ≤ exp (300 * log Y * k) := by
  let b := (Y : ℝ)^15
  have hyl : (362880 : ℝ) ≤ Y := by exact_mod_cast hY
  have hy : 0 < (Y : ℝ) := by linarith
  have h1 : (Y : ℝ) ≤ b := by
    simpa [b] using pow_le_pow_right₀ (show (1 : ℝ) ≤ Y by linarith) (show 1 ≤ 15 by decide)
  have hb : 12 ≤ b := by linarith
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨hu,hv,hw⟩ := three_series hY hq
  have hh := base_bound (show 2 ≤ b by linarith) hu hv c.2.2.isLt.le
  obtain ⟨ha,hb'⟩ := pieces hb hu hw hx hz
  unfold shape column
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  calc
    _ ≤ b^(4*k) * (b^8)^(d+idx c.1-c.2.1.val) * (b^8)^c.2.1.val := by gcongr
    _ ≤ b^(20*k) := by
      rw [← pow_mul b 8, ← pow_mul b 8, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by have := idx_lt c.1; omega)
    _ = _ := by
      unfold b
      rw [← pow_mul, ← exp_log hy, ← exp_nat_mul]
      congr 1
      push_cast
      rw [log_exp]
      ring

end
end MixedPowers.Growth
