module

public import MixedPowers.Family
public import Mathlib.RingTheory.PowerSeries.Basic

public section

/-!
# From integer formal series to convergent series

A coefficient of a product is a finite convolution. We prove once that
this operation agrees with multiplication of the values on the disk.
The same lemma then handles each power and every column in the article.
-/

namespace MixedPowers.Fit
open Finset Eis PowerSeries
noncomputable section

@[expose] def Expands (a : PowerSeries ℤ) (f : ℂ → ℂ) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => ((coeff n a : ℤ) : ℂ) * q^n) (f q)

namespace Expands
variable {a b : PowerSeries ℤ} {f g : ℂ → ℂ}

theorem const (n : ℤ) : Expands (C n) (fun _ => (n : ℂ)) := by
  intro q _
  apply (hasSum_ite_eq (0 : ℕ) (n : ℂ)).congr_fun
  intro i
  rw [coeff_C]
  by_cases hi : i = 0 <;> simp [hi]

theorem one : Expands 1 (fun _ => 1) := by simpa using const 1

theorem sub (ha : Expands a f) (hb : Expands b g) : Expands (a-b) (fun q => f q - g q) := by
  intro q hq
  exact ((ha q hq).sub (hb q hq)).congr_fun (fun n => by simp [sub_mul])

theorem mul (ha : Expands a f) (hb : Expands b g) : Expands (a*b) (fun q => f q * g q) := by
  intro q hq
  have h := hasSum_sum_range_mul_of_summable_norm (ha q hq).summable.norm (hb q hq).summable.norm
  rw [(ha q hq).tsum_eq, (hb q hq).tsum_eq] at h
  apply h.congr_fun
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a * coeff j b), Int.cast_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  have he : q^n = q^j * q^(n-j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [Int.cast_mul, he]
  ring

theorem pow (ha : Expands a f) (m : ℕ) : Expands (a^m) (fun q => (f q)^m) := by
  induction m with
  | zero => simpa using one
  | succ m ih => simpa only [pow_succ] using ih.mul ha

end Expands

@[expose] def e4 := PowerSeries.mk a₄
@[expose] def e6 := PowerSeries.mk a₆
@[expose] def e2 := PowerSeries.mk a₂
@[expose] def delta := e4^3 - e6^2
@[expose] def K (k r : ℕ) := (e4^3)^(k-r) * delta^r

theorem u_series : Expands e4 U := by
  intro q hq
  simpa only [e4, coeff_mk] using U_sum hq
theorem v_series : Expands e6 V := by
  intro q hq
  simpa only [e6, coeff_mk] using V_sum hq
theorem w_series : Expands e2 W := by
  intro q hq
  simpa only [e2, coeff_mk] using W_sum hq

theorem K_series (k r : ℕ) : Expands (K k r) (fun q => Columns.base (U q) (V q) k r) :=
  ((u_series.pow 3).pow (k-r)).mul (((u_series.pow 3).sub (v_series.pow 2)).pow r)

theorem delta_linear : coeff 1 delta = 1728 := by
  simp only [delta, pow_succ, pow_zero, one_mul, map_sub, coeff_mul]
  have ha : antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide +kernel
  norm_num [e4, e6, a₄, a₆, ha, Finset.Nat.antidiagonal_zero]

theorem order_delta : delta.order = (↑(1 : ℕ) : ℕ∞) := by
  rw [order_eq_nat]
  refine ⟨by rw [delta_linear]; decide, ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  rw [coeff_zero_eq_constantCoeff]
  simp [delta, e4, e6, a₄, a₆, PowerSeries.constantCoeff_mk]

theorem order_K (k r : ℕ) : (K k r).order = (r : ℕ∞) := by
  have hu : e4.order = (↑(0 : ℕ) : ℕ∞) := by
    rw [order_eq_nat]
    simp [e4, a₄]
  rw [K, order_mul, order_pow, order_pow, hu, order_pow, order_delta]
  simp

variable {d k L : ℕ}

@[expose] def frontSeries (c : Col d k) :=
  K k c.2.2 * e4^(2*d - (c.1.val+1) - c.2.1.val)
@[expose] def HSeries (c : Col d k) := frontSeries c * e2^(2*c.2.1.val)

theorem front_series (c : Col d k) : Expands (frontSeries c) (front c) :=
  (K_series _ _).mul (u_series.pow _)

theorem H_series (c : Col d k) : Expands (HSeries c) (H c) := by
  have h : H c = fun q => front c q * W q^(2*c.2.1.val) := funext (H_formula c)
  rw [h]
  exact (front_series c).mul (w_series.pow _)

@[expose] def gcoeff (r : ℚ) (p : Var d k L → ℤ) (j m : ℕ) : ℤ :=
  ∑ v, p v * Shift.integerAtZero r.num r.den (freq v.1.1) v.2 j * coeff m (HSeries v.1)

theorem g_series (r : ℚ) (p : Var d k L → ℤ) (j : ℕ) (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun m => (gcoeff r p j m : ℂ) * q^m) (g r p j q) := by
  rw [g_formula]
  let a (v : Var d k L) : ℂ := ((p v * Shift.integerAtZero r.num r.den (freq v.1.1) v.2 j : ℤ) : ℂ)
  have h := hasSum_sum (s := univ) (f := fun v m =>
    a v * (((coeff m (HSeries v.1) : ℤ) : ℂ) * q^m)) (a := fun v => a v * H v.1 q)
    (fun v _ => (H_series v.1 q hq).mul_left (a v))
  apply h.congr_fun
  intro m
  simp only [gcoeff, Int.cast_sum, Int.cast_mul, sum_mul, a, mul_assoc]

end
end MixedPowers.Fit
