module

public import MixedPowers.Shift
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

public section

/-!
# Section 1. Explicit bounds for the shifted polynomials

With fixed d and C we choose L large enough that the integer coefficient
box can be taken to have side L^(2L). The bound on the outer circle is then
L^(3L) times a fixed base to the power L, smaller than the gain L^(4L).
-/

namespace MixedPowers.FirstBounds
open Finset Real Derivatives Shift
noncomputable section

variable {L d : ℕ}

@[expose] def model (n : Fin d → ℕ) (p : Fin d × Fin L → ℤ) (z : ℂ) :=
  ∑ c, (p c : ℂ) * ordinary 1 1 (n c.1) c.2 z

theorem linear_cost {a : ℝ} (ha : 1 ≤ a) (hL : 1 ≤ L) : a * L ≤ (2*a)^L := by
  have h1 : a ≤ a^L := by simpa using pow_le_pow_right₀ ha hL
  have h2 : (L : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  rw [mul_pow, mul_comm (2^L : ℝ)]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem entry_bound {n l j : ℕ} {a : ℤ} {C : ℝ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hn : n ≤ d) (hl : l < L) (hj : j < 4*L) (hC : 1 ≤ C) (ha : |(a : ℝ)| ≤ C) :
    |((a * (atZero n l j : ℤ) : ℤ) : ℝ)| ≤ (C * (4*L) * (d : ℝ)^4)^L := by
  have h1 : |(a : ℝ)| ≤ C^L := ha.trans (by simpa using pow_le_pow_right₀ hC hL)
  have h2 : j.descFactorial l ≤ (4*L)^L :=
    (Nat.descFactorial_le_pow _ _).trans
      ((Nat.pow_le_pow_left hj.le _).trans (Nat.pow_le_pow_right (by omega) hl.le))
  have h3 : n^(j-l) ≤ (d^4)^L := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right hd (by omega))
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (atZero n l j) : (0:ℝ) ≤ _),
    atZero, Nat.cast_mul, ← mul_assoc, mul_pow, mul_pow C]
  exact mul_le_mul (mul_le_mul h1 (by exact_mod_cast h2) (by positivity) (by positivity))
    (by exact_mod_cast h3) (by positivity) (by positivity)

theorem box_bound {C : ℝ} (hL : 1 ≤ L) (hd : 1 ≤ d) (hC : 1 ≤ C)
    (hlarge : 6 * d * (C * 4 * (d : ℝ)^4) ≤ L) :
    3 * ((d*L : ℕ) : ℝ) * (C * (4*L) * (d : ℝ)^4)^L ≤ ((L : ℝ)^L)^2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast
  rw [← mul_assoc 3]
  calc
    _ ≤ (2*(3*d:ℝ))^L * (C * (4*L) * (d : ℝ)^4)^L :=
      mul_le_mul_of_nonneg_right (linear_cost (by linarith) hL) (by positivity)
    _ = (6 * d * (C * 4 * (d : ℝ)^4))^L * (L:ℝ)^L := by
      rw [← mul_pow, ← mul_pow]; ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by positivity) hlarge L) (by positivity)

theorem sum_bound (hL : 2 ≤ L) (hd : 1 ≤ d)
    {n : Fin d → ℕ} (hn : ∀ i, n i ≤ d)
    {p : Fin d × Fin L → ℤ} (hp : ∀ c, |(p c : ℝ)| ≤ ((L : ℝ)^L)^2)
    {z : ℂ} (hz : ‖z‖ = (d : ℝ)*L) :
    ‖model n p z‖ ≤ ((L : ℝ)^L)^3 * (2 * d * (d+1) * exp ((d : ℝ)*d))^L := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hr := one_le_mul_of_one_le_of_one_le (by linarith : (1:ℝ) ≤ d+1) hL1
  let M := ((L : ℝ)^L)^2 * ((((d : ℝ)+1)*L)^L * exp ((d : ℝ)*d)^L)
  have hterm (c : Fin d × Fin L) : ‖(p c : ℂ) * ordinary 1 1 (n c.1) c.2 z‖ ≤ M := by
    have hpow : ‖z-1‖^c.2.val ≤ (((d : ℝ)+1)*L)^L := by
      apply le_trans _ (pow_le_pow_right₀ hr c.2.isLt.le)
      apply pow_le_pow_left₀ (norm_nonneg _)
      have h := norm_sub_le z (1:ℂ)
      rw [norm_one, hz] at h
      linarith
    have hexp : ‖Complex.exp ((n c.1 : ℂ)*z)‖ ≤ exp ((d : ℝ)*d)^L := by
      refine (Complex.norm_exp_le_exp_norm _).trans ?_
      rw [norm_mul, hz, Complex.norm_natCast, ← exp_nat_mul, exp_le_exp]
      have hne : (n c.1 : ℝ) ≤ d := by exact_mod_cast hn c.1
      nlinarith [mul_le_mul_of_nonneg_right hne (by positivity : 0 ≤ (d : ℝ)*L)]
    rw [norm_mul, Complex.norm_intCast, ordinary, Nat.cast_one, Int.cast_one,
      one_mul, norm_mul, norm_pow]
    exact mul_le_mul (hp c) (mul_le_mul hpow hexp (by positivity) (by positivity))
      (by positivity) (by positivity)
  unfold model
  calc
    _ ≤ ∑ _c : Fin d × Fin L, M :=
      (norm_sum_le _ _).trans (sum_le_sum fun c _ => hterm c)
    _ = (d : ℝ)*L*M := by simp
    _ ≤ (2*(d : ℝ))^L * M :=
      mul_le_mul_of_nonneg_right (linear_cost hd1 (by omega)) (by unfold M; positivity)
    _ = _ := by unfold M; simp only [mul_pow]; ring

end
end MixedPowers.FirstBounds
