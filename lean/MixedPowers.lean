module

public import MixedPowers.FirstCase
public import MixedPowers.Upper

public section

/-!
# Transcendence of products of rational powers of e and π

All auxiliary functions, the two zero estimates and the contradiction
are proved in this project. The theorem below takes only the rational
exponents and the condition excluding (0,0).
-/

namespace MixedPowers
open Real

/-- The mixed case, including π itself when r = 0. -/
theorem transcendental_pi_mul_exp (r : ℚ) :
    Transcendental ℚ (π * exp (r : ℝ)) := by
  intro hx
  obtain ⟨G,Y,k,L,p,_,hy,hk,hl,hgap,hlarge,hp,h⟩ := Growth.from_algebraicity r hx
  have hb := Upper.order_bound hp (Nat.mul_pos hy hl) hlarge
    (r := r) (N := Y^2*k) (fun j hj m hm => h j hj m hm.le)
  have hlt : 104*G^2*Y*k < Y^2*k := by
    rw [sq Y]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hgap hy) hk
  exact (not_lt_of_ge hb) hlt

/-- The main theorem for arbitrary rational powers, positive or negative. -/
theorem transcendental_e_pi (a b : ℚ) (hne : a ≠ 0 ∨ b ≠ 0) :
    Transcendental ℚ (exp 1 ^ (a : ℝ) * π ^ (b : ℝ)) :=
  from_two_cases FirstCase.transcendental_e transcendental_pi_mul_exp a b hne

theorem transcendental_pi : Transcendental ℚ π := by
  simpa using transcendental_pi_mul_exp 0

theorem transcendental_pi_div_e : Transcendental ℚ (π / exp 1) := by
  simpa [exp_neg, div_eq_mul_inv] using transcendental_pi_mul_exp (-1)

theorem transcendental_e_div_pi : Transcendental ℚ (exp 1 / π) := by
  intro h
  exact transcendental_pi_div_e (by simpa using h.inv)

theorem transcendental_e_mul_pi : Transcendental ℚ (exp 1 * π) := by
  simpa [mul_comm] using transcendental_pi_mul_exp 1

end MixedPowers
