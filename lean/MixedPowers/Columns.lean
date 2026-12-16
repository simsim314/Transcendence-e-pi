module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section

/-!
# Section 2. Matching the powers in each column

The algebra of the columns is pointwise. First fix the three values U,V,W.
Only the final change-of-variable lemma needs to know how these values
change under inversion.
-/

namespace MixedPowers.Columns
open Complex (I)
open Real
noncomputable section

@[expose] def θ : ℂ := (2 * (π : ℂ) * I)⁻¹

theorem theta_ne : θ ≠ 0 := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)

@[expose] def frequency (d u : ℕ) := 4*(d-u)
@[expose] def degree (d u : ℕ) := 4*(d+u)

theorem balance {d u : ℕ} (hu : u ≤ d) : frequency d u + degree d u = 8*d := by
  unfold frequency degree
  omega

@[expose] def base (U V : ℂ) (k h : ℕ) := (U^3)^(k-h) * (U^3-V^2)^h
@[expose] def A (U X : ℂ) := U * X^4
@[expose] def B (W X Z : ℂ) := X^2 * (W*X + 12*Z)^2
@[expose] def column (d k u v h : ℕ) (U V W X Z : ℂ) :=
  base U V k h * A U X ^ (d+u-v) * B W X Z ^ v

theorem homogeneous {d k u v h : ℕ} (hv : v ≤ d)
    (U V W X Z t : ℂ) :
    column d k u v h U V W (t*X) (t*Z) =
      t ^ degree d u * column d k u v h U V W X Z := by
  have ha : A U (t*X) = t^4 * A U X := by unfold A; ring
  have hb : B W (t*X) (t*Z) = t^4 * B W X Z := by unfold B; ring
  have hdeg : t ^ degree d u = (t^4)^(d+u-v) * (t^4)^v := by
    rw [← pow_add, Nat.sub_add_cancel (by omega), ← pow_mul]
    rfl
  unfold column
  rw [ha, hb, mul_pow, mul_pow, hdeg]
  ring

theorem exp_identity (r : ℝ) (n : ℕ) :
    Complex.exp ((n : ℂ) * (r : ℂ)) =
      (2 * I * ((π * exp r : ℝ) : ℂ))^n * θ^n := by
  rw [Complex.exp_nat_mul, ← mul_pow]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  unfold θ
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hi := Complex.I_ne_zero
  field_simp

/-- Identity (3), with the common total degree 8d and the factor i^n removed. -/
theorem matching {d k u v h : ℕ} (hu : u ≤ d) (hv : v ≤ d)
    (r : ℝ) (U V W X : ℂ) :
    Complex.exp ((frequency d u : ℂ) * (r : ℂ)) *
      column d k u v h U V W (θ*X) θ =
    θ^(8*d) * ((2 * ((π * exp r : ℝ) : ℂ)) ^ frequency d u *
      column d k u v h U V W X 1) := by
  have hi : I ^ frequency d u = 1 := by
    have h4 : I ^ 4 = 1 := by rw [show 4 = 2*2 from rfl, pow_mul, Complex.I_sq]; norm_num
    rw [frequency, pow_mul, h4, one_pow]
  have hc := homogeneous (k := k) (u := u) (h := h) hv U V W X 1 θ
  rw [mul_one] at hc
  rw [exp_identity, hc, ← balance hu, pow_add, mul_pow, mul_pow, hi]
  ring

theorem base_inversion {k h : ℕ} (hh : h ≤ k) (U V z : ℂ) :
    base (z^4*U) (z^6*V) k h = z^(12*k) * base U V k h := by
  have hs : (z^4*U)^3 - (z^6*V)^2 = z^12 * (U^3-V^2) := by ring
  have hp : (z^4*U)^3 = z^12 * U^3 := by ring
  have hk : z^(12*k) = (z^12)^(k-h) * (z^12)^h := by
    rw [← pow_add, Nat.sub_add_cancel hh, pow_mul]
  unfold base
  rw [hs, hp, mul_pow, mul_pow, hk]
  ring

/-- The polynomial calculation underlying both (4) and (17). -/
theorem inversion {d k u v h : ℕ} (hh : h ≤ k)
    {U V W U' V' W' z : ℂ} (hz : z ≠ 0)
    (hU : U' = z^4*U) (hV : V' = z^6*V) (hW : W' = z^2*W + 12*θ*z)
    (a b : ℂ) :
    column d k u v h U' V' W' (a*(-1/z)+b) (a*θ) =
      z^(12*k) * column d k u v h U V W (b*z-a) (b*θ) := by
  subst U' V' W'
  have ha : A (z^4 * U) (a*(-1/z)+b) = A U (b*z-a) := by
    unfold A
    field_simp
    ring
  have hb : B (z^2*W + 12*θ*z) (a*(-1/z)+b) (a*θ) = B W (b*z-a) (b*θ) := by
    have hinner : (z^2*W+12*θ*z)*(a*(-1/z)+b)+12*(a*θ) =
        z*(W*(b*z-a)+12*(b*θ)) := by field_simp; ring
    unfold B
    rw [hinner]
    field_simp
    ring
  unfold column
  rw [base_inversion hh, ha, hb]
  ring

end
end MixedPowers.Columns
