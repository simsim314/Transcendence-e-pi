module

public import MixedPowers.Eisenstein
public import MixedPowers.Packing
public import MixedPowers.AnalyticTest

public section

/-!
# The actual auxiliary function of §§2–3

Our internal index runs from 0 to d−1. The reversal in idx turns the
earlier homogeneous-polynomial identity into n = 4(u+1) and s = 8d−n.
Both sides of equation (4) are defined independently below.
-/

namespace MixedPowers.Fit
open Shift Columns ShortArc Eis Finset Real
noncomputable section

variable {d k L : ℕ}

@[expose] def weight (u : Fin d) := 8*d - freq u

theorem degree_eq (u : Fin d) : degree d (idx u) = weight u := by
  unfold weight degree idx freq
  omega

theorem weight_bound (u : Fin d) : weight u + 1 ≤ 8*d := by
  unfold weight freq
  omega

theorem match_degree (u : Fin d) : freq u + weight u = 8*d := by
  rw [← degree_eq, ← reindex]
  exact balance (idx_lt u).le

@[expose] def shape (c : Col d k) (q X Z : ℂ) :=
  column d k (idx c.1) c.2.1 c.2.2 (U q) (V q) (W q) X Z

@[expose] def H (c : Col d k) (q : ℂ) := shape c q 1 0
@[expose] def Hhat (c : Col d k) (q X : ℂ) := shape c q X 1

@[expose] def front (c : Col d k) (q : ℂ) :=
  base (U q) (V q) k c.2.2 * U q ^ (2*d - (c.1.val+1) - c.2.1.val)

theorem shape_formula (c : Col d k) (q X Z : ℂ) :
    shape c q X Z = front c q * X^(weight c.1 - 2*c.2.1.val) *
      (X*W q + 12*Z)^(2*c.2.1.val) := by
  have ha : d + idx c.1 - c.2.1.val = 2*d - (c.1.val+1) - c.2.1.val := by
    unfold idx; omega
  have hb : weight c.1 - 2*c.2.1.val =
      4*(2*d-(c.1.val+1)-c.2.1.val) + 2*c.2.1.val := by
    unfold weight freq; omega
  unfold shape column A B front
  rw [ha, hb, pow_add, pow_mul, pow_mul, pow_mul, mul_comm X (W q)]
  simp only [mul_pow]
  ring

theorem H_formula (c : Col d k) (q : ℂ) :
    H c q = front c q * W q ^ (2*c.2.1.val) := by simp [H, shape_formula]

theorem Hhat_formula (c : Col d k) (q X : ℂ) :
    Hhat c q X = front c q * X^(weight c.1 - 2*c.2.1.val) *
      (X*W q + 12)^(2*c.2.1.val) := by simp [Hhat, shape_formula]

/-- Inversion is valid for arbitrary input pair, as required again in §8. -/
theorem shape_inv (c : Col d k) {z : ℂ} (hz : 0 < z.im) (a b : ℂ) :
    shape c (Q (-1/z)) (a*(-1/z)+b) (a*θ) =
      z^(12*k) * shape c (Q z) (b*z-a) (b*θ) := by
  let t : UpperHalfPlane := ⟨z,hz⟩
  exact inversion c.2.2.isLt.le t.ne_zero (inv₄ t) (inv₆ t) (inv₂ t) a b

theorem H_inv (c : Col d k) {z : ℂ} (hz : 0 < z.im) :
    H c (Q (-1/z)) = z^(12*k) * shape c (Q z) z θ := by
  simpa [H] using shape_inv c hz 0 1

/-- Equation (3). -/
theorem transform (c : Col d k) {z : ℂ} (hz : 0 < z.im) :
    H c (Q (-1/z)) = z^(12*k) * θ ^ weight c.1 * Hhat c (Q z) (z/θ) := by
  have h := homogeneous (k := k) (u := idx c.1) (h := c.2.2.val)
    c.2.1.isLt.le (U (Q z)) (V (Q z)) (W (Q z)) (z/θ) 1 θ
  rw [mul_div_cancel₀ _ theta_ne, mul_one, degree_eq] at h
  rw [H_inv c hz, mul_assoc]
  exact congrArg (fun t => z^(12*k) * t) h

@[expose] def xval (r : ℚ) : ℂ := ((π * exp (r : ℝ) : ℝ) : ℂ)

theorem matched (c : Col d k) (r : ℚ) {z : ℂ} (hz : 0 < z.im) :
    Complex.exp ((freq c.1 : ℂ) * ((r : ℝ) : ℂ)) * H c (Q (-1/z)) =
      z^(12*k) * θ^(8*d) * ((2*xval r)^freq c.1 * Hhat c (Q z) (z/θ)) := by
  have h := matching (k := k) (h := c.2.2.val) (idx_lt c.1).le c.2.1.isLt.le
    (r : ℝ) (U (Q z)) (V (Q z)) (W (Q z)) (z/θ)
  rw [reindex, mul_div_cancel₀ _ theta_ne] at h
  rw [H_inv c hz, mul_left_comm, mul_assoc (z^(12*k))]
  exact congrArg (fun t => z^(12*k)*t) h

@[expose] def F (r : ℚ) (p : Var d k L → ℤ) (t q : ℂ) :=
  ∑ v : Var d k L, ((p v : ℂ) * H v.1 q) * ordinary r.num r.den (freq v.1.1) v.2 t

@[expose] def Fhat (r : ℚ) (p : Var d k L → ℤ) (t q X : ℂ) :=
  ∑ v : Var d k L, ((p v : ℂ) * (2*xval r)^freq v.1.1 * Hhat v.1 q X) *
    fitted r.num r.den (freq v.1.1) v.2 (r : ℝ) t

/-- Equation (4) with the common power of θ outside the entire sum. -/
theorem F_transform (r : ℚ) (p : Var d k L → ℤ) (t : ℂ) {z : ℂ} (hz : 0 < z.im) :
    F r p t (Q (-1/z)) = z^(12*k) * θ^(8*d) * Fhat r p t (Q z) (z/θ) := by
  unfold F Fhat
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [ordinary_eq _ _ _ _ ((r : ℝ) : ℂ)]
  have h := matched v.1 r hz
  linear_combination (p v : ℂ) * fitted r.num r.den (freq v.1.1) v.2 (r : ℝ) t * h

@[expose] def g (r : ℚ) (p : Var d k L → ℤ) (j : ℕ) (q : ℂ) :=
  iteratedDeriv j (fun t => F r p t q) 0

@[expose] def ghat (r : ℚ) (p : Var d k L → ℤ) (j : ℕ) (q X : ℂ) :=
  iteratedDeriv j (fun t => Fhat r p t q X) 0

theorem g_formula (r : ℚ) (p : Var d k L → ℤ) (j : ℕ) (q : ℂ) :
    g r p j q = ∑ v : Var d k L,
      ((p v * integerAtZero r.num r.den (freq v.1.1) v.2 j : ℤ) : ℂ) * H v.1 q := by
  have ha (n l : ℕ) : AnalyticAt ℂ (ordinary r.num r.den n l) 0 := by
    unfold ordinary
    fun_prop
  unfold g F
  rw [iteratedDeriv_fun_sum (f := fun (v : Var d k L) t =>
    ((p v : ℂ) * H v.1 q) * ordinary r.num r.den (freq v.1.1) v.2 t)
    (fun v _ => (analyticAt_const.mul (ha ..)).contDiffAt)]
  apply sum_congr rfl
  intro v _
  rw [iteratedDeriv_const_mul_field, derivative_at_zero, Int.cast_mul]
  ring

theorem g_transform (r : ℚ) (p : Var d k L → ℤ) (j : ℕ) {z : ℂ} (hz : 0 < z.im) :
    g r p j (Q (-1/z)) = z^(12*k) * θ^(8*d) * ghat r p j (Q z) (z/θ) := by
  unfold g ghat
  simp_rw [F_transform r p _ hz]
  rw [iteratedDeriv_const_mul_field]

end
end MixedPowers.Fit
