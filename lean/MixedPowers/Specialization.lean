module

public import MixedPowers.Rows

public section

/-!
# Section 8. Recovering the two polynomial variables

The orbit of (0,1) under the two changes of variable has infinitely many
points on each of infinitely many parallel lines. A polynomial vanishing
on this orbit vanishes everywhere. Homogeneity then isolates each frequency.
-/

namespace MixedPowers.Specialization
open Fit ShortArc Columns Finset Polynomial
noncomputable section

variable {d k : ℕ}
abbrev Weights (d k : ℕ) := Col d k → ℂ

@[expose] def forms (w : Weights d k) (q x y : ℂ) :=
  ∑ c, w c * shape c q x y
@[expose] def phi (w : Weights d k) (a b z : ℂ) :=
  forms w (Q z) (a*z+b) (a*θ)

theorem periodic (z : ℂ) : Q (z+1) = Q z := by
  simp only [Q, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add, mul_one]
  exact Complex.exp_periodic _

theorem translate (w : Weights d k) (a b z : ℂ) :
    phi w a b (z+1) = phi w a (b+a) z := by
  rw [phi, periodic, phi, show a*(z+1)+b = a*z+(b+a) by ring]

theorem invert (w : Weights d k) (a b : ℂ) {z : ℂ} (hz : 0 < z.im) :
    phi w a b (-1/z) = z^(12*k) * phi w b (-a) z := by
  unfold phi forms
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [shape_inv c hz, sub_eq_add_neg, mul_left_comm]

@[expose] def Vanishes (w : Weights d k) (a b : ℂ) :=
  ∀ z : ℂ, 0 < z.im → phi w a b z = 0

theorem Vanishes.next {w : Weights d k} {a b : ℂ} (h : Vanishes w a b) :
    Vanishes w a (b+a) := by
  intro z hz
  rw [← translate]
  exact h _ (by simpa using hz)

theorem Vanishes.turn {w : Weights d k} {a b : ℂ} (h : Vanishes w a b) :
    Vanishes w b (-a) := by
  intro z hz
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  have hi : 0 < (-1/z).im := by
    let τ : UpperHalfPlane := ⟨z,hz⟩
    have hh := (ModularGroup.S • τ : UpperHalfPlane).im_pos
    change 0 < ((ModularGroup.S • τ : UpperHalfPlane) : ℂ).im at hh
    rw [Eis.inv_coe] at hh
    exact hh
  have he := h _ hi
  rw [invert w a b hz] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)

theorem Vanishes.repeat_add {w : Weights d k} {a b : ℂ} (h : Vanishes w a b) (n : ℕ) :
    Vanishes w a (b + n*a) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have he : b+((n+1 : ℕ) : ℂ)*a = b+n*a+a := by push_cast; ring
    rw [he]
    exact ih.next

/-- Evaluate the same expression with polynomial inputs. -/
@[expose] def liftPoly (w : Weights d k) (q : ℂ) (P R : ℂ[X]) : ℂ[X] :=
  ∑ c, C (w c) * (C (front c q) * P^(weight c.1 - copies c) *
    (P * C (Eis.W q) + C 12 * R)^(copies c))

theorem eval_lift (w : Weights d k) (q : ℂ) (P R : ℂ[X]) (t : ℂ) :
    (liftPoly w q P R).eval t = forms w q (P.eval t) (R.eval t) := by
  simp only [liftPoly, forms, eval_finsetSum, eval_mul, eval_add, eval_pow, eval_C,
    copies, shape_formula]

theorem poly_zeros (P : ℂ[X]) {f : ℕ → ℂ} (hf : Function.Injective f)
    (h : ∀ n : ℕ, P.eval (f n) = 0) (z : ℂ) : P.eval z = 0 := by
  have hp : P = 0 := P.eq_zero_of_infinite_isRoot
    ((Set.infinite_range_of_injective hf).mono (by rintro _ ⟨n,rfl⟩; exact h n))
  simp [hp]

theorem all_pairs (w : Weights d k) (h : Vanishes w 0 1)
    (z : ℂ) (hz : 0 < z.im) (a b : ℂ) : phi w a b z = 0 := by
  have h1 : Vanishes w 1 0 := by simpa using h.turn
  have line (j : ℕ) : phi w (j+1) b z = 0 := by
    have hj : (j : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have ht : Vanishes w 1 (j+1) := by simpa using h1.repeat_add (j+1)
    let P := liftPoly w (Q z) (C (((j : ℂ)+1)*z) + X) (C (((j : ℂ)+1)*θ))
    have he (t : ℂ) : P.eval t = phi w (j+1) t z := by simp [P, eval_lift, phi]
    rw [← he]
    apply poly_zeros P (f := fun n => -1 + (n : ℂ) * (j+1))
    · intro n m hnm
      exact Nat.cast_injective (mul_right_cancel₀ hj (add_left_cancel hnm))
    · intro n
      rw [he]
      exact ht.turn.repeat_add n z hz
  let P := liftPoly w (Q z) (X * C z + C b) (X * C θ)
  have he (t : ℂ) : P.eval t = phi w t b z := by simp only [P, eval_lift, phi, eval_add, eval_mul, eval_X, eval_C]
  rw [← he]
  apply poly_zeros P (f := fun j => (j : ℂ)+1)
  · intro i j hij
    exact Nat.cast_injective (add_right_cancel hij)
  · intro j
    rw [he]
    exact line j

theorem recover (w : Weights d k) (h : Vanishes w 0 1) {z : ℂ} (hz : 0 < z.im)
    (x y : ℂ) : forms w (Q z) x y = 0 := by
  have he := all_pairs w h z hz (y/θ) (x-y/θ*z)
  rwa [phi, add_sub_cancel, div_mul_cancel₀ _ theta_ne] at he

theorem powers {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℂ) (hn : Function.Injective n)
    (h : ∀ t : ℂ, ∑ i, a i * t^(n i) = 0) (i : ι) : a i = 0 := by
  classical
  have hp : ∑ j, C (a j) * X^(n j) = (0 : ℂ[X]) := by
    apply Polynomial.funext
    intro t
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_X, eval_pow, eval_zero] using h t
  have he := congrArg (fun P : ℂ[X] => P.coeff (n i)) hp
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, hn.eq_iff] using he

theorem by_frequency (w : Weights d k) (h : Vanishes w 0 1) {z : ℂ} (hz : 0 < z.im)
    (u : Fin d) (y : ℂ) :
    (∑ v : Fin d × Fin k, w (u,v) * shape (u,v) (Q z) 1 y) = 0 := by
  apply powers weight (fun i => ∑ v : Fin d × Fin k, w (i,v) * shape (i,v) (Q z) 1 y) _ _ u
  · intro i j he
    apply Fin.ext
    unfold weight freq at he
    omega
  · intro t
    rw [← recover w h hz (t*1) (t*y), forms, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro v _
    have hh := homogeneous (k := k) (u := idx i) (h := v.2.val) v.1.isLt.le
      (Eis.U (Q z)) (Eis.V (Q z)) (Eis.W (Q z)) 1 y t
    rw [degree_eq] at hh
    change w (i,v) * shape (i,v) (Q z) 1 y * t^weight i =
      w (i,v) * shape (i,v) (Q z) (t*1) (t*y)
    unfold shape
    simp only [hh]
    ring

theorem by_replacement (w : Weights d k) (h : Vanishes w 0 1) {z : ℂ} (hz : 0 < z.im)
    (u v : Fin d) : ∑ j : Fin k, w (u,v,j) * front (u,v,j) (Q z) = 0 := by
  apply powers (fun i : Fin d => 2*i.val)
    (fun i => ∑ j : Fin k, w (u,i,j) * front (u,i,j) (Q z)) _ _ v
  · intro i j he
    apply Fin.ext
    change 2*i.val = 2*j.val at he
    omega
  · intro t
    have he := by_frequency w h hz u ((t-Eis.W (Q z))/12)
    rw [Fintype.sum_prod_type] at he
    have h1 : 1*Eis.W (Q z) + 12*((t-Eis.W (Q z))/12) = t := by ring
    simpa only [shape_formula, h1, one_pow, mul_one, sum_mul, mul_assoc] using he

end
end MixedPowers.Specialization
