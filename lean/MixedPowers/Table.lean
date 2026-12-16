module

public import MixedPowers.Expansion

public section

/-!
# The actual coefficient table of equation (6)

An index i counts choices of the constant 12 in the binomial. Its power
of X is s−i. This gives the entries using only finite integer arithmetic.
The convergence statements below identify these coefficients with the
analytic function, before estimating any derivative.
-/

namespace MixedPowers.Fit
open Finset PowerSeries Eis Shift
noncomputable section

variable {d k L : ℕ}

@[expose] def copies (c : Col d k) := 2*c.2.1.val
@[expose] def scalar (c : Col d k) (i : ℕ) : ℤ := 12^i * (copies c).choose i
@[expose] def block (c : Col d k) (i : ℕ) :=
  PowerSeries.C (scalar c i) * frontSeries c * e2^(copies c - i)
@[expose] def piece (c : Col d k) (i : ℕ) (q : ℂ) :=
  (scalar c i : ℂ) * front c q * W q^(copies c - i)

theorem piece_series (c : Col d k) (i : ℕ) : Expands (block c i) (piece c i) :=
  ((Expands.const (scalar c i)).mul (front_series c)).mul (w_series.pow _)

theorem copies_le (c : Col d k) : copies c ≤ weight c.1 := by
  unfold copies weight freq
  omega

theorem binomial (c : Col d k) (q X : ℂ) :
    Hhat c q X = ∑ i ∈ range (copies c + 1), piece c i q * X^(weight c.1 - i) := by
  rw [Hhat_formula, add_comm (X * W q), add_pow, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ copies c := Nat.le_of_lt_succ (mem_range.mp hi)
  have hw : weight c.1 - i = weight c.1 - copies c + (copies c - i) := by
    have := copies_le c
    omega
  rw [hw, pow_add]
  unfold piece scalar copies
  push_cast
  rw [mul_pow]
  ring

@[expose] def table (c : Col d k) (m w : ℕ) : ℤ :=
  ∑ i ∈ range (copies c + 1), if weight c.1 - i = w then coeff m (block c i) else 0

theorem table_eval (c : Col d k) (m : ℕ) (X : ℂ) :
    (∑ w ∈ range (8*d+1), (table c m w : ℂ) * X^w) =
    ∑ i ∈ range (copies c+1), ((coeff m (block c i) : ℤ) : ℂ) * X^(weight c.1-i) := by
  simp only [table, Int.cast_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h : weight c.1 - i ∈ range (8*d+1) := mem_range.mpr (by have := weight_bound c.1; omega)
  rw [sum_eq_single_of_mem _ h]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

theorem table_series (c : Col d k) (q X : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun m => (∑ w ∈ range (8*d+1), (table c m w : ℂ) * X^w) * q^m)
      (Hhat c q X) := by
  rw [binomial]
  have h := hasSum_sum (s := range (copies c+1))
    (f := fun i m => (((coeff m (block c i) : ℤ) : ℂ) * q^m) * X^(weight c.1-i))
    (a := fun i => piece c i q * X^(weight c.1-i))
    (fun i _ => (piece_series c i q hq).mul_right _)
  apply h.congr_fun
  intro m
  rw [table_eval, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

/-- f_m from Section 5, as an entire function of t. -/
@[expose] def part (r : ℚ) (p : Var d k L → ℤ) (m : ℕ) (X t : ℂ) :=
  ∑ w ∈ range (8*d+1), X^w * component r (xval r) table p m w t

theorem part_analytic (r : ℚ) (p : Var d k L → ℤ) (m : ℕ) (X t : ℂ) :
    AnalyticAt ℂ (part r p m X) t := by
  unfold part
  exact Finset.analyticAt_fun_sum _ fun w _ => analyticAt_const.mul (component_analytic ..)

theorem Fhat_series (r : ℚ) (p : Var d k L → ℤ) (t q X : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun m => part r p m X t * q^m) (Fhat r p t q X) := by
  let a (v : Var d k L) := (p v : ℂ) * (2*xval r)^freq v.1.1 *
    fitted r.num r.den (freq v.1.1) v.2 (r : ℝ) t
  have h := hasSum_sum (s := univ)
    (f := fun v m => a v * ((∑ w ∈ range (8*d+1), (table v.1 m w : ℂ)*X^w) * q^m))
    (a := fun v => a v * Hhat v.1 q X)
    (fun v _ => (table_series v.1 q X hq).mul_left _)
  have he : Fhat r p t q X = ∑ v, a v * Hhat v.1 q X := by
    unfold Fhat a
    apply sum_congr rfl
    intro v _
    ring
  rw [he]
  apply h.congr_fun
  intro m
  simp only [part, component, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  unfold a
  ring

theorem part_zero {M S : ℕ} (r : ℚ) (p : Var d k L → ℤ)
    (hp : ∀ (m : Fin M) (w : Fin (8*d+1)) (i : Fin S),
      iteratedDeriv i (component r (xval r) table p m w) (r : ℝ) = 0)
    (m : ℕ) (hm : m < M) (X : ℂ) (i : ℕ) (hi : i < S) :
    iteratedDeriv i (part r p m X) (r : ℝ) = 0 := by
  unfold part
  rw [iteratedDeriv_fun_sum (f := fun w t => X^w * component r (xval r) table p m w t)
    (fun w _ => (analyticAt_const.mul (component_analytic ..)).contDiffAt)]
  apply sum_eq_zero
  intro w hw
  rw [iteratedDeriv_const_mul_field]
  have h : iteratedDeriv i (component r (xval r) table p m w) (r : ℝ) = 0 :=
    hp ⟨m,hm⟩ ⟨w,mem_range.mp hw⟩ ⟨i,hi⟩
  rw [h, mul_zero]

theorem fit_series {G Y T h : ℕ} (r : ℚ)
    (a : Fin d → Fin h → ℤ) (b : Fin h → ℂ)
    (hx : ∀ u, (2*xval r)^freq u = ∑ s, (a u s : ℂ) * b s)
    (hd : d = G*Y) (hg : 18*h*T^2 ≤ G) (hdp : 0 < d) (hk : 0 < k) (hL : 0 < L)
    {B : ℝ} (hB : 1 ≤ B)
    (hmat : ∀ (row : Row d (T*k) (T*Y*L) h) (v : Var d k L),
      |(matrix r.den table a row v : ℝ)| ≤ B) :
    ∃ p : Var d k L → ℤ, p ≠ 0 ∧ (∀ v, |p v| ≤ ⌈3 * ((d^2*k*L : ℕ) : ℝ) * B⌉) ∧
      ∀ m < T*k, ∀ X : ℂ, ∀ i < T*Y*L, iteratedDeriv i (part r p m X) (r : ℝ) = 0 := by
  obtain ⟨p,hp,hb,hz⟩ := choose r (xval r) table a b hx hd hg hdp hk hL hB hmat
  exact ⟨p,hp,hb,part_zero r p hz⟩

end
end MixedPowers.Fit
