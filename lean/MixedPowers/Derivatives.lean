module

public import MixedPowers.Interpolation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville

public section

/-!
# Detecting a nonzero coefficient at the origin

At zero each derivative is an integer. Interpolation on the frequencies
isolates an individual coefficient.
-/

namespace MixedPowers.Derivatives
open Finset Polynomial
noncomputable section

@[expose] def term (n l : ℕ) (z : ℂ) := z^l * Complex.exp (n*z)

@[expose] def atZero (n l j : ℕ) := j.descFactorial l * n^(j-l)

theorem analytic_term (n l : ℕ) (z : ℂ) : AnalyticAt ℂ (term n l) z := by
  unfold term
  fun_prop

theorem term_zero (n l j : ℕ) : iteratedDeriv j (term n l) 0 = (atZero n l j : ℂ) := by
  unfold term
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_fun_pow_zero, iteratedDeriv_cexp_const_mul, mul_zero,
    Complex.exp_zero, mul_one, apply_ite (fun k : ℕ => (k : ℂ)), Nat.cast_zero, mul_ite, ite_mul, zero_mul]
  by_cases h : l ≤ j
  · rw [sum_ite_eq' _ l, ite_eq_left (mem_range.mpr (by omega))]
    simp only [atZero, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_pow]
    ring
  · rw [sum_ite_eq' _ l, ite_eq_right (by simp; omega)]
    simp [atZero, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : j < l)]

variable {d L : ℕ}

@[expose] def aux (n : Fin d → ℕ) (p : Fin d × Fin L → ℤ) (z : ℂ) :=
  ∑ c, (p c : ℂ) * term (n c.1) c.2 z

theorem analytic_aux (n : Fin d → ℕ) (p : Fin d × Fin L → ℤ) (z : ℂ) :
    AnalyticAt ℂ (aux n p) z := by
  unfold aux
  exact Finset.analyticAt_fun_sum _ fun c _ => analyticAt_const.mul (analytic_term _ _ _)

theorem aux_deriv (n : Fin d → ℕ) (p : Fin d × Fin L → ℤ) (j : ℕ) (z : ℂ) :
    iteratedDeriv j (aux n p) z =
      ∑ c, (p c : ℂ) * iteratedDeriv j (term (n c.1) c.2) z := by
  unfold aux
  rw [iteratedDeriv_fun_sum (f := fun c z => (p c : ℂ) * term (n c.1) c.2 z) (fun c _ =>
    ((analyticAt_const (v := (p c : ℂ))).mul (analytic_term (n c.1) c.2 z)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]

theorem integral_deriv (n : Fin d → ℕ) (p : Fin d × Fin L → ℤ) (j : ℕ) :
    ∃ a : ℤ, iteratedDeriv j (aux n p) 0 = (a : ℂ) := by
  refine ⟨∑ c, p c * (atZero (n c.1) c.2 j : ℤ), ?_⟩
  rw [aux_deriv]
  simp only [term_zero, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

theorem sample_monomials {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (d*L))
    (hdL : 0 < d * L) (n l : ℕ) :
    ∑ j ∈ range (d*L), P.coeff j * (atZero n l j : ℂ) =
      (derivative^[l] P).eval (n : ℂ) := by
  have hp : P.natDegree < d*L := by
    by_cases hz : P = 0
    · simpa [hz] using hdL
    have hdeg := mem_degreeLT.mp hP
    rw [degree_eq_natDegree hz] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow' hp]
  rw [iterate_derivative_sum, eval_finsetSum]
  apply sum_congr rfl
  intro j _
  simp [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, atZero]

/-- Identity (1). A polynomial chooses a linear combination of the derivatives. -/
theorem pairing (n : Fin d → ℕ) (p : Fin d × Fin L → ℤ) (hdL : 0 < d * L)
    (P : degreeLT ℂ (d*L)) :
    ∑ j ∈ range (d*L), P.val.coeff j * iteratedDeriv j (aux n p) 0 =
    ∑ c, (p c : ℂ) * Interpolation.samples (fun i => (n i : ℂ)) L P c.1 c.2 := by
  simp only [aux_deriv, term_zero, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp_rw [mul_left_comm (P.val.coeff _) (p c : ℂ)]
  rw [← mul_sum, sample_monomials P.property hdL]
  rfl

theorem detects (n : Fin d → ℕ) (hn : Function.Injective n)
    (p : Fin d × Fin L → ℤ) (hp : p ≠ 0) :
    ∃ j < d*L, iteratedDeriv j (aux n p) 0 ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, p c ≠ 0 := Function.ne_iff.mp hp
  have hdL : 0 < d*L := Nat.mul_pos (Fin.pos c.1) (Fin.pos c.2)
  have hni : Function.Injective (fun i => (n i : ℂ)) := by
    intro i i' he
    change (n i : ℂ) = (n i' : ℂ) at he
    exact hn (by exact_mod_cast he)
  obtain ⟨P, hP⟩ := Interpolation.prescribe hni
    (fun i (l : Fin L) => if (i,l) = c then (1 : ℂ) else 0)
  have h := pairing n p hdL P
  rw [hP] at h
  by_contra! hz
  rw [sum_eq_zero (fun j hj => by rw [hz j (mem_range.mp hj), mul_zero])] at h
  simp only [Prod.mk.eta, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h
  exact hc (by exact_mod_cast h.symm)

end
end MixedPowers.Derivatives
