module

public import MixedPowers.Derivatives
public import MixedPowers.Box
public import MixedPowers.Arithmetic

public section

/-!
# Why the shifted basis works

The two versions of the exponential in §3 differ by a constant. At the
fitting point the polynomial is a pure power of the displacement. At the
origin we expand it in ordinary powers, which makes integrality explicit.
-/

namespace MixedPowers.Shift
open Finset Derivatives
noncomputable section

@[expose] def fitted (A : ℤ) (B n l : ℕ) (r t : ℂ) :=
  ((B : ℂ) * t - A)^l * Complex.exp (n * (t - r))

@[expose] def ordinary (A : ℤ) (B n l : ℕ) (t : ℂ) :=
  ((B : ℂ) * t - A)^l * Complex.exp (n * t)

/-- The integer D in equation (6). The descending factorial is zero when i < l. -/
@[expose] def entry (B n l i : ℕ) : ℕ := B^l * atZero n l i

theorem entry_eq (B n l i : ℕ) :
    entry B n l i = if l ≤ i then B^l * i.descFactorial l * n^(i-l) else 0 := by
  by_cases h : l ≤ i
  · simp [entry, atZero, h, mul_assoc]
  · simp [entry, atZero, h, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : i < l)]

theorem analytic_fitted (A : ℤ) (B n l : ℕ) (r t : ℂ) :
    AnalyticAt ℂ (fitted A B n l r) t := by
  unfold fitted
  fun_prop

theorem derivative_at_shift {A : ℤ} {B : ℕ} {r : ℂ} (hr : (B : ℂ) * r = A)
    (n l i : ℕ) :
    iteratedDeriv i (fitted A B n l r) r = (entry B n l i : ℂ) := by
  have he : fitted A B n l r = fun t => (B : ℂ)^l * term n l (t-r) := by
    funext t
    unfold fitted term
    rw [← hr, ← mul_sub, mul_pow, mul_assoc]
  rw [he, iteratedDeriv_const_mul_field _ (fun t => term n l (t-r)),
    iteratedDeriv_comp_sub_const]
  simp only [sub_self, term_zero]
  simp [entry]

theorem ordinary_eq (A : ℤ) (B n l : ℕ) (r t : ℂ) :
    ordinary A B n l t = Complex.exp (n*r) * fitted A B n l r t := by
  unfold ordinary fitted
  rw [mul_left_comm (Complex.exp _), ← Complex.exp_add, mul_sub, add_sub_cancel]

@[expose] def coeff (A : ℤ) (B l j : ℕ) : ℤ :=
  (B : ℤ)^j * (-A)^(l-j) * l.choose j

theorem expansion (A : ℤ) (B n l : ℕ) :
    ordinary A B n l = fun t =>
      ∑ j ∈ range (l+1), (coeff A B l j : ℂ) * term n j t := by
  funext t
  unfold ordinary
  rw [sub_eq_add_neg, add_pow, sum_mul]
  apply sum_congr rfl
  intro j _
  unfold coeff term
  push_cast
  rw [mul_pow]
  ring

@[expose] def integerAtZero (A : ℤ) (B n l i : ℕ) : ℤ :=
  ∑ j ∈ range (l+1), coeff A B l j * atZero n j i

/-- Every derivative used to define the g_j has an integer multiplier. -/
theorem derivative_at_zero (A : ℤ) (B n l i : ℕ) :
    iteratedDeriv i (ordinary A B n l) 0 = (integerAtZero A B n l i : ℂ) := by
  rw [expansion, iteratedDeriv_fun_sum
    (f := fun j t => (coeff A B l j : ℂ) * term n j t) (fun j _ =>
    ((analyticAt_const (v := (coeff A B l j : ℂ))).mul (analytic_term n j 0)).contDiffAt)]
  simp only [integerAtZero, iteratedDeriv_const_mul_field, term_zero, Int.cast_sum,
    Int.cast_mul, Int.cast_natCast]

theorem rational_center (r : ℚ) :
    (r.den : ℂ) * ((r : ℝ) : ℂ) = (r.num : ℂ) := by
  have hd : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [Complex.ofReal_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd]

/-- Passing from shifted powers to ordinary powers is upper triangular.
We only need that no nonzero array goes to zero. -/
theorem unshift_ne {ι : Type} {L : ℕ} (r : ℚ) {p : ι × Fin L → ℤ} (hp : p ≠ 0) :
    ∃ (c : ι) (j : Fin L), (∑ l : Fin L, p (c,l) * coeff r.num r.den l j) ≠ 0 := by
  obtain ⟨⟨c,l⟩,hl⟩ := Function.ne_iff.mp hp
  let S := univ.filter (fun i : Fin L => p (c,i) ≠ 0)
  have hne : S.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  let j := S.max' hne
  have hj : p (c,j) ≠ 0 := (mem_filter.mp (max'_mem S hne)).2
  refine ⟨c,j,?_⟩
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    simpa [coeff] using mul_ne_zero hj (pow_ne_zero j.val hd)
  · intro i _ hij
    by_cases hi : p (c,i) = 0
    · simp [hi]
    have hle : i ≤ j := le_max' S i (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have hlt : i.val < j.val := lt_of_le_of_ne hle (fun h => hij (Fin.ext h))
    simp [coeff, Nat.choose_eq_zero_of_lt hlt]


end
end MixedPowers.Shift
