module

public import MixedPowers.Reduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/-!
# Making the equations integral

Fixing the degree of the number field comes first. After choosing the finite
list of powers we may clear all its denominators, absorbing the common
denominator in the basis. This leaves integer entries in every column.
-/

namespace MixedPowers.Arithmetic
open Finset

theorem rational_coordinates {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ (h : ℕ) (b : Fin h → ℝ) (r : ℕ → Fin h → ℚ),
      ∀ n, x^n = ∑ j, (r n j : ℝ) * b j := by
  let A := Algebra.adjoin ℚ ({x} : Set ℝ)
  let : Module.Finite ℚ A := Algebra.finite_adjoin_simple_of_isIntegral hx.isIntegral
  let B := Module.finBasis ℚ A
  let y : A := ⟨x, Algebra.subset_adjoin (Set.mem_singleton x)⟩
  refine ⟨Module.finrank ℚ A, fun j => (B j : ℝ), fun n j => B.repr (y^n) j, ?_⟩
  intro n
  have h := congrArg (fun v : A => (v : ℝ)) (B.sum_repr (y^n))
  simpa [y, Algebra.smul_def] using h.symm

theorem clear_list {ι : Type*} [Fintype ι] (r : ι → ℚ) :
    ∃ D : ℕ, (D : ℝ) ≠ 0 ∧ ∃ a : ι → ℤ, ∀ i, (r i : ℝ) = (a i : ℝ) / D := by
  classical
  let D := ∏ i, (r i).den
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (r i).den_ne_zero)
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hd
  have he (i : ι) : ∃ a : ℤ, (r i : ℝ) = (a : ℝ) / D := by
    obtain ⟨k, hk⟩ : (r i).den ∣ D := dvd_prod_of_mem _ (mem_univ i)
    refine ⟨(r i).num * k, ?_⟩
    have hn : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    rw [Rat.cast_def, div_eq_div_iff hn hD, hk]
    push_cast
    ring
  choose a ha using he
  exact ⟨D, hD, a, ha⟩

/-- The dimension h is uniform in the list of frequencies. -/
theorem integral_coordinates {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ h : ℕ, ∀ (d : ℕ) (n : Fin d → ℕ),
      ∃ (b : Fin h → ℝ) (a : Fin d → Fin h → ℤ),
        ∀ i, x^(n i) = ∑ j, (a i j : ℝ) * b j := by
  obtain ⟨h, b, r, hr⟩ := rational_coordinates hx
  refine ⟨h, fun d n => ?_⟩
  obtain ⟨D, _, a, ha⟩ := clear_list (fun i : Fin d × Fin h => r (n i.1) i.2)
  refine ⟨fun j => b j / D, fun i j => a (i,j), fun i => ?_⟩
  rw [hr]
  apply sum_congr rfl
  intro j _
  rw [show (r (n i) j : ℝ) = (a (i,j) : ℝ) / D from ha (i,j)]
  ring

end MixedPowers.Arithmetic
