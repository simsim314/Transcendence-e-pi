module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Choose

public section

/-!
# Grouping the column ranks in Section 7

V is the space spanned by the rows. Each map p i keeps the columns of
one frequency. If a row can be reproduced on those columns and set to zero
on the others in its group, we can prescribe all the projections in the
group independently. This explains why a whole group costs only one rank.
-/

namespace MixedPowers.Grouping
open Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] {Y G : ℕ}

/-- The property supplied by interpolation within one group. -/
@[expose] def Separates (p : Fin Y → V →ₗ[ℂ] W) : Prop :=
  ∀ (i : Fin Y) (v : V), ∃ w : V, ∀ j : Fin Y, p j w = if j = i then p j v else 0

theorem rank_of_group (p : Fin Y → V →ₗ[ℂ] W) (h : Separates p) :
    ∑ i, finrank ℂ (LinearMap.range (p i)) ≤ finrank ℂ V := by
  let P := LinearMap.pi (fun i => (p i).rangeRestrict)
  have hP : Function.Surjective P := by
    intro y
    have hpre : ∀ i, ∃ v : V, p i v = (y i).val := fun i => (y i).property
    choose v hv using hpre
    choose w hw using fun i => h i (v i)
    refine ⟨∑ i, w i, ?_⟩
    funext j
    apply Subtype.ext
    change p j (∑ i, w i) = (y j).val
    rw [map_sum]
    simp [hw, hv]
  have hr := LinearMap.finrank_le_finrank_of_surjective hP
  rw [finrank_pi_fintype] at hr
  exact hr

/-- Sum the one-group estimate. -/
theorem sum_of_ranks (p : Fin G → Fin Y → V →ₗ[ℂ] W) (h : ∀ g, Separates (p g)) :
    ∑ g, ∑ i, finrank ℂ (LinearMap.range (p g i)) ≤ G * finrank ℂ V := by
  calc
    _ ≤ ∑ _g : Fin G, finrank ℂ V :=
      Finset.sum_le_sum fun g _ => rank_of_group (p g) (h g)
    _ = _ := by simp

end MixedPowers.Grouping
