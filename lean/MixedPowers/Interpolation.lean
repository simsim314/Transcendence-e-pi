module

public import MixedPowers.Grouping
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/-!
# Prescribing derivatives at several points

Page 2 uses ordinary derivatives, including order zero. A polynomial in the
kernel has at least Y L roots counted with multiplicity. This forces the
kernel to vanish and gives interpolation by equality of dimensions.
-/

namespace MixedPowers.Interpolation
open Polynomial Module
noncomputable section

variable {Y L : ℕ}

/-- Collect the first L derivatives at each of the Y frequencies. -/
@[expose] def samples (x : Fin Y → ℂ) (L : ℕ) :
    degreeLT ℂ (Y*L) →ₗ[ℂ] (Fin Y → Fin L → ℂ) where
  toFun := fun p i j => (derivative^[j.val] (p.val : ℂ[X])).eval (x i)
  map_add' := by
    intro p q
    funext i j
    simp only [Submodule.coe_add, ← pow_apply_eq_iterate, map_add, eval_add, Pi.add_apply]
  map_smul' := by
    intro a p
    funext i j
    simp only [Submodule.coe_smul_of_tower, iterate_derivative_smul, eval_smul,
      RingHom.id_apply, Pi.smul_apply]

/-- Count the multiplicities at the selected distinct points. -/
theorem degree_bound {x : Fin Y → ℂ} (hx : Function.Injective x) {p : ℂ[X]}
    (hp : p ≠ 0)
    (hz : ∀ (i : Fin Y) (j : Fin L), (derivative^[j.val] p).eval (x i) = 0) :
    Y * L ≤ p.natDegree := by
  classical
  by_cases hL : L = 0
  · simp [hL]
  have hc (i : Fin Y) : L ≤ p.roots.count (x i) := by
    rw [count_roots]
    have h : L - 1 < p.rootMultiplicity (x i) := by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative hp
      intro m hm
      exact hz i ⟨m, by omega⟩
    omega
  let S := Finset.univ.image x
  have hcard : S.card = Y := by
    rw [show S = Finset.univ.image x from rfl, Finset.card_image_of_injective _ hx]
    simp
  have hs : S ⊆ p.roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le
      (Nat.pos_of_ne_zero hL) (hc i)))
  calc
    Y * L = ∑ _t ∈ S, L := by simp [hcard]
    _ ≤ ∑ t ∈ S, p.roots.count t := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hc i
    _ ≤ ∑ t ∈ p.roots.toFinset, p.roots.count t := Finset.sum_le_sum_of_subset hs
    _ = p.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := card_roots' p

/-- Hermite interpolation, with the strict degree bound used in the article. -/
theorem prescribe {x : Fin Y → ℂ} (hx : Function.Injective x)
    (values : Fin Y → Fin L → ℂ) :
    ∃ p : degreeLT ℂ (Y*L), samples x L p = values := by
  let : FiniteDimensional ℂ (degreeLT ℂ (Y*L)) :=
    (degreeLTEquiv ℂ (Y*L)).symm.finiteDimensional
  have hi : Function.Injective (samples x L) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    apply Subtype.ext
    change p.val = 0
    by_contra hne
    have hz : ∀ (i : Fin Y) (j : Fin L), (derivative^[j.val] p.val).eval (x i) = 0 :=
      fun i j => congrFun (congrFun hp i) j
    have hdeg := mem_degreeLT.mp p.property
    rw [degree_eq_natDegree hne] at hdeg
    exact (not_lt_of_ge (degree_bound hx hne hz)) (WithBot.coe_lt_coe.mp hdeg)
  have hd : finrank ℂ (degreeLT ℂ (Y*L)) = finrank ℂ (Fin Y → Fin L → ℂ) := by
    rw [(degreeLTEquiv ℂ (Y*L)).finrank_eq, finrank_pi, finrank_pi_fintype]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi values

/-- Each frequency may use its own linear map on the derivative values.
Interpolation then gives exactly the isolation used in the rank argument. -/
theorem separates {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {x : Fin Y → ℂ} (hx : Function.Injective x)
    (p : Fin Y → V →ₗ[ℂ] W) (A : Fin Y → (Fin L → ℂ) →ₗ[ℂ] W)
    (rows : degreeLT ℂ (Y*L) → V) (hrows : Function.Surjective rows)
    (heval : ∀ q i, p i (rows q) = A i (samples x L q i)) : Grouping.Separates p := by
  intro i v
  obtain ⟨q, rfl⟩ := hrows v
  obtain ⟨a, ha⟩ := prescribe hx (fun j => if j = i then samples x L q j else 0)
  refine ⟨rows a, fun j => ?_⟩
  rw [heval, ha, heval]
  by_cases hj : j = i <;> simp [hj]

end
end MixedPowers.Interpolation
