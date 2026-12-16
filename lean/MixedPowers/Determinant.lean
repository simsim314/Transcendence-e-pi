module

public import MixedPowers.Orders

public section

/-!
# The determinant carries one factor per independent row

Extend a basis of the original space to a basis of the enlarged space.
Only the original basis vectors contribute to the guaranteed order.
-/

namespace MixedPowers.Det
open Cusp Enlargement Wron Module UpperHalfPlane Finset Filter
open scoped Topology
noncomputable section
variable {U V : Submodule ℂ Functions} {m N : ℕ}

@[expose] def family (B : Basis (Fin m) ℂ V) (j : Fin m) := up (B j).val
@[expose] def wr (B : Basis (Fin m) ℂ V) : Functions :=
  fun z => (jets (family B) z).det

theorem independent (B : Basis (Fin m) ℂ V) (h : ∀ f ∈ V, Regular 0 f) :
    IndependentOn upperHalfPlaneSet (family B) := by
  intro z hz a ha
  have hc : AnalyticOnNhd ℂ (combo (family B) a) upperHalfPlaneSet :=
    fun _ ht => combo_an _ _ (fun i => (h _ (B i).property).analytic ht)
  have he := hc.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 0) (fun _ _ => analyticAt_const)
    (convex_halfSpace_im_gt 0).isPreconnected hz ha
  have hi := B.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  apply funext
  apply Fintype.linearIndependent_iff.mp hi a
  funext w
  rw [Finset.sum_apply w _ (fun i => a i • (V.subtype ∘ B) i)]
  simpa only [combo, family, up_coe, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Submodule.subtype_apply, Pi.zero_apply] using! he (show (w:ℂ) ∈ upperHalfPlaneSet from w.im_pos)

theorem nonzero (B : Basis (Fin m) ℂ V) (h : ∀ f ∈ V, Regular 0 f) :
    ∃ z : ℍ, wr B z ≠ 0 := by
  obtain ⟨z,hz,hne⟩ := nonvanishing isOpen_upperHalfPlaneSet
    ⟨Complex.I,show 0 < Complex.I.im by simp⟩
    (fun _ ht i => (h _ (B i).property).analytic ht) (independent B h)
  exact ⟨⟨z,hz⟩,hne⟩

theorem wr_order (B : Basis (Fin m) ℂ V) (b : Fin m → ℕ)
    (h : ∀ i, Regular (b i) (B i).val) : Regular (∑ i, b i) (wr B) := by
  let v (σ : Equiv.Perm (Fin m)) (j : Fin m) := Regular.D (σ j).val (B j).val
  let c (σ : Equiv.Perm (Fin m)) := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let t (σ : Equiv.Perm (Fin m)) : Functions := c σ • ∏ j, v σ j
  have he : wr B = ∑ σ, t σ := by
    funext z
    rw [wr, Matrix.det_apply', Finset.sum_apply z _ t]
    apply sum_congr rfl
    intro σ _
    simp only [t, c, Pi.smul_apply, smul_eq_mul, Finset.prod_apply, v, Regular.D,
      jets, Matrix.of_apply, family]
  rw [he]
  exact .sum _ _ fun σ _ =>
    (Regular.prod _ b (v σ) fun i _ => (h i).diff _).scale (c σ)

theorem adapted [FiniteDimensional ℂ V] (huv : U ≤ V)
    (hu : ∀ f ∈ U, Regular N f) (hv : ∀ f ∈ V, Regular 0 f) :
    ∃ B : Basis (Fin (finrank ℂ V)) ℂ V, Regular (N * finrank ℂ U) (wr B) := by
  classical
  let := Submodule.finiteDimensional_of_le huv
  let A := Module.finBasis ℂ U
  let a := Submodule.inclusion huv ∘ A
  have hi : LinearIndependent ℂ a := A.linearIndependent.map' (Submodule.inclusion huv)
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective huv))
  let hs := hi.linearIndepOn_id
  let E := Basis.extend hs
  let e := E.indexEquiv (Module.finBasis ℂ V)
  let B := E.reindex e
  let ι (i : Fin (finrank ℂ U)) := e ⟨a i,hs.subset_extend (Set.subset_univ _) ⟨i,rfl⟩⟩
  have he (i) : B (ι i) = a i := by
    rw [show B = E.reindex e from rfl, Basis.reindex_apply]
    unfold ι
    rw [Equiv.symm_apply_apply]
    exact Basis.extend_apply_self _ _
  have hin : Function.Injective ι := by
    intro i j hij
    exact hi.injective (by rw [← he i, ← he j, hij])
  let s := univ.image ι
  let b (j) := if j ∈ s then N else 0
  have hb (j) : Regular (b j) (B j).val := by
    by_cases hj : j ∈ s
    · rw [show b j = N from ite_eq_left hj]
      obtain ⟨i,_,rfl⟩ := mem_image.mp hj
      rw [he]
      exact hu _ (A i).property
    · rw [show b j = 0 from ite_eq_right hj]
      exact hv _ (B j).property
  have hn : ∑ j, b j = N * finrank ℂ U := by
    simp only [b, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      smul_eq_mul, s, card_image_of_injective _ hin, card_univ, Fintype.card_fin, Nat.mul_comm]
  exact ⟨B,hn ▸ wr_order B b hb⟩

end
end MixedPowers.Det
