module

public import MixedPowers.Columns
public import MixedPowers.Inversion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.Identities

public section

/-!
# Section 2. The three series on the open disk

The functions are defined by explicit integer coefficients. We identify
them with mathlib's normalized Eisenstein series on the upper half-plane,
then prove the exact changes of variable used by the columns. The general
Fourier expansion and slash-action theorems are supplied by mathlib.
-/

namespace MixedPowers.Eis
open Complex Real UpperHalfPlane ModularForm EisensteinSeries ModularGroup
open SlashInvariantForm ShortArc Columns Function
open scoped ArithmeticFunction.sigma MatrixGroups
noncomputable section

@[expose] def a₂ (n : ℕ) : ℤ := if n = 0 then 1 else -24 * (σ 1 n : ℤ)
@[expose] def a₄ (n : ℕ) : ℤ := if n = 0 then 1 else 240 * (σ 3 n : ℤ)
@[expose] def a₆ (n : ℕ) : ℤ := if n = 0 then 1 else -504 * (σ 5 n : ℤ)

@[expose] def value (a : ℕ → ℤ) (q : ℂ) := ∑' n : ℕ, (a n : ℂ) * q^n
@[expose] def U := value a₄
@[expose] def V := value a₆
@[expose] def W := value a₂

theorem Q_eq (z : ℂ) : Q z = Periodic.qParam 1 z := by
  simp [Q, Periodic.qParam]

theorem has₂ (z : ℍ) : HasSum (fun n : ℕ => (a₂ n : ℂ) * Q z ^ n) (E2 z) := by
  simpa [a₂, Q, smul_eq_mul] using hasSum_qExpansion_E2 z

theorem coeff₄ (m : ℕ) : (qExpansion 1 E₄).coeff m = (a₄ m : ℂ) := by
  rw [E_qExpansion_coeff _ (show Even 4 from ⟨2,rfl⟩)]
  by_cases hm : m = 0
  · simp [a₄, hm]
  norm_num [a₄, hm, show bernoulli 4 = -1 / 30 by decide +kernel]

theorem coeff₆ (m : ℕ) : (qExpansion 1 E₆).coeff m = (a₆ m : ℂ) := by
  rw [E_qExpansion_coeff _ (show Even 6 from ⟨3,rfl⟩)]
  by_cases hm : m = 0
  · simp [a₆, hm]
  norm_num [a₆, hm, show bernoulli 6 = 1 / 42 by decide +kernel]

theorem has₄ (z : ℍ) : HasSum (fun n : ℕ => (a₄ n : ℂ) * Q z ^ n) (E₄ z) := by
  simpa only [coeff₄, Q_eq] using
    ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL z

theorem has₆ (z : ℍ) : HasSum (fun n : ℕ => (a₆ n : ℂ) * Q z ^ n) (E₆ z) := by
  simpa only [coeff₆, Q_eq] using
    ModularForm.hasSum_qExpansion E₆ one_pos one_mem_strictPeriods_SL z

theorem disk {a : ℕ → ℤ} {E : ℍ → ℂ}
    (hs : ∀ z : ℍ, HasSum (fun n : ℕ => (a n : ℂ) * Q z ^ n) (E z))
    {q : ℂ} (hq : ‖q‖ < 1) : HasSum (fun n : ℕ => (a n : ℂ)*q^n) (value a q) := by
  apply Summable.hasSum
  by_cases hz : q = 0
  · subst q
    exact (hasSum_single (f := fun n : ℕ => (a n : ℂ)*(0 : ℂ)^n) 0
      (fun n hn => by simp [zero_pow hn])).summable
  let z : ℍ := ⟨_, Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hz⟩
  have he : Q z = q := by rw [Q_eq]; exact Periodic.qParam_right_inv one_ne_zero hz
  simpa only [he] using (hs z).summable

theorem U_sum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (a₄ n : ℂ)*q^n) (U q) := disk has₄ hq
theorem V_sum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (a₆ n : ℂ)*q^n) (V q) := disk has₆ hq
theorem W_sum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (a₂ n : ℂ)*q^n) (W q) := disk has₂ hq

theorem U_eq (z : ℍ) : U (Q z) = E₄ z := (has₄ z).tsum_eq
theorem V_eq (z : ℍ) : V (Q z) = E₆ z := (has₆ z).tsum_eq
theorem W_eq (z : ℍ) : W (Q z) = E2 z := (has₂ z).tsum_eq

theorem inv_coe (z : ℍ) : ((S • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [modular_S_smul]
  simp [div_eq_mul_inv]

theorem inv₄ (z : ℍ) : U (Q (-1 / (z : ℂ))) = (z : ℂ)^4 * U (Q z) := by
  rw [← inv_coe, U_eq, U_eq]
  have h : E₄ (S • z) = denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) S)) z ^ (4 : ℤ) * E₄ z :=
    slash_action_eqn'' (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range) E₄
      (γ := Matrix.SpecialLinearGroup.mapGL ℝ S) ⟨S,rfl⟩ z
  rw [denom_S] at h
  norm_num at h
  exact h

theorem inv₆ (z : ℍ) : V (Q (-1 / (z : ℂ))) = (z : ℂ)^6 * V (Q z) := by
  rw [← inv_coe, V_eq, V_eq]
  have h : E₆ (S • z) = denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) S)) z ^ (6 : ℤ) * E₆ z :=
    slash_action_eqn'' (Γ := (Matrix.SpecialLinearGroup.mapGL ℝ).range) E₆
      (γ := Matrix.SpecialLinearGroup.mapGL ℝ S) ⟨S,rfl⟩ z
  rw [denom_S] at h
  norm_num at h
  exact h

theorem inv₂ (z : ℍ) :
    W (Q (-1 / (z : ℂ))) = (z : ℂ)^2 * W (Q z) + 12 * θ * z := by
  rw [← inv_coe, W_eq, W_eq]
  have h := congrFun (E2_slash_action S) z
  rw [SL_slash_apply, denom_S, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, D2_S,
    riemannZeta_two, zpow_neg] at h
  have hz := z.ne_zero
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hi := Complex.I_ne_zero
  have ht : θ = -Complex.I / (2*π) := by
    unfold θ
    field_simp
    simp [Complex.I_sq]
  rw [ht]
  norm_num at h ⊢
  field_simp at h ⊢
  linear_combination 2 * h

end
end MixedPowers.Eis
