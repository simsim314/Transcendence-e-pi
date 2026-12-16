module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Pi.Interval
public import Mathlib.Tactic.Linarith

public section

/-!
# Section 1 of the revised argument

With at least twice as many variables as equations, the size of the
coefficients can be allowed to grow linearly with the matrix height.
The index types can be products, as in the coefficient matrix of §4.
-/

namespace MixedPowers.Box
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

theorem count (I : Type*) [Fintype I] [DecidableEq I] {a b : ℤ} (hab : a ≤ b) :
    ((Icc (fun _ : I => a) (fun _ => b)).card : ℝ) =
      ((b : ℝ) + 1 - a) ^ Fintype.card I := by
  classical
  have hc : ((b + 1 - a).toNat : ℝ) = (b : ℝ) + 1 - a := by
    have h : (((b + 1 - a).toNat : ℤ) : ℝ) = (b : ℝ) + 1 - a := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      rfl
    simpa only [Int.cast_natCast] using h
  simp [Pi.card_Icc, Int.card_Icc, hc]

/-- The integer bound D is allowed to be larger than the proposed ceiling. -/
theorem collision (A : I → J → ℤ) {H : ℝ} {D : ℤ}
    (hn : 0 < Fintype.card J) (hm : 2 * Fintype.card I ≤ Fintype.card J)
    (hH : 1 ≤ H) (hd : 3 * Fintype.card J * H ≤ (D : ℝ))
    (hA : ∀ i j, |(A i j : ℝ)| ≤ H) :
    ∃ p : J → ℤ, p ≠ 0 ∧ (∀ j, |p j| ≤ D) ∧ ∀ i, ∑ j, A i j * p j = 0 := by
  classical
  let n := Fintype.card J
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hH' : 0 < H := by linarith
  have hd' : 0 < (D : ℝ) := lt_of_lt_of_le (by positivity) hd
  have hD : 0 < D := by exact_mod_cast hd'
  let B := ⌊(n : ℝ) * H * D⌋
  have hB : 0 ≤ B := Int.floor_nonneg.mpr (by positivity)
  let inputs := Icc (fun _ : J => (0 : ℤ)) (fun _ => D)
  let outputs := Icc (fun _ : I => -B) (fun _ => B)
  let F (v : J → ℤ) (i : I) := ∑ j, A i j * v j
  have hmap : Set.MapsTo F (inputs : Set (J → ℤ)) (outputs : Set (I → ℤ)) := by
    intro v hv
    obtain ⟨hl, hu⟩ := mem_Icc.mp hv
    have hb (i : I) : |F v i| ≤ B := by
      apply Int.le_floor.mpr
      unfold F
      push_cast
      calc
        _ ≤ ∑ j, |(A i j : ℝ) * (v j : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : J, H * (D : ℝ) := by
          apply sum_le_sum
          intro j _
          have h0 : (0 : ℝ) ≤ v j := by exact_mod_cast (show 0 ≤ v j from hl j)
          rw [abs_mul, abs_of_nonneg h0]
          exact mul_le_mul (hA i j) (by exact_mod_cast (show v j ≤ D from hu j)) h0 hH'.le
        _ = _ := by simp [n, mul_assoc]
    exact mem_Icc.mpr ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  have hcard : outputs.card < inputs.card := by
    suffices (outputs.card : ℝ) < (inputs.card : ℝ) by exact_mod_cast this
    dsimp only [inputs, outputs]
    rw [count I (show -B ≤ B by omega), count J hD.le, Int.cast_zero, sub_zero, Int.cast_neg]
    have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
    have hlt : (B : ℝ) + 1 - -B < ((D : ℝ)+1)^2 := by
      have hbase := mul_le_mul_of_nonneg_right hd hd'.le
      change 3 * (n : ℝ) * H * D ≤ (D : ℝ) * D at hbase
      nlinarith [Int.floor_le ((n : ℝ)*H*D)]
    by_cases hm0 : Fintype.card I = 0
    · rw [hm0, pow_zero]
      exact one_lt_pow₀ (by linarith) hn.ne'
    calc
      _ < (((D : ℝ)+1)^2) ^ Fintype.card I :=
        pow_lt_pow_left₀ hlt (by linarith) hm0
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) hm
  obtain ⟨x, hx, y, hy, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_, ?_⟩
  · intro j
    obtain ⟨hx0, hx1⟩ := mem_Icc.mp hx
    obtain ⟨hy0, hy1⟩ := mem_Icc.mp hy
    exact abs_le.mpr (show -D ≤ x j - y j ∧ x j - y j ≤ D from
      ⟨by linarith [show 0 ≤ x j from hx0 j, show y j ≤ D from hy1 j],
       by linarith [show 0 ≤ y j from hy0 j, show x j ≤ D from hx1 j]⟩)
  · intro i
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun heq i)

theorem small_vector (A : I → J → ℤ) {H : ℝ}
    (hn : 0 < Fintype.card J) (hm : 2 * Fintype.card I ≤ Fintype.card J)
    (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H) :
    ∃ p : J → ℤ, p ≠ 0 ∧ (∀ j, |p j| ≤ ⌈3 * Fintype.card J * H⌉) ∧
      ∀ i, ∑ j, A i j * p j = 0 :=
  collision A hn hm hH (Int.le_ceil _) hA

end MixedPowers.Box
