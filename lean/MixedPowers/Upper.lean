module

public import MixedPowers.Circle

public section

/-!
# Closing the upper bound

The analytic estimate holds for the Wronskian of an adapted basis.
The second step is just the dimension count and cancellation of the
positive rank of the original row space.
-/

namespace MixedPowers.Upper
open Cusp Enlargement Rows Fit Det Module ShortArc Real
noncomputable section
variable {d k L Y G N : ℕ} {r : ℚ}

theorem analytic_bound {p : Var d k L → ℤ}
    (h : ∀ j < Y*L, ∀ i < N, gcoeff r p j i = 0) :
    2 * π * (N * finrank ℂ (Space r p Y) : ℕ) ≤ (Chain.wt (12*k) (finrank ℂ (V r p Y)) : ℝ) := by
  let := Enlargement.finite r p Y
  obtain ⟨B,hB⟩ := adapted (original_le r p Y) (fun _ hf => originals h hf)
    (fun _ hf => of_mem hf)
  rw [original_rank] at hB
  have hne := nonzero B (fun _ hf => of_mem hf)
  obtain ⟨_,ht⟩ := Action.translate B
  obtain ⟨A,ha,he⟩ := descend hB hne ht
  apply Circle.order ha
  · obtain ⟨z,hz⟩ := hne
    refine ⟨Q z,disk z.im_pos,fun h0 => hz ?_⟩
    rw [← up_coe (wr B) z, he _ z.im_pos, h0, mul_zero]
  · intro z hz
    rw [← he _ (Chain.pos hz), ← he _ hz]
    exact Action.modulus B z hz

theorem numeric {m ν : ℕ} (hn : N * ν ≤ Chain.wt (12*k) m) (hν : 0 < ν)
    (hr : ν ≤ Y*L) (hm : m ≤ 8*(G*Y)*(G*ν)) (hk : 8*(G*Y)^2*L ≤ k) :
    N ≤ 104*G^2*Y*k := by
  have hmk : m ≤ k := calc
    m ≤ 8*(G*Y)*(G*ν) := hm
    _ ≤ 8*(G*Y)*(G*(Y*L)) := by gcongr
    _ = 8*(G*Y)^2*L := by ring
    _ ≤ k := hk
  apply Nat.le_of_mul_le_mul_right _ hν
  calc
    N*ν ≤ m*(12*k+(m-1)) := hn
    _ ≤ m*(13*k) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 8*(G*Y)*(G*ν)*(13*k) := Nat.mul_le_mul_right _ hm
    _ = 104*G^2*Y*k*ν := by ring

theorem order_bound {p : Var (G*Y) k L → ℤ} (hp : p ≠ 0) (hJ : 0 < Y*L)
    (hk : 8*(G*Y)^2*L ≤ k) (h : ∀ j < Y*L, ∀ i < N, gcoeff r p j i = 0) :
    N ≤ 104*G^2*Y*k := by
  apply numeric _ (positive r hp hJ) (rank_le r p Y) (Enlargement.size r p hJ) hk
  have hb := analytic_bound h
  have h' : ((N * finrank ℂ (Space r p Y) : ℕ) : ℝ) ≤
      (Chain.wt (12*k) (finrank ℂ (V r p Y)) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])) hb
  exact_mod_cast h'

end
end MixedPowers.Upper
