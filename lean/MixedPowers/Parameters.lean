module

public import MixedPowers.Lower

public section

/-!
# Choosing the sizes in the right order

First fix the algebraic degree h. Choose Y, and only then the rational
coordinate table, which determines another lower bound on L. This order
ensures that no assertion of uniformity in the table is needed.
-/

namespace MixedPowers.Growth
open Fit Real Finset Filter
noncomputable section

@[expose] def scale (L : ℕ) := ⌈(L : ℝ) * log L⌉₊
@[expose] def target (Y : ℕ) := ⌈(log Y)^2⌉₊
@[expose] def groups (h Y : ℕ) := 18*h*(target Y)^2

variable {d Y T h : ℕ}

theorem log_eventually (a : ℝ) : ∀ᶠ n : ℕ in atTop, a < log n :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_gt_atTop a)

theorem eventually_real (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ (n : ℝ) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop a)

/-- A single ninth-degree term of the exponential series beats the
eighth power of the logarithm in the determinant cost. -/
theorem choose_groups (h : ℕ) :
    ∃ Y : ℕ, 362880 ≤ Y ∧ 1 ≤ log Y ∧ target Y ≤ Y^2 ∧ 2500 ≤ target Y ∧
      3 * (614 * log Y + 4) < target Y ∧ 104 * (groups h Y)^2 < Y := by
  obtain ⟨Y, hy, ht, h9⟩ := ((eventually_ge_atTop (362880 : ℕ)).and
    ((log_eventually 2500).and (log_eventually (104 * (72 * (h : ℝ))^2 * (Nat.factorial 9 : ℝ))))).exists
  have hy' : (362880 : ℝ) ≤ Y := by exact_mod_cast hy
  have hp : (0 : ℝ) < Y := by linarith
  have hl : 1 ≤ log Y := by linarith
  have hl' : 0 < log Y := by linarith
  have ht0 : (log Y)^2 ≤ (target Y : ℝ) := Nat.le_ceil _
  have ht1 : (target Y : ℝ) < (log Y)^2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  have ht2 : (target Y : ℝ) ≤ 2*(log Y)^2 := by nlinarith
  refine ⟨Y,hy,hl,?_,?_,?_,?_⟩
  · apply Nat.ceil_le.mpr
    push_cast
    exact pow_le_pow_left₀ hl'.le (log_le_self hp.le) _
  · have : (2500 : ℝ) ≤ target Y := by nlinarith
    exact_mod_cast this
  · nlinarith
  · have hg : (groups h Y : ℝ) ≤ 72*h*(log Y)^4 := by
      unfold groups
      push_cast
      calc
        _ ≤ 18 * (h : ℝ) * (2*(log Y)^2)^2 := by gcongr
        _ = _ := by ring
    have hpos : (0 : ℝ) < Nat.factorial 9 := by exact_mod_cast Nat.factorial_pos 9
    have hfin : 104 * (groups h Y : ℝ)^2 < Y := by
      calc
        _ ≤ 104 * (72*h*(log Y)^4)^2 := by gcongr
        _ < (log Y)^9 / (Nat.factorial 9 : ℝ) := by
          rw [lt_div_iff₀ hpos]
          convert mul_lt_mul_of_pos_right h9 (pow_pos hl' 8) using 1 <;> ring
        _ ≤ exp (log Y) := pow_div_factorial_le_exp _ hl'.le _
        _ = _ := exp_log hp
    exact_mod_cast hfin

theorem scale_low (L : ℕ) : (L : ℝ) * log L ≤ scale L := Nat.le_ceil _

theorem scale_high {L : ℕ} (hL : 4 ≤ L) (hl : 2 ≤ log L) :
    (7 : ℝ)*scale L ≤ 8 * (L * log L) := by
  have h : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hu : (scale L : ℝ) < L * log L + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by positivity) (by linarith))
  nlinarith

theorem scale_power {L : ℕ} (hL : 4 ≤ L) : (L : ℝ)^L ≤ exp (scale L) := by
  have hp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h := exp_le_exp.mpr (scale_low L)
  rwa [exp_nat_mul, exp_log hp] at h

theorem count_ok {L : ℕ} (hL : 4 ≤ L) (hd : 6*d^2+1 ≤ L) :
    3 * ((d^2*scale L*L : ℕ) : ℝ) + 1 ≤ exp (scale L) := by
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hu : scale L ≤ L^2 := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [sq]
    exact mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
  apply le_trans _ (scale_power hL)
  apply le_trans _ (pow_le_pow_right₀ hl hL)
  have h : 3 * (d^2 * scale L * L) + 1 ≤ L^4 := by
    calc
      _ ≤ 3 * (d^2 * L^2 * L) + L^3 := by
        gcongr
        exact Nat.one_le_pow _ _ (by omega)
      _ = (3*d^2+1)*L^3 := by ring
      _ ≤ L * L^3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact_mod_cast h

theorem choose_length (r : ℚ) (a : Fin d → Fin h → ℤ)
    (hy : 362880 ≤ Y) (hlog : 1 ≤ log Y) (ht : T ≤ Y^2) (hd : 0 < d) :
    ∃ L : ℕ, Sizes r d (scale L) L Y T ∧ 8*d^2*L ≤ scale L ∧
      ∀ u j, |(a u j : ℝ)| ≤ L := by
  let bound := ∑ w : Fin d × Fin h, |(a w.1 w.2 : ℝ)|
  have good : ∀ᶠ L : ℕ in atTop, Sizes r d (scale L) L Y T ∧ 8*d^2*L ≤ scale L ∧
      ∀ u j, |(a u j : ℝ)| ≤ L := by
    filter_upwards [eventually_ge_atTop (4 : ℕ), eventually_ge_atTop (6*d^2+1),
      eventually_ge_atTop (T*Y), eventually_ge_atTop ((4*d)^(T*Y)), eventually_ge_atTop (Y^Y),
      eventually_real (2 * (r.den : ℝ) + |(r.num : ℝ)|),
      eventually_real ((2 * ‖xval r‖ + 1)^(4*d)), eventually_real (2*(1+|(r : ℝ)|)),
      eventually_real bound, log_eventually 2, log_eventually (12*(d : ℝ)),
      log_eventually (8*log (1+|(r : ℝ)|)), log_eventually (8*(d : ℝ)^2)] with
        L hL hc hi hf hder hden hx hcenter hbound hl hrate hshift hlk
    have hk : 8*d^2*L ≤ scale L := by
      have hk' : 8*(d : ℝ)^2*L ≤ scale L :=
        (mul_le_mul_of_nonneg_right hlk.le (by positivity : (0 : ℝ) ≤ L)).trans
          (by rw [mul_comm]; exact scale_low L)
      exact_mod_cast hk'
    have hdk : d ≤ scale L := by
      apply le_trans _ hk
      have hp : d ≤ d^2 := by simpa using Nat.pow_le_pow_right hd (by decide : 1 ≤ 2)
      exact (show d ≤ 8*d^2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨⟨hy,hlog,ht,hd,hL,hdk,scale_low L,scale_high hL hl.le,count_ok hL hc,
      hden,hi,hf,hx,hrate.le,hder,hcenter,hshift.le⟩,hk,fun u j => ?_⟩
    exact le_trans (single_le_sum (f := fun w : Fin d × Fin h => |(a w.1 w.2 : ℝ)|)
      (fun _ _ => abs_nonneg _) (mem_univ (u,j))) hbound
  exact good.exists

/-- The full lower-bound construction under the algebraicity assumption.
The very same array and parameters are available to the upper-bound argument. -/
theorem from_algebraicity (r : ℚ) (hx : IsAlgebraic ℚ (π * exp (r : ℝ))) :
    ∃ (G Y k L : ℕ) (p : Var (G*Y) k L → ℤ),
      0 < G ∧ 0 < Y ∧ 0 < k ∧ 0 < L ∧ 104*G^2 < Y ∧ 8*(G*Y)^2*L ≤ k ∧
      p ≠ 0 ∧ ∀ j < Y*L, ∀ m ≤ Y^2*k, gcoeff r p j m = 0 := by
  obtain ⟨h,hh,coords⟩ := coordinates hx
  obtain ⟨Y,hy,hlog,ht,htp,hT,hgap⟩ := choose_groups h
  let G := groups h Y
  have hg : 0 < G := by
    have hpos : 0 < target Y := by omega
    unfold G groups
    positivity
  have hY : 0 < Y := by omega
  obtain ⟨a,b,he⟩ := coords (G*Y)
  obtain ⟨L,s,hk,ha⟩ := choose_length r a hy hlog ht (Nat.mul_pos hg hY)
  obtain ⟨p,hp,hz⟩ := s.construct htp hT rfl (le_refl G) a b ha he
  exact ⟨G,Y,scale L,L,p,hg,hY,s.kpos,s.lpos,hgap,hk,hp,hz⟩

end
end MixedPowers.Growth
