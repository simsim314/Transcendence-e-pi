module

public import MixedPowers.Growth

public section

/-!
# Section 5. How large is the integer solution?

The conditions on L are recorded explicitly. They are applied only after
the other parameters and all the rational coordinates have been fixed.
-/

namespace MixedPowers.Growth
open Fit Shift Real Finset ShortArc
noncomputable section

variable {d k L Y T h : ℕ} {r : ℚ}

structure Sizes (r : ℚ) (d k L Y T : ℕ) : Prop where
  y : 362880 ≤ Y
  logY : 1 ≤ log Y
  t : T ≤ Y^2
  dpos : 0 < d
  l : 4 ≤ L
  dk : d ≤ k
  low : (L : ℝ) * log L ≤ k
  high : (7 : ℝ)*k ≤ 8 * (L * log L)
  count : 3 * ((d^2*k*L : ℕ) : ℝ) + 1 ≤ exp k
  denom : 2 * (r.den : ℝ) + |(r.num : ℝ)| ≤ L
  index : T * Y ≤ L
  frequency : (4*d)^(T*Y) ≤ L
  factor : (2 * ‖xval r‖ + 1)^(4*d) ≤ (L : ℝ)
  rate : 12 * (d : ℝ) ≤ log L
  deriv : Y^Y ≤ L
  center : 2*(1 + |(r : ℝ)|) ≤ L
  shift : 8*log (1 + |(r : ℝ)|) ≤ log L

theorem Sizes.kpos (s : Sizes r d k L Y T) : 0 < k := s.dpos.trans_le s.dk

theorem Sizes.lpos (s : Sizes r d k L Y T) : 0 < L := lt_of_lt_of_le (by decide) s.l

theorem Sizes.power (s : Sizes r d k L Y T) : (L : ℝ)^L ≤ exp k := by
  rw [← exp_log (show (0 : ℝ) < L by exact_mod_cast s.lpos), ← exp_nat_mul, exp_le_exp]
  simpa only [exp_log (show (0 : ℝ) < L by exact_mod_cast s.lpos)] using s.low

theorem Sizes.line (s : Sizes r d k L Y T) : (L : ℝ) ≤ exp k := by
  refine le_trans ?_ s.power
  simpa only [pow_one] using pow_le_pow_right₀
    (show (1 : ℝ) ≤ L by exact_mod_cast s.lpos) (show 1 ≤ L from s.lpos)

theorem freq_le (u : Fin d) : freq u ≤ 4*d := by unfold freq; omega

theorem Sizes.entry_le (s : Sizes r d k L Y T) (u : Fin d) (l : Fin L) (i : Fin (T*Y*L)) :
    (entry r.den (freq u) l i : ℝ) ≤ exp (4 * k) := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast s.lpos
  have hb : (r.den : ℝ) ≤ L := by linarith [s.denom, abs_nonneg (r.num : ℝ), Nat.cast_nonneg (α := ℝ) r.den]
  have hd : (r.den : ℝ)^l.val ≤ exp k :=
    (pow_le_pow_left₀ (by positivity) hb _).trans ((pow_le_pow_right₀ h1 l.isLt.le).trans s.power)
  have hfac : (i.val.descFactorial l : ℝ) ≤ exp (k:ℝ) * exp k := by
    have hi : i.val ≤ L*L := i.isLt.le.trans (Nat.mul_le_mul_right L s.index)
    have hf : i.val.descFactorial l ≤ (L*L)^L :=
      (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left hi _).trans
        (Nat.pow_le_pow_right (Nat.mul_pos s.lpos s.lpos) l.isLt.le))
    rw [mul_pow] at hf
    apply le_trans _ (mul_le_mul s.power s.power (by positivity) (by positivity))
    exact_mod_cast hf
  have hn : (freq u : ℝ)^(i.val-l.val) ≤ exp k := by
    have hd4 : 0 < 4*d := Nat.mul_pos (by decide) s.dpos
    have hf : freq u^(i.val-l.val) ≤ (4*d)^(T*Y*L) :=
      (Nat.pow_le_pow_left (freq_le u) _).trans
        (Nat.pow_le_pow_right hd4 ((Nat.sub_le ..).trans i.isLt.le))
    rw [pow_mul] at hf
    apply le_trans _ s.power
    exact_mod_cast hf.trans (Nat.pow_le_pow_left s.frequency L)
  rw [entry, Derivatives.atZero]
  push_cast
  refine (mul_le_mul hd (mul_le_mul hfac hn (by positivity) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, ← exp_add]
  exact (exp_le_exp.mpr (by linarith))

theorem Sizes.shape1 (s : Sizes r d k L Y T) :
    ‖(1 : ℂ)‖ ≤ (Y : ℝ)^15 := by
  rw [norm_one]
  exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ Y from le_trans (by decide) s.y))

theorem Sizes.coeff_le (s : Sizes r d k L Y T) (c : Col d k)
    (m : Fin (T*k)) (w : Fin (8*d+1)) :
    |(table c m w : ℝ)| ≤ exp (300 * log Y * k + 2*k) := by
  have hy : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y from lt_of_lt_of_le (by decide) s.y)
  have hr : 1/2 ≤ radius Y := radius_half (le_trans (by decide) s.y)
  have hr0 : 0 < radius Y := by linarith
  have h := Extract.table_bound c hr0 (radius_lt (by exact_mod_cast hy))
    (fun q X hq hx => shape_bound c s.y s.dk hq.le
      (hx.le.trans (by simpa using s.shape1)) s.shape1) m w w.isLt
  have hu : (m.val : ℝ) * (1 / (Y : ℝ)^2) ≤ k := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), mul_comm (k : ℝ)]
    exact_mod_cast m.isLt.le.trans (Nat.mul_le_mul_right k s.t)
  rw [← Complex.norm_intCast]
  apply remove_power (z := (radius Y : ℂ)) (m := m.val) (by positivity : 0 ≤ 1/(Y : ℝ)^2)
    (by unfold radius at hr; linarith)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; rfl) hu
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, Complex.norm_intCast, mul_comm]
  exact (le_div_iff₀ (pow_pos hr0 _)).mp h

theorem Sizes.matrix_le (s : Sizes r d k L Y T) (a : Fin d → Fin h → ℤ)
    (ha : ∀ u j, |(a u j : ℝ)| ≤ L) (row : Row d (T*k) (T*Y*L) h) (v : Var d k L) :
    |(matrix r.den table a row v : ℝ)| ≤ exp ((300 * log Y + 7)*k) := by
  rw [matrix, Int.cast_mul, Int.cast_mul, Int.cast_natCast, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (entry _ _ _ _ : ℝ))]
  have he := s.entry_le v.1.1 v.2 row.2.1
  have hc := s.coeff_le v.1 row.1 row.2.2.1
  have hh := (ha v.1.1 row.2.2.2).trans s.line
  refine (mul_le_mul (mul_le_mul hc he (by positivity) (by positivity)) hh
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith

/-- A nonzero integer array of controlled height with all the required zeros. -/
theorem Sizes.solution (s : Sizes r d k L Y T) {G : ℕ} (hd : d = G*Y)
    (hg : 18*h*T^2 ≤ G) (a : Fin d → Fin h → ℤ) (b : Fin h → ℂ)
    (ha : ∀ u j, |(a u j : ℝ)| ≤ L)
    (hx : ∀ u, (2*xval r)^freq u = ∑ j, (a u j : ℂ) * b j) :
    ∃ p : Var d k L → ℤ, p ≠ 0 ∧
      (∀ v, |(p v : ℝ)| ≤ exp ((300 * log Y + 8) * k)) ∧
      ∀ m < T*k, ∀ X : ℂ, ∀ i < T*Y*L, iteratedDeriv i (part r p m X) (r : ℝ) = 0 := by
  have hB : 1 ≤ exp ((300 * log Y + 7)*k) := one_le_exp_iff.mpr
    (mul_nonneg (by linarith [s.logY]) (by positivity))
  obtain ⟨p,hp,hb,hz⟩ := fit_series r a b hx hd hg s.dpos s.kpos s.lpos hB (s.matrix_le a ha)
  refine ⟨p,hp,fun v => ?_,hz⟩
  have h := Int.ceil_lt_add_one (3 * ((d^2*k*L : ℕ) : ℝ) * exp ((300*log Y + 7)*k))
  rw [← Int.cast_abs]
  refine (Int.cast_le.mpr (hb v)).trans (h.le.trans ?_)
  calc
    _ ≤ (3 * ((d^2*k*L : ℕ) : ℝ) + 1) * exp ((300*log Y + 7)*k) := by linarith
    _ ≤ exp k * exp ((300*log Y + 7)*k) := mul_le_mul_of_nonneg_right s.count (by positivity)
    _ = _ := by rw [← exp_add]; congr 1; ring

end
end MixedPowers.Growth
