module

public import MixedPowers.FirstBounds
public import MixedPowers.Zeros

public section

/-!
# Section 1. The shifted model for e

At the point 1 only one derivative of each shifted monomial survives.
At the origin we return to ordinary powers to use interpolation. The
same shift and integer-box lemmas are used again in the mixed case.
-/

namespace MixedPowers.FirstCase
open Real Derivatives FirstBounds Finset Shift
noncomputable section
variable {d L h : ℕ}

@[expose] def unshift (p : Fin d × Fin L → ℤ) (c : Fin d × Fin L) :=
  ∑ l : Fin L, p (c.1,l) * coeff 1 1 l c.2

theorem unshifted {p : Fin d × Fin L → ℤ} (hp : p ≠ 0) : unshift p ≠ 0 := by
  obtain ⟨c,j,hj⟩ := unshift_ne 1 hp
  intro he
  apply hj
  simpa [unshift] using congrFun he (c,j)

theorem rewrite_model (n : Fin d → ℕ) (p : Fin d × Fin L → ℤ) :
    model n p = aux n (unshift p) := by
  funext t
  have he (i : Fin d) (l : Fin L) :
      ordinary 1 1 (n i) l t = ∑ j : Fin L, (coeff 1 1 l j : ℂ) * term (n i) j t := by
    rw [expansion, Fin.sum_univ_eq_sum_range (fun j => (coeff 1 1 l j : ℂ) * term (n i) j t)]
    apply sum_subset (range_mono l.isLt)
    intro j _ hj
    have hlt : l.val < j := by simp at hj; omega
    simp [coeff, Nat.choose_eq_zero_of_lt hlt]
  rw [model, aux, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [he, unshift, Int.cast_sum, Int.cast_mul, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem at_one (n l j : ℕ) :
    iteratedDeriv j (ordinary 1 1 n l) 1 = (atZero n l j : ℂ) * (exp 1 : ℂ)^n := by
  rw [show ordinary 1 1 n l = (fun t => Complex.exp (n*1) * fitted 1 1 n l 1 t)
    from funext (ordinary_eq 1 1 n l 1), iteratedDeriv_const_mul_field,
    derivative_at_shift (by simp : ((1:ℕ):ℂ) * 1 = ((1:ℤ):ℂ))]
  rw [Complex.exp_nat_mul]
  simp [entry, mul_comm]

theorem impose_one (n : Fin d → ℕ) (a : Fin d → Fin h → ℤ) (b : Fin h → ℝ)
    (hrepr : ∀ i, (exp 1)^(n i) = ∑ s, (a i s : ℝ) * b s)
    (p : Fin d × Fin L → ℤ)
    (heq : ∀ r : Fin (4*L) × Fin h, ∑ c : Fin d × Fin L,
      (a c.1 r.2 * (atZero (n c.1) c.2 r.1 : ℤ)) * p c = 0) :
    ∀ j < 4*L, iteratedDeriv j (model n p) 1 = 0 := by
  have hc (i : Fin d) : (exp 1 : ℂ)^(n i) = ∑ s, (a i s : ℂ) * (b s : ℂ) := by
    exact_mod_cast hrepr i
  intro j hj
  have ht (n l : ℕ) : AnalyticAt ℂ (ordinary 1 1 n l) 1 := by unfold ordinary; fun_prop
  unfold model
  rw [iteratedDeriv_fun_sum
    (f := fun c t => (p c : ℂ) * ordinary 1 1 (n c.1) c.2 t)
    (fun c _ => ((analyticAt_const (v := (p c : ℂ))).mul (ht _ _)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field, at_one, hc, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  have hh := congrArg (fun m : ℤ => (m : ℂ)) (heq (⟨j,hj⟩,s))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at hh
  calc
    _ = (∑ c : Fin d × Fin L, ((a c.1 s : ℂ) * atZero (n c.1) c.2 j) * p c) * (b s : ℂ) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro c _
      ring
    _ = 0 := by rw [hh, zero_mul]

theorem choose_aux (n : Fin d → ℕ) (a : Fin d → Fin h → ℤ) (b : Fin h → ℝ)
    (hrepr : ∀ i, (exp 1)^(n i) = ∑ s, (a i s : ℝ) * b s)
    (hn : ∀ i, n i ≤ d) (hd : d = 8*h) (hdp : 1 ≤ d)
    (hL : 2 ≤ L) {C : ℝ} (hC : 1 ≤ C) (ha : ∀ i s, |(a i s : ℝ)| ≤ C)
    (hlarge : 6 * d * (C * 4 * (d : ℝ)^4) ≤ L) :
    ∃ p : Fin d × Fin L → ℤ, p ≠ 0 ∧ (∀ c, |(p c : ℝ)| ≤ ((L : ℝ)^L)^2) ∧
      ∀ j < 4*L, iteratedDeriv j (model n p) 1 = 0 := by
  let A (r : Fin (4*L) × Fin h) (c : Fin d × Fin L) :=
    a c.1 r.2 * (atZero (n c.1) c.2 r.1 : ℤ)
  let H := (C * (4*L) * (d : ℝ)^4)^L
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdp
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hH : 1 ≤ H := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by linarith)) (one_le_pow₀ hd1))
  have hA (r : Fin (4*L) × Fin h) (c : Fin d × Fin L) : |(A r c : ℝ)| ≤ H :=
    entry_bound (by omega) hdp (hn c.1) c.2.isLt r.1.isLt hC (ha _ _)
  have hs : 3 * (Fintype.card (Fin d × Fin L) : ℝ) * H ≤ ((((L:ℤ)^L)^2:ℤ) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simp only [Int.cast_pow, Int.cast_natCast]
    exact box_bound (by omega : 1 ≤ L) hdp hC hlarge
  obtain ⟨p,hp,hb,he⟩ := Box.collision A
    (by simp only [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_pos hdp (by omega))
    (by simp only [Fintype.card_prod,Fintype.card_fin,hd]; apply le_of_eq; ring) hH hs hA
  exact ⟨p,hp,fun c => by exact_mod_cast hb c,impose_one n a b hrepr p he⟩

theorem impossible (n : Fin d → ℕ) (hn : ∀ i, n i ≤ d) (hi : Function.Injective n)
    (hd : 2 ≤ d) (hL : 2 ≤ L) (hlarge : 2 * d * (d+1) * exp ((d : ℝ)*d) < L)
    (p : Fin d × Fin L → ℤ) (hp : p ≠ 0)
    (hb : ∀ c, |(p c : ℝ)| ≤ ((L : ℝ)^L)^2)
    (hz : ∀ j < 4*L, iteratedDeriv j (model n p) 1 = 0) : False := by
  classical
  rw [rewrite_model] at hz
  have hex := detects n hi _ (unshifted hp)
  let j := Nat.find hex
  have hj : j < d * L ∧ iteratedDeriv j (aux n (unshift p)) 0 ≠ 0 := Nat.find_spec hex
  have h0 (i : ℕ) (hi' : i < j) : iteratedDeriv i (aux n (unshift p)) 0 = 0 := by
    by_contra hnz
    exact Nat.find_min hex hi' ⟨hi'.trans hj.1, hnz⟩
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hpos : (0 : ℝ) < L := by linarith
  have hr : (L : ℝ)+1 ≤ (d : ℝ)*L := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hJ : (j : ℝ) ≤ (d : ℝ)*L := by exact_mod_cast hj.1.le
  let t := 2 * d * (d+1) * exp ((d : ℝ)*d)
  have hest := Zeros.two_centers (analytic_aux n (unshift p)) h0 hz hpos hr hJ
    (show (0 : ℝ) ≤ ((L : ℝ)^L)^3 * t^L by unfold t; positivity)
    (fun z h => by rw [← rewrite_model]; exact sum_bound hL (by omega) hn hb h)
  have hlt : ((L : ℝ)^L)^3 * t^L / (L : ℝ)^(4*L) < 1 := by
    rw [div_lt_one (by positivity), Nat.mul_comm 4 L, pow_mul]
    have hs : t^L < (L:ℝ)^L := pow_lt_pow_left₀ hlarge (by positivity) (by omega)
    exact (mul_lt_mul_of_pos_left hs (by positivity : (0:ℝ) < ((L:ℝ)^L)^3)).trans_eq (by ring)
  obtain ⟨a, ha⟩ := integral_deriv n (unshift p) j
  have hne : a ≠ 0 := by
    intro he
    exact hj.2 (by rw [ha, he, Int.cast_zero])
  rw [ha, Complex.norm_intCast] at hest
  have hlow : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  exact (not_lt_of_ge hlow) (hest.trans_lt hlt)

/-- The exponential case of the article, including its choice d = 8h. -/
theorem transcendental_e : Transcendental ℚ (exp 1) := by
  intro hx
  obtain ⟨h, rep⟩ := Arithmetic.integral_coordinates hx
  have hh : 0 < h := by
    by_contra! hz
    obtain ⟨b,a,he⟩ := rep 1 (fun _ => 0)
    have he' := he 0
    obtain rfl : h = 0 := by omega
    simp at he'
  let d := 8*h
  let n (i : Fin d) := i.val+1
  have hn : ∀ i, n i ≤ d := fun i => i.isLt
  have hi : Function.Injective n := by
    intro i j hij
    exact Fin.ext (Nat.add_right_cancel hij)
  obtain ⟨b, a, hrepr⟩ := rep d n
  let C := 1 + ∑ w : Fin d × Fin h, |(a w.1 w.2 : ℝ)|
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))
  have ha (i : Fin d) (s : Fin h) : |(a i s : ℝ)| ≤ C := by
    exact le_trans (single_le_sum (f := fun w : Fin d × Fin h => |(a w.1 w.2 : ℝ)|)
      (fun _ _ => abs_nonneg _) (mem_univ (i,s))) (le_add_of_nonneg_left zero_le_one)
  obtain ⟨L,hchoice⟩ := exists_nat_gt (max (2 : ℝ)
    (max (6 * d * (C * 4 * (d : ℝ)^4)) (2 * d * (d+1) * exp ((d : ℝ)*d))))
  simp only [max_lt_iff] at hchoice
  have hL : 2 ≤ L := by exact_mod_cast hchoice.1.le
  have hd : 2 ≤ d := by unfold d; omega
  obtain ⟨p,hp,hb,hz⟩ := choose_aux n a b hrepr hn rfl (by omega) hL hC ha hchoice.2.1.le
  exact impossible n hn hi hd hL hchoice.2.2 p hp hb hz

theorem transcendental_e_pow {a : ℚ} (ha : a ≠ 0) :
    Transcendental ℚ (exp 1 ^ (a : ℝ)) :=
  transcendental_rpow (exp_pos 1) transcendental_e ha

end
end MixedPowers.FirstCase
