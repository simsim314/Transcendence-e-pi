module

public import MixedPowers.Shift
public import MixedPowers.Columns

public section

/-!
# Sections 3–4. The finite system

Rows record a power of q, a derivative number, a power of X, and a
coordinate in a fixed rational basis. Columns record a frequency, a
replacement count, an initial order, and a polynomial degree.
-/

namespace MixedPowers.Fit
open Finset Shift
noncomputable section

abbrev Col (d k : ℕ) := Fin d × Fin d × Fin k
abbrev Var (d k L : ℕ) := Col d k × Fin L
abbrev Row (d M S h : ℕ) := Fin M × Fin S × Fin (8*d+1) × Fin h

variable {d k L M S h G Y T : ℕ}

@[expose] def freq (u : Fin d) := 4 * (u.val + 1)
@[expose] def idx (u : Fin d) := d - (u.val + 1)

theorem idx_lt (u : Fin d) : idx u < d := by unfold idx; omega

theorem reindex (u : Fin d) : Columns.frequency d (idx u) = freq u := by
  unfold Columns.frequency idx freq
  omega

theorem freq_injective (d : ℕ) : Function.Injective (@freq d) := by
  intro u v h
  apply Fin.ext
  unfold freq at h
  omega

theorem num_cols (d k L : ℕ) : Fintype.card (Var d k L) = d^2 * k * L := by
  simp [Var, Col, sq, mul_assoc]

theorem num_rows (d M S h : ℕ) :
    Fintype.card (Row d M S h) = M*S*(8*d+1)*h := by simp [Row, mul_assoc]

/-- Specializing M and S, equation (7) puts at most half as many rows
as unknowns in the integer system, uniformly in L and k. -/
theorem half (hd : d = G*Y) (hg : 18*h*T^2 ≤ G) (hdp : 0 < d) :
    2 * Fintype.card (Row d (T*k) (T*Y*L) h) ≤ Fintype.card (Var d k L) := by
  rw [num_cols, num_rows]
  calc
    _ ≤ 2 * (T*k * (T*Y*L) * (9*d) * h) := by
      have : 8*d+1 ≤ 9*d := by omega
      gcongr
    _ = (18*h*T^2) * Y * d * k * L := by ring
    _ ≤ G * Y * d * k * L := by gcongr
    _ = _ := by rw [← hd]; ring

/-- Equation (6). C is the integer table of transformed coefficients. -/
@[expose] def matrix (B : ℕ) (C : Col d k → ℕ → ℕ → ℤ) (a : Fin d → Fin h → ℤ)
    (row : Row d M S h) (v : Var d k L) : ℤ :=
  C v.1 row.1 row.2.2.1 * (entry B (freq v.1.1) v.2 row.2.1 : ℤ) * a v.1.1 row.2.2.2

/-- The analytic coefficient of q^m X^w in the transformed function. -/
@[expose] def component (r : ℚ) (x : ℂ) (C : Col d k → ℕ → ℕ → ℤ)
    (p : Var d k L → ℤ) (m w : ℕ) (t : ℂ) :=
  ∑ v : Var d k L,
    ((C v.1 m w : ℂ) * (p v : ℂ) * (2*x)^freq v.1.1) *
      fitted r.num r.den (freq v.1.1) v.2 (r : ℝ) t

theorem component_analytic (r : ℚ) (x : ℂ) (C : Col d k → ℕ → ℕ → ℤ)
    (p : Var d k L → ℤ) (m w : ℕ) (t : ℂ) :
    AnalyticAt ℂ (component r x C p m w) t := by
  unfold component
  exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analytic_fitted ..)

theorem component_deriv (r : ℚ) (x : ℂ) (C : Col d k → ℕ → ℕ → ℤ)
    (p : Var d k L → ℤ) (m w i : ℕ) :
    iteratedDeriv i (component r x C p m w) (r : ℝ) =
      ∑ v : Var d k L, (C v.1 m w : ℂ) * p v * (2*x)^freq v.1.1 *
        (entry r.den (freq v.1.1) v.2 i : ℂ) := by
  unfold component
  rw [iteratedDeriv_fun_sum (f := fun (v : Var d k L) t =>
    ((C v.1 m w : ℂ) * (p v : ℂ) * (2*x)^freq v.1.1) *
      fitted r.num r.den (freq v.1.1) v.2 (r : ℝ) t)
    (fun v _ => (analyticAt_const.mul (analytic_fitted ..)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field, derivative_at_shift (rational_center r)]

/-- The rational coordinate equations imply the required complex zeros.
Only the displayed finite list of powers is needed. -/
theorem zeros (r : ℚ) (x : ℂ) (C : Col d k → ℕ → ℕ → ℤ)
    (p : Var d k L → ℤ) (a : Fin d → Fin h → ℤ) (b : Fin h → ℂ)
    (hx : ∀ u, (2*x)^freq u = ∑ s, (a u s : ℂ) * b s)
    (hp : ∀ row : Row d M S h, ∑ v, matrix r.den C a row v * p v = 0)
    (m : Fin M) (w : Fin (8*d+1)) (i : Fin S) :
    iteratedDeriv i (component r x C p m w) (r : ℝ) = 0 := by
  rw [component_deriv]
  simp only [hx, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  have he := congrArg (fun n : ℤ => (n : ℂ)) (hp (m,i,w,s))
  simp only [matrix, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at he
  calc
    _ = (∑ v : Var d k L, (C v.1 m w : ℂ) * (entry r.den (freq v.1.1) v.2 i : ℂ)
        * (a v.1.1 s : ℂ) * p v) * b s := by
      rw [sum_mul]
      apply sum_congr rfl
      intro v _
      ring
    _ = 0 := by rw [he, zero_mul]

theorem choose (r : ℚ) (x : ℂ) (C : Col d k → ℕ → ℕ → ℤ)
    (a : Fin d → Fin h → ℤ) (b : Fin h → ℂ)
    (hx : ∀ u, (2*x)^freq u = ∑ s, (a u s : ℂ) * b s)
    (hd : d = G*Y) (hg : 18*h*T^2 ≤ G) (hdp : 0 < d) (hk : 0 < k) (hL : 0 < L)
    {H : ℝ} (hH : 1 ≤ H)
    (hmat : ∀ (row : Row d (T*k) (T*Y*L) h) (v : Var d k L),
      |(matrix r.den C a row v : ℝ)| ≤ H) :
    ∃ p : Var d k L → ℤ, p ≠ 0 ∧
      (∀ v, |p v| ≤ ⌈3 * ((d^2*k*L : ℕ) : ℝ) * H⌉) ∧
      ∀ (m : Fin (T*k)) (w : Fin (8*d+1)) (i : Fin (T*Y*L)),
        iteratedDeriv i (component r x C p m w) (r : ℝ) = 0 := by
  have hn : 0 < Fintype.card (Var d k L) := by rw [num_cols]; positivity
  obtain ⟨p,hp,hb,he⟩ := Box.small_vector (matrix r.den C a) hn (half hd hg hdp) hH hmat
  rw [num_cols] at hb
  exact ⟨p,hp,hb,zeros r x C p a b hx he⟩

theorem coordinates {x : ℝ} (hx : IsAlgebraic ℚ x) :
    ∃ h : ℕ, 0 < h ∧ ∀ d : ℕ, ∃ (a : Fin d → Fin h → ℤ) (b : Fin h → ℂ),
      ∀ u, (2 * (x : ℂ))^freq u = ∑ s, (a u s : ℂ) * b s := by
  have ht : IsAlgebraic ℚ (2*x) := by
    simpa only [one_add_one_eq_two] using (isAlgebraic_one.add isAlgebraic_one).mul hx
  obtain ⟨h,hh⟩ := Arithmetic.integral_coordinates ht
  have hp : 0 < h := by
    by_contra! hn
    have hz : h = 0 := by omega
    subst h
    obtain ⟨b,a,hb⟩ := hh 1 (fun _ => 0)
    simpa using hb 0
  refine ⟨h,hp,fun d => ?_⟩
  obtain ⟨b,a,hb⟩ := hh d freq
  refine ⟨a,fun j => (b j : ℂ),fun u => ?_⟩
  have he := congrArg Complex.ofReal (hb u)
  push_cast at he
  exact he

end
end MixedPowers.Fit
