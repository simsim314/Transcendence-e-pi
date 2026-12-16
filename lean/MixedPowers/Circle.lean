module

public import MixedPowers.Action

public section

/-!
# Section 10. A single circle bounds the order

Write F = q^n A(q). Maximize |A| on the circle of radius exp(-π).
Choose the corresponding point of height 1/2 in the centered strip.
Its inverse has height at least 1, so its q-value lies inside that circle.
The maximum principle and the inversion formula force 2πn ≤ w.
-/

namespace MixedPowers.Circle
open Cusp ShortArc Real Metric Function
open scoped Topology
noncomputable section
variable {A : ℂ → ℂ} {n w : ℕ}

theorem maximum (ha : Disk A) (hne : ∃ q, ‖q‖ < 1 ∧ A q ≠ 0)
    {R : ℝ} (hr : 0 < R) (hr' : R < 1) :
    ∃ q, ‖q‖ = R ∧ 0 < ‖A q‖ ∧ ∀ t, ‖t‖ ≤ R → ‖A t‖ ≤ ‖A q‖ := by
  have hs : (sphere (0 : ℂ) R).Nonempty := ⟨(R:ℂ),by simp [abs_of_pos hr]⟩
  have hc : ContinuousOn (fun z => ‖A z‖) (sphere 0 R) := by
    intro q hq
    exact (ha _ ((show ‖q‖ = R by simpa using hq).trans_lt hr')).continuousAt.norm.continuousWithinAt
  obtain ⟨q,hq,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn hs hc
  have hd : DifferentiableOn ℂ A (closedBall 0 R) := by
    intro t ht
    exact (ha _ ((show ‖t‖ ≤ R by simpa using ht).trans_lt hr')).differentiableAt.differentiableWithinAt
  have hb (t) (ht : ‖t‖ ≤ R) : ‖A t‖ ≤ ‖A q‖ :=
    disk_bound hr hd (fun u hu => hm (by simpa using hu)) ht
  refine ⟨q,by simpa using hq,?_,hb⟩
  by_contra! h
  have he : A =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [closedBall_mem_nhds (0:ℂ) hr] with x hx
    exact norm_le_zero_iff.mp ((hb _ (by simpa using hx)).trans h)
  have han : AnalyticOnNhd ℂ A (ball 0 1) := fun _ hu => ha _ (by simpa using hu)
  have hall := han.eqOn_of_preconnected_of_eventuallyEq
    (g := fun _ => 0) (fun _ _ => analyticAt_const)
    (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self one_pos) he
  obtain ⟨a,ha',hne⟩ := hne
  exact hne (hall (by simpa using ha' : a ∈ ball (0:ℂ) 1))

theorem lift {q : ℂ} (hq : ‖q‖ = exp (-π)) :
    ∃ z : ℂ, Q z = q ∧ z.im = 1/2 ∧ ‖z‖^2 ≤ 1/2 := by
  have hne : q ≠ 0 := norm_pos_iff.mp (hq.symm ▸ exp_pos _)
  let z := Periodic.invQParam 1 q
  have hy : z.im = 1/2 := by
    rw [show z = Periodic.invQParam 1 q from rfl, Periodic.im_invQParam, hq, log_exp]
    field_simp
  have hx : z.re = q.arg / (2*π) := by
    rw [show z = Periodic.invQParam 1 q from rfl, Periodic.invQParam, Complex.mul_re, Complex.div_re, Complex.div_im]
    simp [Complex.normSq_apply]
    field_simp
    exact Complex.log_im q
  have h : |z.re| ≤ 1/2 := by
    rw [hx, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2*π),
      div_le_iff₀ (by positivity)]
    linarith [Complex.abs_arg_le_pi q]
  refine ⟨z, by rw [Eis.Q_eq]; exact Periodic.qParam_right_inv one_ne_zero hne,hy,?_⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hy]
  nlinarith [sq_le_sq.mpr (show |z.re| ≤ |(1:ℝ)/2| by rwa [abs_of_pos (by norm_num : (0:ℝ)<1/2)])]

theorem inverse_cost {z : ℂ} (hy : z.im = 1/2) (hs : ‖z‖^2 ≤ 1/2) :
    1/2 < (-1/z).im ∧ ‖z‖⁻¹ ≤ exp ((-1/z).im-1/2) := by
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (Chain.ne (by rw [hy]; norm_num))
  rw [Chain.inv_im,hy]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · apply le_trans _ (add_one_le_exp _)
    rw [show (1:ℝ)/2 / ‖z‖^2 = ‖z‖⁻¹^2 / 2 by field_simp]
    nlinarith [sq_nonneg (‖z‖⁻¹-1)]

theorem smaller {z : ℂ} (hy : z.im = 1/2) (hs : ‖z‖^2 ≤ 1/2)
    (hw : (w : ℝ) < 2*π*n) :
    ‖z‖⁻¹^w * ‖Q (-1/z)‖^n < ‖Q z‖^n := by
  obtain ⟨ht,hc⟩ := inverse_cost hy hs
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc w)
    (by positivity))
  rw [norm_Q, norm_Q, hy, ← exp_nat_mul, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_lt_exp]
  linarith [mul_lt_mul_of_pos_right hw (sub_pos.mpr ht)]

theorem order (ha : Disk A) (hne : ∃ q, ‖q‖ < 1 ∧ A q ≠ 0)
    (hinv : ∀ z : ℂ, 0 < z.im →
      ‖Q (-1/z)^n * A (Q (-1/z))‖ = ‖z‖^w * ‖Q z^n * A (Q z)‖) :
    2*π*n ≤ (w:ℝ) := by
  by_contra! hw
  obtain ⟨q,hq,hpos,hmax⟩ := maximum ha hne (exp_pos (-π))
    (exp_lt_one_iff.mpr (neg_neg_of_pos pi_pos))
  obtain ⟨z,rfl,hy,hs⟩ := lift hq
  have hz : 0 < z.im := by rw [hy]; norm_num
  have ht := (inverse_cost hy hs).1
  have hb := hmax (Q (-1/z)) (by
    rw [norm_Q,exp_le_exp]
    linarith [mul_lt_mul_of_pos_left ht pi_pos])
  have he := hinv z hz
  simp only [norm_mul,norm_pow] at he
  have he' : ‖z‖⁻¹^w * ‖Q (-1/z)‖^n * ‖A (Q (-1/z))‖ = ‖Q z‖^n * ‖A (Q z)‖ := by
    rw [mul_assoc, he, inv_pow, inv_mul_cancel_left₀
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (Chain.ne hz)))]
  exact (ne_of_lt (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hb (by positivity)) (mul_lt_mul_of_pos_right (smaller hy hs hw) hpos))) he'

end
end MixedPowers.Circle
