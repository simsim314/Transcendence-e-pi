module

public import MixedPowers.Periodic

public section

/-!
# Section 9. The chain rule in triangular form

In the i-th derivative of z^(-l) f(-1/z), only derivatives of f of order
at most i can occur. The coefficient on the diagonal comes from hitting
f at every step, so it is z^(-l-2i).
-/

namespace MixedPowers.Chain
open Cusp Wron Finset Filter
open scoped Topology
noncomputable section
variable {z : ℂ}

theorem ne (hz : 0 < z.im) : z ≠ 0 := by
  rintro rfl
  simp at hz

theorem inv_im (z : ℂ) : (-1/z).im = z.im / ‖z‖^2 := by
  rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]
  ring

theorem pos (hz : 0 < z.im) : 0 < (-1/z).im := by
  rw [inv_im]
  exact div_pos hz (pow_pos (norm_pos_iff.mpr (ne hz)) _)

theorem inv_der (hz : 0 < z.im) : HasDerivAt (fun z : ℂ => -1/z) ((z^2)⁻¹) z := by
  convert ((hasDerivAt_const z (-1:ℂ)).div (hasDerivAt_id' z) (ne hz)) using 1
  simp

theorem derivs {f : ℂ → ℂ} (h : AnalyticAt ℂ f z) (i : ℕ) :
    AnalyticAt ℂ (iteratedDeriv i f) z := by
  induction i with
  | zero => simpa
  | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv

@[expose] def pull (l : ℕ) (f : ℂ → ℂ) (z : ℂ) := (z^l)⁻¹ * f (-1/z)

@[expose] def prev (c : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | j+1 => fun z => c j z * (z^2)⁻¹

@[expose] def Hol (f : ℂ → ℂ) := ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z

theorem row (l i : ℕ) : ∃ c : ℕ → ℂ → ℂ,
    (∀ j, Hol (c j)) ∧ (∀ j, i < j → c j = 0) ∧
    (∀ z : ℂ, 0 < z.im → c i z = (z^(l+2*i))⁻¹) ∧
    ∀ (f : ℂ → ℂ), Hol f → ∀ z : ℂ, 0 < z.im →
    iteratedDeriv i (pull l f) z = ∑ j ∈ range (i+1), c j z * iteratedDeriv j f (-1/z) := by
  induction i with
  | zero =>
    refine ⟨fun j z => if j = 0 then (z^l)⁻¹ else 0, ?_, ?_, ?_, ?_⟩
    · intro j z hz
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        exact (analyticAt_id.pow _).fun_inv (pow_ne_zero _ (ne hz))
      · simp only [hj, ↓reduceIte]; exact analyticAt_const
    · intro j hj
      funext w
      simp [hj.ne']
    · intro z _
      simp
    · intro f hf z hz
      simp [pull]
  | succ i ih =>
    obtain ⟨c,ha,h0,hd,he⟩ := ih
    refine ⟨fun j z => deriv (c j) z + prev c j z, ?_, ?_, ?_, ?_⟩
    · intro j z hz
      apply (ha j z hz).deriv.add
      cases j with
      | zero => exact analyticAt_const
      | succ j =>
        exact (ha j _ hz).mul ((analyticAt_id.pow 2).fun_inv (pow_ne_zero 2 (ne hz)))
    · intro j hj
      cases j with
      | zero => omega
      | succ j => funext z; simp [prev, h0 j (by omega), h0 (j+1) (by omega)]
    · intro z hz
      simp only [h0 (i+1) (by omega), deriv_zero, Pi.zero_apply, zero_add, prev, hd _ hz]
      rw [show l+2*(i+1) = (l+2*i)+2 by omega, pow_add z (l+2*i) 2, mul_inv]
    · intro f hf z hz
      let v (j : ℕ) (w : ℂ) := iteratedDeriv j f (-1/w)
      have hv (j : ℕ) : HasDerivAt (v j) (v (j+1) z * (z^2)⁻¹) z := by
        unfold v
        rw [iteratedDeriv_succ]
        exact (derivs (hf _ (pos hz)) j).differentiableAt.hasDerivAt.comp z (inv_der hz)
      have hloc : iteratedDeriv i (pull l f) =ᶠ[𝓝 z]
          (fun w => ∑ j ∈ range (i+1), c j w * v j w) := by
        filter_upwards [near hz] with w hw using he f hf w hw
      have hsum := HasDerivAt.fun_sum (u := range (i+1))
        (A := fun j w => c j w * v j w)
        (A' := fun j => deriv (c j) z * v j z + c j z * (v (j+1) z * (z^2)⁻¹))
        (fun j _ => (ha j z hz).differentiableAt.hasDerivAt.fun_mul (hv j))
      rw [iteratedDeriv_succ, hloc.deriv_eq, hsum.deriv]
      change _ = ∑ j ∈ range (i+1+1), (deriv (c j) z + prev c j z) * v j z
      simp only [add_mul, sum_add_distrib]
      congr 1
      · rw [sum_range_succ (n := i+1), h0 (i+1) (by omega)]
        simp
      · rw [sum_range_succ' (n := i+1)]
        simp only [prev, zero_mul, add_zero]
        apply sum_congr rfl
        intro j _
        ring


@[expose] def wt (l m : ℕ) := m * (l + (m-1))

theorem degrees (l m : ℕ) : ∑ i : Fin m, (l + 2*i.val) = wt l m := by
  rw [Fin.sum_univ_eq_sum_range (fun i => l+2*i), sum_add_distrib, sum_const,
    card_range, smul_eq_mul, ← mul_sum, Nat.mul_comm 2, sum_range_id_mul_two, wt, Nat.mul_add]

theorem determinant {m : ℕ} (l : ℕ) (f : Fin m → ℂ → ℂ) (hf : ∀ i, Hol (f i))
    (hz : 0 < z.im) :
    (jets (fun j => pull l (f j)) z).det = (z^(wt l m))⁻¹ * (jets f (-1/z)).det := by
  choose c hc using row l
  let C : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => c i.val j.val z
  have htr : C.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    change c i.val j.val z = 0
    rw [(hc i.val).2.1 j.val hij]
    rfl
  have hd : C.det = (z^(wt l m))⁻¹ := by
    rw [Matrix.det_of_isLowerTriangular C htr]
    have hd' (i : Fin m) : C i i = (z^(l+2*i.val))⁻¹ := (hc i.val).2.2.1 _ hz
    simp_rw [hd', prod_inv_distrib, prod_pow_eq_pow_sum, degrees]
  have he : jets (fun j => pull l (f j)) z = C * jets f (-1/z) := by
    ext i j
    rw [Matrix.mul_apply]
    change iteratedDeriv i.val (pull l (f j)) z = ∑ a : Fin m,
      c i.val a.val z * iteratedDeriv a.val (f j) (-1/z)
    rw [(hc i.val).2.2.2 _ (hf j) _ hz, Fin.sum_univ_eq_sum_range
      (fun a => c i.val a z * iteratedDeriv a (f j) (-1/z))]
    apply sum_subset (range_mono i.isLt)
    intro a _ ha
    rw [(hc i.val).2.1 a (by simp at ha; omega), Pi.zero_apply, zero_mul]
  rw [he, Matrix.det_mul, hd]

end
end MixedPowers.Chain
