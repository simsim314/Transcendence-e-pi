module

public import MixedPowers.ChainRule

public section

/-!
# Two changes of variable on the same space

Each transformed basis column is a constant linear combination of the
basis. Computing its Wronskian in two ways gives a scalar transformation
law. Inverting twice determines the absolute value of its scalar.
-/

namespace MixedPowers.Action
open Cusp Enlargement Wron Det Finset UpperHalfPlane Module Fit
open scoped Topology
noncomputable section
variable {d k L Y m : ℕ} {r : ℚ} {p : Var d k L → ℤ}

@[expose] def trans (f : Functions) : Functions := fun z => up f (z+1)
@[expose] def inv (l : ℕ) (f : Functions) : Functions := fun z => Chain.pull l (up f) z

theorem trans_mem {f : Functions} (hf : f ∈ V r p Y) : trans f ∈ V r p Y := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨w,a,b,rfl⟩ := h
    apply Submodule.subset_span
    refine ⟨w,a,b+a,?_⟩
    funext z
    have hz : 0 < ((z:ℂ)+1).im := by simpa using z.im_pos
    simp only [trans, gen, up, ofComplex_apply_of_im_pos hz, Specialization.translate]
  | zero => exact (V r p Y).zero_mem
  | add _ _ _ _ hx hy => exact (V r p Y).add_mem hx hy
  | smul a _ _ hx => exact (V r p Y).smul_mem a hx

theorem inv_mem {f : Functions} (hf : f ∈ V r p Y) : inv (12*k) f ∈ V r p Y := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨w,a,b,rfl⟩ := h
    apply Submodule.subset_span
    refine ⟨w,b,-a,?_⟩
    funext z
    simp only [inv, Chain.pull, gen, up, ofComplex_apply_of_im_pos (Chain.pos z.im_pos),
      Specialization.invert _ _ _ z.im_pos, inv_mul_cancel_left₀ (pow_ne_zero _ (Chain.ne z.im_pos))]
  | zero =>
    rw [show inv (12*k) 0 = 0 by funext z; simp [inv,Chain.pull,up]]
    exact (V r p Y).zero_mem
  | add x y _ _ hx hy =>
    rw [show inv (12*k) (x+y) = inv (12*k) x + inv (12*k) y by
      funext z; simp [inv, Chain.pull, up, mul_add]]
    exact (V r p Y).add_mem hx hy
  | smul a x _ hx =>
    rw [show inv (12*k) (a • x) = a • inv (12*k) x by
      funext z; simp [inv, Chain.pull, up, mul_left_comm]]
    exact (V r p Y).smul_mem _ hx

variable (B : Basis (Fin m) ℂ (V r p Y))

theorem analytic (i : Fin m) : Chain.Hol (family B i) :=
  fun _ hz => (of_mem (B i).property).analytic hz

theorem change (g : Fin m → Functions) (hg : ∀ j, g j ∈ V r p Y) :
    ∃ c : ℂ, ∀ z : ℂ, 0 < z.im →
    (jets (fun j => up (g j)) z).det = c * (jets (family B) z).det := by
  let a (j : Fin m) := B.repr ⟨g j,hg j⟩
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => a j i
  have he (j) : up (g j) = combo (family B) (a j) := by
    have hv := congrArg (V r p Y).subtype (B.sum_repr ⟨g j,hg j⟩)
    rw [map_sum] at hv
    funext z
    have h := congrFun hv (ofComplex z)
    rw [Finset.sum_apply _ _ (fun i => (V r p Y).subtype (a j i • B i))] at h
    exact h.symm
  refine ⟨M.det,fun z hz => ?_⟩
  have hm : jets (fun j => up (g j)) z = jets (family B) z * M := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [jets, Matrix.of_apply, M, he, combo_der _ _ (fun i => analytic B i z hz)]
    apply sum_congr rfl
    intro t _
    exact mul_comm _ _
  rw [hm, Matrix.det_mul, mul_comm]

theorem wr_eq {z : ℂ} (hz : 0 < z.im) : up (wr B) z = (jets (family B) z).det := by
  simp only [up,wr,ofComplex_apply_of_im_pos hz]

theorem translate : ∃ c : ℂ, ∀ z : ℂ, 0 < z.im → up (wr B) (z+1) = c * up (wr B) z := by
  obtain ⟨c,hc⟩ := change B _ (fun j => trans_mem (B j).property)
  refine ⟨c,fun z hz => ?_⟩
  rw [wr_eq B (by simpa using hz : 0 < (z+1).im), wr_eq B hz, ← hc _ hz]
  congr 1
  ext i j
  have he : up (trans (B j).val) =ᶠ[𝓝 z] (fun w => family B j (w+1)) := by
    filter_upwards [near hz] with w hw
    simp only [up, trans, family, ofComplex_apply_of_im_pos hw]
  simp only [jets, Matrix.of_apply, he.iteratedDeriv_eq, iteratedDeriv_comp_add_const]

theorem inversion : ∃ c : ℂ, ∀ z : ℂ, 0 < z.im →
    up (wr B) (-1/z) = z^Chain.wt (12*k) m * (c * up (wr B) z) := by
  obtain ⟨c,hc⟩ := change B _ (fun j => inv_mem (B j).property)
  refine ⟨c,fun z hz => ?_⟩
  have he : jets (fun j => up (inv (12*k) (B j).val)) z =
      jets (fun j => Chain.pull (12*k) (family B j)) z := by
    ext i j
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [near hz] with w hw
    simp only [up, inv, family, ofComplex_apply_of_im_pos hw]
  rw [wr_eq B (Chain.pos hz), wr_eq B hz, ← hc _ hz, he, Chain.determinant _ _ (analytic B) hz,
    mul_inv_cancel_left₀ (pow_ne_zero _ (Chain.ne hz))]

theorem modulus : ∀ z : ℂ, 0 < z.im →
    ‖up (wr B) (-1/z)‖ = ‖z‖^Chain.wt (12*k) m * ‖up (wr B) z‖ := by
  obtain ⟨c,hc⟩ := inversion B
  obtain ⟨u,hu⟩ := nonzero B (fun _ h => of_mem h)
  have hh := hc _ (Chain.pos u.im_pos)
  rw [show (-1:ℂ) / (-1/u) = u by field_simp, hc _ u.im_pos, up_coe] at hh
  have ht := congrArg norm hh
  simp only [norm_mul,norm_pow,norm_div,norm_neg,norm_one,one_div,inv_pow] at ht
  have hh' : ‖c‖ * ‖c‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hu)
    rw [one_mul]
    convert ht.symm using 1
    have hu' := norm_ne_zero_iff.mpr (Chain.ne u.im_pos)
    field_simp
  have hc' : ‖c‖ = 1 := by nlinarith [norm_nonneg c]
  intro z hz
  rw [hc _ hz, norm_mul,norm_pow,norm_mul,hc',one_mul]

end
end MixedPowers.Action
