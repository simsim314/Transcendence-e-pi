module

public import MixedPowers.Cusp

public section

/-!
# The orders supplied by the construction

Every generator of the enlarged space is regular. Each function belonging
to the original row space carries the extra factor q^N, since the first N
coefficients of every row vanish.
-/

namespace MixedPowers.Cusp
open Fit Rows Specialization ShortArc Enlargement Finset UpperHalfPlane
open scoped Topology
noncomputable section
variable {d k L Y N : ℕ} {f : Functions}

theorem generated (w : Weights d k) (a b : ℂ) : Regular 0 (gen w a b) := by
  let x : Functions := fun z => a * z + b
  have hx : Regular 0 x := ((Regular.const a).mul Regular.coord).add (Regular.const b)
  have hw : Regular 0 (fun z => Eis.W (Q z)) :=
    .series _ fun _ h => Extract.analytic (fun _ hq => Eis.W_sum hq) h
  have ht := (hx.mul hw).add (Regular.const (12*(a*Columns.θ)))
  let v (c : Col d k) : Functions := fun z => w c * shape c (Q z) (x z) (a*Columns.θ)
  have hv (c : Col d k) : Regular 0 (v c) := by
    have hr : Regular 0 (fun z => front c (Q z)) :=
      .series _ fun _ h => Extract.analytic (front_series c) h
    convert ((hr.mul (hx.pow (weight c.1 - 2*c.2.1.val))).mul
      (ht.pow (2*c.2.1.val))).scale (w c) using 1
    funext z
    simp only [v, shape_formula, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
  rw [show gen w a b = ∑ c, v c by funext z; rw [Finset.sum_apply z _ v]; rfl]
  exact .sum _ _ fun i _ => hv i

theorem of_mem {r : ℚ} {p : Var d k L → ℤ} (hf : f ∈ V r p Y) : Regular 0 f := by
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨w,a,b,rfl⟩ := h; exact generated _ _ _
  | zero => exact .zero 0
  | add _ _ _ _ h g => exact h.add g
  | smul c _ _ h => exact h.scale c

theorem tails {r : ℚ} {p : Var d k L → ℤ} {j : ℕ}
    (h : ∀ m < N, gcoeff r p j m = 0) : Regular N (fun z => g r p j (Q z)) := by
  have ha : Disk (shifted (gcoeff r p j) N) := by
    intro q hq
    obtain ⟨t,ht,ht'⟩ := exists_between hq
    apply (shifted_differentiable N (g_series r p j) ((norm_nonneg _).trans_lt ht) ht').analyticAt
    exact Metric.closedBall_mem_nhds_of_mem (by simpa using ht)
  convert (Regular.qpow N).mul (Regular.series _ ha) using 1
  funext z
  exact factor (g_series r p j (Q z) (disk z.im_pos)) h

theorem originals {r : ℚ} {p : Var d k L → ℤ}
    (h : ∀ j < Y*L, ∀ m < N, gcoeff r p j m = 0) (hf : f ∈ (original r p Y).range) :
    Regular N f := by
  obtain ⟨w,rfl⟩ := hf
  obtain ⟨P,hP⟩ := w.property
  let v (j : ℕ) : Functions := fun z => P.val.coeff j * g r p j (Q z)
  have he : original r p Y w = ∑ j ∈ range (Y*L), v j := by
    funext z
    rw [Finset.sum_apply z _ v]
    change (∑ c, w.val c * H c (Q z)) = _
    rw [← hP]
    simp only [combine, LinearMap.coe_mk, AddHom.coe_mk, sum_mul, v, g_eq, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [he]
  exact .sum _ _ fun j hj => (tails (h j (mem_range.mp hj))).scale (P.val.coeff j)

end
end MixedPowers.Cusp
