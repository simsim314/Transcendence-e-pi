module

public import MixedPowers.Specialization

public section

/-!
# Section 8. No information is lost at the original evaluation

After recovering the frequency and replacement count, the remaining
columns have different orders. An identity on the upper half-plane
becomes an identity in the punctured disk, hence also at its center.
-/

namespace MixedPowers.Specialization
open Fit ShortArc Finset PowerSeries Filter Function
open scoped Topology
noncomputable section

variable {d k : ℕ}

theorem coeff_zero {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hs : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => a n * q^n) (f q))
    (hz : ∀ z : ℂ, 0 < z.im → f (Q z) = 0) (m : ℕ) : a m = 0 := by
  have hf (q : ℂ) (hq : ‖q‖ < 1) (hn : q ≠ 0) : f q = 0 := by
    have hp := Periodic.im_invQParam_pos_of_norm_lt_one one_pos hq hn
    have h := hz _ hp
    rwa [Eis.Q_eq, Periodic.qParam_right_inv one_ne_zero hn] at h
  have h0 : f 0 = 0 := by
    have hc := (Extract.analytic hs (show ‖(0 : ℂ)‖ < 1 by simp)).continuousAt
    have ht : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hn hq
      exact (hf q (by simpa [Metric.mem_ball] using hq) hn).symm
    exact tendsto_nhds_unique (hc.continuousWithinAt (s := {0}ᶜ)) ht
  have he : f =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    by_cases hn : q = 0
    · simpa [hn]
    exact hf q (by simpa [Metric.mem_ball] using hq) hn
  rw [Extract.coefficient hs one_pos, he.iteratedDeriv_eq m]
  simp

theorem order_front (c : Col d k) : (frontSeries c).order = (c.2.2.val : ℕ∞) := by
  have hu : e4.order = (↑(0 : ℕ) : ℕ∞) := by
    rw [order_eq_nat]
    simp [e4, Eis.a₄]
  rw [frontSeries, order_mul, order_K, order_pow, hu]
  simp

theorem row_coeff (w : Weights d k) (h : Vanishes w 0 1) (u v : Fin d) (m : ℕ) :
    (∑ j : Fin k, w (u,v,j) * ((coeff m (frontSeries (u,v,j)) : ℤ) : ℂ)) = 0 := by
  apply coeff_zero (f := fun q => ∑ j : Fin k, w (u,v,j) * front (u,v,j) q)
    (a := fun n => ∑ j : Fin k, w (u,v,j) * ((coeff n (frontSeries (u,v,j)) : ℤ) : ℂ))
    _ (fun _ hz => by_replacement w h hz u v) m
  intro q hq
  have hh := hasSum_sum (s := univ) (f := fun (j : Fin k) n =>
    w (u,v,j) * (((coeff n (frontSeries (u,v,j)) : ℤ) : ℂ) * q^n))
    (a := fun j => w (u,v,j) * front (u,v,j) q)
    (fun j _ => (front_series (u,v,j) q hq).mul_left _)
  exact hh.congr_fun fun n => by simp only [sum_mul, mul_assoc]

theorem independent (w : Weights d k) (h : Vanishes w 0 1) : w = 0 := by
  funext c
  obtain ⟨u,v,i⟩ := c
  change w (u,v,i) = 0
  by_contra hne
  let S := univ.filter (fun j : Fin k => w (u,v,j) ≠ 0)
  have hS : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
  let j := S.min' hS
  have hj : w (u,v,j) ≠ 0 := (mem_filter.mp (min'_mem S hS)).2
  have he := row_coeff w h u v j
  rw [sum_eq_single_of_mem j (mem_univ _)] at he
  · have hh : coeff j.val (frontSeries (u,v,j)) ≠ 0 :=
      (order_eq_nat.mp (order_front (u,v,j))).1
    exact mul_ne_zero hj (by exact_mod_cast hh) he
  · intro l _ hlj
    by_cases h0 : w (u,v,l) = 0
    · rw [h0, zero_mul]
    have hl : j ≤ l := min'_le S l (mem_filter.mpr ⟨mem_univ _,h0⟩)
    have hlt : j.val < l.val := lt_of_le_of_ne hl (fun e => hlj (Fin.ext e.symm))
    have hc : coeff j.val (frontSeries (u,v,l)) = 0 :=
      (order_eq_nat.mp (order_front (u,v,l))).2 j.val hlt
    simp [hc]

@[expose] def evaluate (d k : ℕ) : Weights d k →ₗ[ℂ] (UpperHalfPlane → ℂ) where
  toFun w z := ∑ c, w c * H c (Q z)
  map_add' := by intro u v; funext z; simp [add_mul, sum_add_distrib]
  map_smul' := by intro a u; funext z; simp [mul_sum, mul_assoc]

theorem injective (d k : ℕ) : Function.Injective (evaluate d k) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  apply independent
  intro z hz
  have he := congrFun hw (⟨z,hz⟩ : UpperHalfPlane)
  simpa [phi, forms, H, evaluate] using he

end
end MixedPowers.Specialization
