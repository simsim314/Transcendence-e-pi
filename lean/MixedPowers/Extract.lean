module

public import MixedPowers.Table
public import MixedPowers.Zeros

public section

/-!
# Extracting one coefficient at a time

The q and X bounds of §5 are ordinary one-variable Cauchy estimates.
Working with a convergent series lets us use the same proof for both.
-/

namespace MixedPowers.Extract
open Filter Metric FormalMultilinearSeries Finset
open scoped Topology ENNReal NNReal
noncomputable section

variable {f : ℂ → ℂ} {a : ℕ → ℂ} {R B s : ℝ}

theorem analytic (hs : ∀ q : ℂ, ‖q‖ < s → HasSum (fun n => a n * q^n) (f q))
    {z : ℂ} (hz : ‖z‖ < s) : AnalyticAt ℂ f z := by
  obtain ⟨t, ht, ht'⟩ := exists_between hz
  have ht0 := (norm_nonneg z).trans_lt ht
  let p := ofScalars ℂ a
  let ρ : ℝ≥0 := ⟨t,ht0.le⟩
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_tendsto (l := 0)
    have hρ : (ρ : ℝ) = t := rfl
    have h := (hs t (by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact ht')).summable
    simpa only [p, hρ, ofScalars_norm, norm_zero, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg ht0.le] using h.tendsto_atTop_zero.norm
  have hz' : z ∈ Metric.eball (0 : ℂ) p.radius := by
    apply Metric.mem_eball.mpr
    refine lt_of_lt_of_le ?_ hrad
    rw [edist_dist, ENNReal.coe_nnreal_eq, dist_zero_right]
    exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr ht
  apply (FormalMultilinearSeries.analyticOnNhd (p := p) z hz').congr
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  change ofScalarsSum a w = f w
  rw [ofScalars_sum_eq, ← (hs w hw).tsum_eq]
  apply tsum_congr
  intro n
  simp

theorem coefficient (hs : ∀ q : ℂ, ‖q‖ < s → HasSum (fun n => a n * q^n) (f q))
    (hs0 : 0 < s) (n : ℕ) : a n = iteratedDeriv n f 0 / n.factorial := by
  have hp : HasFPowerSeriesAt f (ofScalars ℂ a) 0 := by
    apply hasFPowerSeriesAt_iff'.mpr
    filter_upwards [ball_mem_nhds (0 : ℂ) hs0] with z hz
    have hz' : ‖z‖ < s := by simpa [mem_ball] using hz
    simpa [smul_eq_mul, mul_comm] using hs z hz'
  have h := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  simpa only [coeff_ofScalars] using congrArg (fun p => FormalMultilinearSeries.coeff p n) h

theorem cauchy (hs : ∀ q : ℂ, ‖q‖ < s → HasSum (fun n => a n * q^n) (f q))
    (hR : 0 < R) (hRs : R < s) (hb : ∀ q : ℂ, ‖q‖ = R → ‖f q‖ ≤ B) (n : ℕ) :
    ‖a n‖ ≤ B / R^n := by
  have hd : DifferentiableOn ℂ f (closedBall 0 R) := by
    intro z hz
    exact (analytic hs (by simpa [mem_closedBall] using
      (mem_closedBall.mp hz).trans_lt hRs : ‖z‖ < s)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    (hd.diffContOnCl_ball (Set.Subset.refl _)) (fun z hz => hb z (by simpa [mem_sphere] using hz))
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [coefficient hs (hR.trans hRs), norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  convert h using 1
  ring

theorem polynomial (a : ℕ → ℂ) {N : ℕ}
    (hb : ∀ X : ℂ, ‖X‖ = 1 → ‖∑ w ∈ range N, a w * X^w‖ ≤ B) (w : ℕ) (hw : w < N) :
    ‖a w‖ ≤ B := by
  let b (j : ℕ) := if j < N then a j else 0
  have hs (q : ℂ) (_ : ‖q‖ < 2) :
      HasSum (fun j => b j * q^j) (∑ j ∈ range N, a j * q^j) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := range N) (f := fun j => b j * q^j)
      (fun j hj => by simp [b, show ¬j < N by simpa using hj])
    rw [sum_congr rfl (g := fun j => a j * q^j) (fun j hj => by simp [b, mem_range.mp hj])] at h
    exact h
  simpa [b,hw] using cauchy hs one_pos (by norm_num) hb w

/-- The simultaneous coefficient bound in §5, before clearing denominators. -/
theorem table_bound {d k : ℕ} (c : Fit.Col d k) (hR : 0 < R) (hRs : R < 1)
    (hb : ∀ q X : ℂ, ‖q‖ = R → ‖X‖ = 1 → ‖Fit.Hhat c q X‖ ≤ B)
    (m w : ℕ) (hw : w < 8*d+1) : |(Fit.table c m w : ℝ)| ≤ B / R^m := by
  rw [← Complex.norm_intCast]
  apply polynomial (fun i => (Fit.table c m i : ℂ)) _ w hw
  intro X hX
  exact cauchy (fun q hq => Fit.table_series c q X hq) hR hRs (fun q hq => hb q X hq hX) m

end
end MixedPowers.Extract
