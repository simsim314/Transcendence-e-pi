module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

public section

/-!
# One small factor controls a rotated product

The argument from Section 6, independent of the transcendence result.  On a
circle, every rotated copy of f is at most M in norm.  At every point at
least one copy is at most s.  If s M^(Y-1) < 1, an integer constant term
has to vanish.  The small factor may have a different index at every point.
-/

open Metric
namespace MixedPowers.ShortArc

/-- A boundary estimate also holds inside the disk. -/
theorem disk_bound {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖f w‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.diffContOnCl_ball (Set.Subset.refl (closedBall (0 : ℂ) r)))
  · intro z hz
    apply hM z
    simpa [frontier_ball _ hr.ne', mem_sphere] using hz
  · simpa [closure_ball _ hr.ne', mem_closedBall] using hw

/-- Remove the one small factor before bounding the other Y - 1 factors. -/
theorem one_small_factor {Y : ℕ} (v : Fin Y → ℂ) {M s : ℝ}
    (hM : ∀ i, ‖v i‖ ≤ M) (hs : ∃ i, ‖v i‖ ≤ s) :
    ‖∏ i, v i‖ ≤ s * M ^ (Y - 1) := by
  obtain ⟨j, hj⟩ := hs
  have hs0 := (norm_nonneg _).trans hj
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  apply mul_le_mul hj _ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hs0
  calc
    _ ≤ ∏ _i ∈ Finset.univ.erase j, M :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hM i)
    _ = _ := by simp [Finset.card_erase_of_mem]

/-- If each orbit meets the small set, the integer f(0) must vanish. -/
theorem vanishing {Y : ℕ} {r M s : ℝ} {f : ℂ → ℂ} {a : ℤ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (ha : f 0 = (a : ℂ)) (ω : Fin Y → ℂ) (hω : ∀ i, ‖ω i‖ = 1)
    (hM : ∀ z : ℂ, ‖z‖ = r → ‖f z‖ ≤ M)
    (hs : ∀ z : ℂ, ‖z‖ = r → ∃ i, ‖f (ω i * z)‖ ≤ s)
    (hbudget : s * M ^ (Y - 1) < 1) : a = 0 := by
  let P : ℂ → ℂ := fun z => ∏ i, f (ω i * z)
  have hd : DifferentiableOn ℂ P (closedBall 0 r) := by
    apply DifferentiableOn.fun_finsetProd (f := fun i z => f (ω i * z))
    intro i _
    apply hf.comp (f := fun z => ω i * z) (by fun_prop)
    intro z hz
    simpa [mem_closedBall, norm_mul, hω i] using hz
  have hb (z : ℂ) (hz : ‖z‖ = r) : ‖P z‖ ≤ s * M ^ (Y - 1) := by
    apply one_small_factor (fun i => f (ω i * z)) _ (hs z hz)
    intro i
    exact hM _ (by rw [norm_mul, hω i, one_mul, hz])
  have hp : ‖P 0‖ < 1 :=
    (disk_bound hr hd hb (by simpa using hr.le : ‖(0 : ℂ)‖ ≤ r)).trans_lt hbudget
  by_contra hne
  have h1 : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  have h2 : 1 ≤ ‖P 0‖ := by
    simpa [P, ha, norm_pow] using one_le_pow₀ (n := Y) h1
  exact (not_lt_of_ge h2) hp

end MixedPowers.ShortArc
