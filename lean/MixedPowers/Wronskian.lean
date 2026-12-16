module

public import MixedPowers.Enlargement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

public section

/-!
# Why the Wronskian of independent analytic functions is nonzero

Use induction on the number of columns. Work in a disk where f₀ is nonzero.
After division by f₀, the first column is 1, so differentiation removes it.
Any constant relation between the new derivatives would integrate to a
relation among the original functions. This proof only uses ordinary
derivatives and the identity theorem.
-/

namespace MixedPowers.Wron
open Matrix Finset Filter Metric
open scoped Topology
noncomputable section
variable {m : ℕ} {U : Set ℂ}

@[expose] def combo (f : Fin m → ℂ → ℂ) (a : Fin m → ℂ) (z : ℂ) :=
  ∑ i, a i * f i z

@[expose] def IndependentOn (U : Set ℂ) (f : Fin m → ℂ → ℂ) : Prop :=
  ∀ z ∈ U, ∀ a, combo f a =ᶠ[𝓝 z] (fun _ => 0) → a = 0

@[expose] def jets (f : Fin m → ℂ → ℂ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of (fun i j => iteratedDeriv i.val (f j) z)

theorem combo_an (f : Fin m → ℂ → ℂ) (a : Fin m → ℂ)
    {z : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) z) : AnalyticAt ℂ (combo f a) z := by
  unfold combo
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hf i)

theorem combo_der (f : Fin m → ℂ → ℂ) (a : Fin m → ℂ)
    {z : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) z) (j : ℕ) :
    iteratedDeriv j (combo f a) z = ∑ i, a i * iteratedDeriv j (f i) z := by
  unfold combo
  rw [iteratedDeriv_fun_sum (f := fun i t => a i * f i t)
    (fun i _ => (analyticAt_const.mul (hf i)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]

theorem combo_deriv (f : Fin m → ℂ → ℂ) (a : Fin m → ℂ)
    {z : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) z) :
    deriv (combo f a) z = combo (fun i => deriv (f i)) a z := by
  simpa only [iteratedDeriv_one, combo] using combo_der f a hf 1

theorem kill (f : Fin m → ℂ → ℂ) (a : Fin m → ℂ)
    {z : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) z) :
    jets f z *ᵥ a = 0 ↔ ∀ i < m, iteratedDeriv i (combo f a) z = 0 := by
  have hv (i : Fin m) : (jets f z *ᵥ a) i = iteratedDeriv i.val (combo f a) z := by
    rw [combo_der f a hf]
    simp only [Matrix.mulVec, dotProduct, jets, Matrix.of_apply, mul_comm]
  constructor
  · intro h i hi
    rw [← hv ⟨i,hi⟩, h]
    rfl
  · intro h
    funext i
    rw [hv, h i i.isLt]
    rfl

theorem first_nonzero {f : Fin (m+1) → ℂ → ℂ} (hu : IsOpen U) (hne : U.Nonempty)
    (hi : IndependentOn U f) : ∃ z ∈ U, f 0 z ≠ 0 := by
  by_contra! hz
  obtain ⟨z,hzU⟩ := hne
  let a (i : Fin (m+1)) : ℂ := if i = 0 then 1 else 0
  have h := hi z hzU a (by
    filter_upwards [hu.mem_nhds hzU] with t ht
    simp [combo, a, ite_mul, hz t ht])
  have ha := congrFun h 0
  simp [a] at ha

@[expose] def quotients (f : Fin (m+1) → ℂ → ℂ) (i : Fin m) (z : ℂ) :=
  f i.succ z / f 0 z

theorem quotient_combo (f : Fin (m+1) → ℂ → ℂ) (a : Fin (m+1) → ℂ)
    {z : ℂ} (hn : f 0 z ≠ 0) :
    combo f a z = (a 0 + combo (quotients f) (fun i => a i.succ) z) * f 0 z := by
  rw [combo, Fin.sum_univ_succ, add_mul, combo, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [quotients, mul_assoc, div_mul_cancel₀ _ hn]

theorem reduce_independent {f : Fin (m+1) → ℂ → ℂ} (hu : IsOpen U)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (f i) z)
    (hn : ∀ z ∈ U, f 0 z ≠ 0) (hi : IndependentOn U f) :
    IndependentOn U (fun i => deriv (quotients f i)) := by
  intro z hz a ha
  let F := combo (quotients f) a
  have hg (w : ℂ) (hw : w ∈ U) (i : Fin m) : AnalyticAt ℂ (quotients f i) w :=
    (hf w hw i.succ).div (hf w hw 0) (hn w hw)
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hu.mem_nhds hz) (show {w | combo (fun i => deriv (quotients f i)) a w = 0} ∈
      𝓝 z from ha))
  have hd : DifferentiableOn ℂ F (ball z ε) :=
    fun w hw => (combo_an _ _ (hg w (hs hw).1)).differentiableAt.differentiableWithinAt
  have h0 : Set.EqOn (deriv F) 0 (ball z ε) :=
    fun w hw => (combo_deriv _ _ (hg w (hs hw).1)).trans (hs hw).2
  have hc {w : ℂ} (hw : w ∈ ball z ε) : F w = F z :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z ε).isPreconnected hd h0 hw (mem_ball_self hε)
  let b : Fin (m+1) → ℂ := Fin.cons (-F z) a
  have hb := hi z hz b (by
    filter_upwards [ball_mem_nhds z hε] with w hw
    rw [quotient_combo f b (hn w (hs hw).1)]
    simp only [b, Fin.cons_zero, Fin.cons_succ]
    change (-F z + F w) * f 0 w = 0
    rw [hc hw, neg_add_cancel, zero_mul])
  funext i
  simpa [b] using congrFun hb i.succ

/-- A kernel vector for the original jets loses its first coordinate
and becomes a kernel vector for the differentiated quotients. -/
theorem reduce_kernel {f : Fin (m+1) → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) z) (hn : f 0 z ≠ 0) (a : Fin (m+1) → ℂ)
    (ha : jets f z *ᵥ a = 0) :
    jets (fun i => deriv (quotients f i)) z *ᵥ (fun i => a i.succ) = 0 := by
  let b (i : Fin m) := a i.succ
  let F (w : ℂ) := a 0 + combo (quotients f) b w
  have hg (i : Fin m) : AnalyticAt ℂ (quotients f i) z :=
    (hf i.succ).div (hf 0) hn
  have hF : AnalyticAt ℂ F z := analyticAt_const.add (combo_an _ _ hg)
  have he : combo f a =ᶠ[𝓝 z] F * f 0 := by
    filter_upwards [(hf 0).continuousAt.eventually_ne hn] with w hw
    exact quotient_combo _ _ hw
  have hzero (i : ℕ) (hi : i < m+1) : iteratedDeriv i (F * f 0) z = 0 :=
    (he.iteratedDeriv_eq i).symm.trans ((kill f a hf).mp ha i hi)
  apply (kill _ _ (fun i => (hg i).deriv)).mpr
  intro i hi
  have hk := hzero (i+1) (by omega)
  rw [Zeros.leading_product hF (hf 0) hn (fun j hj => hzero j (by omega))] at hk
  have hk' := (mul_eq_zero.mp hk).resolve_right hn
  unfold F at hk'
  rw [iteratedDeriv_fun_add analyticAt_const.contDiffAt (combo_an _ _ hg).contDiffAt,
    iteratedDeriv_const, ite_eq_right (by omega), zero_add, combo_der _ _ hg] at hk'
  rw [combo_der _ _ (fun j => (hg j).deriv)]
  simp_rw [iteratedDeriv_succ'] at hk'
  exact hk'

theorem nonvanishing {f : Fin m → ℂ → ℂ} (hu : IsOpen U) (hne : U.Nonempty)
    (hf : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (f i) z) (hi : IndependentOn U f) :
    ∃ z ∈ U, (jets f z).det ≠ 0 := by
  induction m generalizing U with
  | zero =>
    obtain ⟨z,hz⟩ := hne
    exact ⟨z,hz,by simp⟩
  | succ m ih =>
    obtain ⟨z,hz,hn⟩ := first_nonzero hu hne hi
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hu.mem_nhds hz) (show {w | f 0 w ≠ 0} ∈ 𝓝 z from
        (hf z hz 0).continuousAt.eventually_ne hn))
    have hg (w : ℂ) (hw : w ∈ ball z ε) (i : Fin m) : AnalyticAt ℂ (quotients f i) w :=
      (hf w (hs hw).1 i.succ).div (hf w (hs hw).1 0) (hs hw).2
    have hInd := reduce_independent (f := f) (U := ball z ε) isOpen_ball
      (fun t ht => hf t (hs ht).1) (fun t ht => (hs ht).2) (fun t ht => hi t (hs ht).1)
    obtain ⟨w,hw,hdet⟩ := ih isOpen_ball ⟨z,mem_ball_self hε⟩
      (fun t ht i => (hg t ht i).deriv) hInd
    refine ⟨w,(hs hw).1,?_⟩
    intro hzero
    obtain ⟨a,ha,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
    have hsub := reduce_kernel (hf w (hs hw).1) (hs hw).2 a he
    have hb : (fun i : Fin m => a i.succ) = 0 := by
      by_contra hb
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,hb,hsub⟩)
    have h0 := (kill _ _ (hf w (hs hw).1)).mp he 0 (Nat.succ_pos _)
    rw [iteratedDeriv_zero, quotient_combo _ _ (hs hw).2, hb] at h0
    have ha0 : a 0 = 0 := by simpa [combo] using (mul_eq_zero.mp h0).resolve_right (hs hw).2
    apply ha
    funext i
    cases i using Fin.cases with
    | zero => exact ha0
    | succ j => exact congrFun hb j

end
end MixedPowers.Wron
