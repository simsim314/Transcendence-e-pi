module

public import MixedPowers.Wronskian
public import Mathlib.Analysis.Complex.Convex

public section

/-!
# Section 9. Keeping track of a common power of q

Regular n f means that f is q^n times a polynomial in z with coefficients
analytic in q on the entire disk. The constructors let us track this
information without choosing representations for those polynomials.
-/

namespace MixedPowers.Cusp
open ShortArc Enlargement UpperHalfPlane Finset Filter
open scoped Topology
noncomputable section

@[expose] def up (f : Functions) (z : ℂ) := f (ofComplex z)
@[simp] theorem up_coe (f : Functions) (z : ℍ) : up f z = f z := by simp [up]

theorem near {z : ℂ} (hz : 0 < z.im) : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
  isOpen_upperHalfPlaneSet.mem_nhds (show z ∈ upperHalfPlaneSet from hz)

theorem disk {z : ℂ} (hz : 0 < z.im) : ‖Q z‖ < 1 := by
  rw [norm_Q, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (by positivity)

@[expose] def Disk (A : ℂ → ℂ) : Prop := ∀ q, ‖q‖ < 1 → AnalyticAt ℂ A q

inductive Regular : ℕ → Functions → Prop
  | qpow (n : ℕ) : Regular n (fun z => Q z ^ n)
  | coord : Regular 0 (fun z => (z : ℂ))
  | series (A : ℂ → ℂ) (h : Disk A) : Regular 0 (fun z => A (Q z))
  | add {n : ℕ} {f g : Functions} : Regular n f → Regular n g → Regular n (f + g)
  | mul {n m : ℕ} {f g : Functions} : Regular n f → Regular m g → Regular (n+m) (f * g)

namespace Regular
variable {n m : ℕ} {f g : Functions}

theorem const (c : ℂ) : Regular 0 (fun _ => c) :=
  series (fun _ => c) (fun _ _ => analyticAt_const)
theorem zero (n : ℕ) : Regular n 0 := by
  simpa using (qpow n).mul (show Regular 0 0 from const 0)
theorem scale (c : ℂ) (hf : Regular n f) : Regular n (c • f) := by
  rw [← Nat.zero_add n]
  exact (const c).mul hf
theorem pow (hf : Regular 0 f) (m : ℕ) : Regular 0 (f^m) := by
  induction m with
  | zero => rw [pow_zero]; exact const 1
  | succ m ih => rw [pow_succ]; exact ih.mul hf
theorem sum {ι : Type} (s : Finset ι) (a : ι → Functions)
    (ha : ∀ i ∈ s, Regular n (a i)) : Regular n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero n
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (ha i (mem_insert_self _ _)).add (ih fun j hj => ha j (mem_insert_of_mem hj))
theorem prod {ι : Type} (s : Finset ι) (b : ι → ℕ) (a : ι → Functions)
    (ha : ∀ i ∈ s, Regular (b i) (a i)) : Regular (∑ i ∈ s, b i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty]; exact const 1
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (ha i (mem_insert_self _ _)).mul (ih fun j hj => ha j (mem_insert_of_mem hj))

@[expose] def κ : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I

theorem q_an (z : ℂ) : AnalyticAt ℂ Q z :=
  (analyticAt_const.mul analyticAt_id).cexp

theorem q_der (z : ℂ) : HasDerivAt Q (Q z * κ) z := by
  simpa only [mul_one] using! ((hasDerivAt_id' z).const_mul κ).cexp

theorem analytic (hf : Regular n f) {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (up f) z := by
  induction hf with
  | qpow n =>
    apply ((q_an z).pow n).congr
    filter_upwards [near hz] with w hw
    simp [up, ofComplex_apply_of_im_pos hw]
  | coord =>
    apply (analyticAt_id (𝕜 := ℂ)).congr
    filter_upwards [near hz] with w hw
    simp [up, ofComplex_apply_of_im_pos hw]
  | series A h =>
    apply ((h _ (disk hz)).comp (q_an z)).congr
    filter_upwards [near hz] with w hw
    simp [up, ofComplex_apply_of_im_pos hw]
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig

@[expose] def D (i : ℕ) (f : Functions) : Functions := fun z => iteratedDeriv i (up f) z

theorem first (hf : Regular n f) : Regular n (fun z : ℍ => deriv (up f) z) := by
  induction hf with
  | qpow n =>
    convert (qpow n).scale (n * κ) using 1
    funext z
    have h : up (fun w => Q w ^ n) =ᶠ[𝓝 (z:ℂ)] (fun w => Q w ^ n) := by
      filter_upwards [near z.im_pos] with w hw
      simp [up, ofComplex_apply_of_im_pos hw]
    rw [h.deriv_eq, ((q_der z).fun_pow n).deriv]
    change _ = (n:ℂ) * κ * Q z ^ n
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  | coord =>
    convert const 1 using 1
    funext z
    have h : up (fun w => (w : ℂ)) =ᶠ[𝓝 (z:ℂ)] id := by
      filter_upwards [near z.im_pos] with w hw
      simp [up, ofComplex_apply_of_im_pos hw]
    rw [h.deriv_eq, deriv_id]
  | series A ha =>
    convert series (fun q => deriv A q * (q * κ))
      (fun q hq => (ha _ hq).deriv.mul (analyticAt_id.mul analyticAt_const)) using 1
    funext z
    have h : up (fun w => A (Q w)) =ᶠ[𝓝 (z:ℂ)] A ∘ Q := by
      filter_upwards [near z.im_pos] with w hw
      simp [up, ofComplex_apply_of_im_pos hw]
    rw [h.deriv_eq, (((ha _ (disk z.im_pos)).differentiableAt.hasDerivAt).comp
      (z:ℂ) (q_der z)).deriv]
  | @add n f g hf hg ih ig =>
    convert ih.add ig using 1
    funext z
    exact deriv_add (hf.analytic z.im_pos).differentiableAt (hg.analytic z.im_pos).differentiableAt
  | @mul n m f g hf hg ih ig =>
    convert (ih.mul hg).add (hf.mul ig) using 1
    funext z
    simpa only [up_coe] using!
      deriv_mul (hf.analytic z.im_pos).differentiableAt (hg.analytic z.im_pos).differentiableAt

theorem diff (hf : Regular n f) (i : ℕ) : Regular n (D i f) := by
  induction i with
  | zero => rw [show D 0 f = f by funext z; simp [D]]; exact hf
  | succ i ih =>
    convert ih.first using 1
    funext z
    have h : up (D i f) =ᶠ[𝓝 (z:ℂ)] iteratedDeriv i (up f) := by
      filter_upwards [near z.im_pos] with w hw
      simp [up, D, ofComplex_apply_of_im_pos hw]
    exact (congrFun (iteratedDeriv_succ (n := i) (f := up f)) z).trans h.deriv_eq.symm

end Regular
end
end MixedPowers.Cusp
