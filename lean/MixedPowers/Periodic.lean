module

public import MixedPowers.Determinant

public section

/-!
# Eliminating the polynomial in z

On the sequence z, z+1, ... the value of q stays fixed. A nonzero
polynomial cannot pick up a multiplier under translation other than 1,
by comparison of leading coefficients. A periodic polynomial is constant.
-/

namespace MixedPowers.Cusp
open ShortArc Enlargement Specialization Polynomial UpperHalfPlane
noncomputable section
variable {n : ℕ} {f : Functions}

theorem per (z : ℂ) (i : ℕ) : Q (z+i) = Q z := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ, ← add_assoc, periodic, ih]

theorem high {z : ℂ} (hz : 0 < z.im) (i : ℕ) : 0 < (z+i).im := by simpa using hz

theorem polynomial (hf : Regular n f) :
    ∃ A, Disk A ∧ ∀ z : ℂ, 0 < z.im → ∃ P : ℂ[X],
      P.eval 0 = Q z ^ n * A (Q z) ∧ ∀ i : ℕ, P.eval (z+i) = up f (z+i) := by
  induction hf with
  | qpow n =>
    refine ⟨fun _ => 1, fun _ _ => analyticAt_const, fun z hz => ⟨C (Q z^n), by simp, ?_⟩⟩
    intro i
    simp [up, ofComplex_apply_of_im_pos (high hz i), per]
  | coord =>
    refine ⟨fun _ => 0, fun _ _ => analyticAt_const, fun z hz => ⟨X, by simp, ?_⟩⟩
    intro i
    simp [up, ofComplex_apply_of_im_pos (high hz i)]
  | series A ha =>
    refine ⟨A, ha, fun z hz => ⟨C (A (Q z)), by simp, ?_⟩⟩
    intro i
    simp [up, ofComplex_apply_of_im_pos (high hz i), per]
  | add _ _ hf hg =>
    obtain ⟨A,ha,he⟩ := hf
    obtain ⟨B,hb,hg⟩ := hg
    refine ⟨fun q => A q + B q,fun q hq => (ha q hq).add (hb q hq),fun z hz => ?_⟩
    obtain ⟨P,hp,hP⟩ := he z hz
    obtain ⟨R,hr,hR⟩ := hg z hz
    exact ⟨P+R, by rw [eval_add,hp,hr,mul_add], fun i => by rw [eval_add,hP,hR]; rfl⟩
  | mul _ _ hf hg =>
    obtain ⟨A,ha,he⟩ := hf
    obtain ⟨B,hb,hg⟩ := hg
    refine ⟨fun q => A q * B q,fun q hq => (ha q hq).mul (hb q hq),fun z hz => ?_⟩
    obtain ⟨P,hp,hP⟩ := he z hz
    obtain ⟨R,hr,hR⟩ := hg z hz
    exact ⟨P*R, by rw [eval_mul,hp,hr,pow_add]; ring, fun i => by rw [eval_mul,hP,hR]; rfl⟩

theorem many (z : ℂ) : Function.Injective (fun i : ℕ => z+i) :=
  fun _ _ h => Nat.cast_injective (add_left_cancel h)

theorem multiplier {c : ℂ} (hf : Regular n f) (hne : ∃ z : ℍ, f z ≠ 0)
    (ht : ∀ z : ℂ, 0 < z.im → up f (z+1) = c * up f z) : c = 1 := by
  obtain ⟨z,hz⟩ := hne
  obtain ⟨_,_,he⟩ := polynomial hf
  obtain ⟨P,_,hP⟩ := he z z.im_pos
  have hp : P ≠ 0 := by
    intro h
    apply hz
    simpa [h] using (hP 0).symm
  have heq : P.comp (X+C 1) = C c * P := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (many z)).mono
    rintro _ ⟨i,rfl⟩
    change eval _ _ = eval _ _
    rw [eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_C,
      show (z:ℂ) + i + 1 = z + ((i+1:ℕ):ℂ) by push_cast; ring, hP, hP, Nat.cast_succ, ← add_assoc]
    exact ht _ (high z.im_pos i)
  have h := congrArg leadingCoeff heq
  rw [leadingCoeff_comp (by simp), leadingCoeff_X_add_C, one_pow, mul_one, leadingCoeff_mul,
    leadingCoeff_C] at h
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp) (h.symm.trans (one_mul _).symm)

theorem descend {c : ℂ} (hf : Regular n f) (hne : ∃ z : ℍ, f z ≠ 0)
    (ht : ∀ z : ℂ, 0 < z.im → up f (z+1) = c * up f z) :
    ∃ A, Disk A ∧ ∀ z : ℂ, 0 < z.im → up f z = Q z ^ n * A (Q z) := by
  obtain rfl : c = 1 := multiplier hf hne ht
  obtain ⟨A,ha,he⟩ := polynomial hf
  refine ⟨A,ha,fun z hz => ?_⟩
  obtain ⟨P,hp,hP⟩ := he z hz
  have hper (i : ℕ) : up f (z+i) = up f z := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, ← add_assoc, ht _ (high hz i), one_mul, ih]
  have h := poly_zeros (P-C (up f z)) (many z)
    (fun i => by rw [eval_sub,eval_C,hP,hper,sub_self]) 0
  rw [eval_sub,eval_C,hp,sub_eq_zero] at h
  exact h.symm

end
end MixedPowers.Cusp
