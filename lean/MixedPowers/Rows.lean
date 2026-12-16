module

public import MixedPowers.Parameters

public section

/-!
# Section 7. Interpolation applied to the actual array

We undo the shift one column at a time. The highest nonzero coefficient
survives because its diagonal factor is a power of the denominator.
The projected row map then depends only on a list of L ordinary
derivatives of a single interpolating polynomial.
-/

namespace MixedPowers.Rows
open Fit Interpolation Grouping Finset Polynomial Module
noncomputable section
variable {d k L G Y : ℕ}

@[expose] def b (r : ℚ) (p : Var d k L → ℤ) (c : Col d k) (j : Fin L) : ℤ :=
  ∑ l : Fin L, p (c,l) * Shift.coeff r.num r.den l j

theorem b_ne (r : ℚ) {p : Var d k L → ℤ} (hp : p ≠ 0) :
    ∃ c j, b r p c j ≠ 0 := by
  exact Shift.unshift_ne r hp

theorem extend_sum (r : ℚ) (l : Fin L) (n i : ℕ) :
    Shift.integerAtZero r.num r.den n l i =
    ∑ j : Fin L, Shift.coeff r.num r.den l j * Derivatives.atZero n j i := by
  unfold Shift.integerAtZero
  rw [Fin.sum_univ_eq_sum_range (fun j => Shift.coeff r.num r.den l j * Derivatives.atZero n j i)]
  apply sum_subset (range_mono l.isLt)
  intro j _ hj
  have hlj : l.val < j := by simp only [mem_range] at hj; omega
  simp [Shift.coeff, Nat.choose_eq_zero_of_lt hlj]

@[expose] def row (r : ℚ) (p : Var d k L → ℤ) (i : ℕ) (c : Col d k) : ℂ :=
  ∑ l : Fin L, ((p (c,l) * Shift.integerAtZero r.num r.den (freq c.1) l i : ℤ) : ℂ)

theorem row_formula (r : ℚ) (p : Var d k L → ℤ) (i : ℕ) (c : Col d k) :
    row r p i c = ∑ j : Fin L, (b r p c j : ℂ) * (Derivatives.atZero (freq c.1) j i : ℂ) := by
  simp only [row, extend_sum r, b, Int.cast_mul, Int.cast_sum, Int.cast_natCast, mul_sum, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc]

theorem g_eq (r : ℚ) (p : Var d k L → ℤ) (i : ℕ) (q : ℂ) :
    g r p i q = ∑ c, row r p i c * H c q := by
  rw [g_formula, Fintype.sum_prod_type]
  simp only [row, sum_mul]

/-- The image is the space of row combinations. -/
@[expose] def combine (r : ℚ) (p : Var d k L → ℤ) (J : ℕ) :
    degreeLT ℂ J →ₗ[ℂ] (Col d k → ℂ) where
  toFun P c := ∑ i ∈ range J, P.val.coeff i * row r p i c
  map_add' := by
    intro P R
    funext c
    simp [add_mul, sum_add_distrib]
  map_smul' := by
    intro a P
    funext c
    simp [mul_sum, mul_assoc]

@[expose] def Space (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) :=
  LinearMap.range (combine r p (Y*L))

theorem pairing (r : ℚ) (p : Var d k L → ℤ) (hJ : 0 < Y*L)
    (P : degreeLT ℂ (Y*L)) (c : Col d k) :
    combine r p (Y*L) P c =
    ∑ j : Fin L, (b r p c j : ℂ) * (derivative^[j.val] P.val).eval (freq c.1 : ℂ) := by
  change (∑ i ∈ range (Y*L), P.val.coeff i * row r p i c) = _
  simp only [row_formula, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_left_comm (P.val.coeff _) (b r p c j : ℂ)]
  rw [← mul_sum, Derivatives.sample_monomials P.property hJ]

theorem rank_le (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) : finrank ℂ (Space r p Y) ≤ Y*L := by
  let : FiniteDimensional ℂ (degreeLT ℂ (Y*L)) :=
    (degreeLTEquiv ℂ (Y*L)).symm.finiteDimensional
  have h := LinearMap.finrank_range_le (combine r p (Y*L))
  rw [(degreeLTEquiv ℂ (Y*L)).finrank_eq, finrank_pi, Fintype.card_fin] at h
  exact h

abbrev Within (d k : ℕ) := Fin d × Fin k

@[expose] def project (r : ℚ) (p : Var d k L → ℤ) (Y : ℕ) (u : Fin d) :
    Space r p Y →ₗ[ℂ] (Within d k → ℂ) where
  toFun v w := v.val (u,w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[expose] def localMap (r : ℚ) (p : Var d k L → ℤ) (u : Fin d) :
    (Fin L → ℂ) →ₗ[ℂ] (Within d k → ℂ) where
  toFun a w := ∑ j, (b r p (u,w) j : ℂ) * a j
  map_add' := by intro x y; funext w; simp [mul_add, sum_add_distrib]
  map_smul' := by intro z x; funext w; simp [mul_sum, mul_left_comm]

theorem separate (r : ℚ) (p : Var d k L → ℤ) (hJ : 0 < Y*L)
    {u : Fin Y → Fin d} (hu : Function.Injective u) :
    Separates (fun i => project r p Y (u i)) := by
  have hfreq : Function.Injective (fun i => (freq (u i) : ℂ)) :=
    (Nat.cast_injective.comp (freq_injective d)).comp hu
  apply separates hfreq _ (fun i => localMap r p (u i)) (combine r p (Y*L)).rangeRestrict
  · exact LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)
  · intro P i
    funext w
    exact pairing r p hJ P (u i,w)

theorem rank_sum (r : ℚ) (p : Var (G*Y) k L → ℤ) (hJ : 0 < Y*L) :
    (∑ u : Fin (G*Y), finrank ℂ (LinearMap.range (project r p Y u))) ≤
      G * finrank ℂ (Space r p Y) := by
  let v (g : Fin G) (i : Fin Y) := finProdFinEquiv (g,i)
  have hv (g : Fin G) : Function.Injective (v g) := by
    intro i j he
    exact congrArg Prod.snd (finProdFinEquiv.injective he)
  have h := sum_of_ranks (fun g i => project r p Y (v g i)) (fun g => separate r p hJ (hv g))
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin G × Fin Y ≃ Fin (G*Y)), Fintype.sum_prod_type]
  exact h

theorem positive (r : ℚ) {p : Var (G*Y) k L → ℤ} (hp : p ≠ 0) (hJ : 0 < Y*L) :
    0 < finrank ℂ (Space r p Y) := by
  obtain ⟨⟨u,w⟩,j,hb⟩ := b_ne r hp
  obtain ⟨⟨g,i⟩,hu⟩ := (finProdFinEquiv : Fin G × Fin Y ≃ Fin (G*Y)).surjective u
  subst u
  let v (i : Fin Y) := finProdFinEquiv (g,i)
  have hv : Function.Injective v := by
    intro i j he
    exact congrArg Prod.snd (finProdFinEquiv.injective he)
  have hfreq : Function.Injective (fun i => (freq (v i) : ℂ)) :=
    (Nat.cast_injective.comp (freq_injective _)).comp hv
  obtain ⟨P,hP⟩ := prescribe hfreq (fun _ (l : Fin L) => if j = l then (1 : ℂ) else 0)
  have he (l : Fin L) : (derivative^[l.val] P.val).eval (freq (v i) : ℂ) =
      if j = l then (1 : ℂ) else 0 := congrFun (congrFun hP i) l
  let a : Space r p Y := (combine r p (Y*L)).rangeRestrict P
  have ha : a.val (v i,w) ≠ 0 := by
    change combine r p (Y*L) P (v i,w) ≠ 0
    rw [pairing r p hJ]
    simp only [he, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    exact_mod_cast hb
  apply Module.finrank_pos_iff.mpr
  exact ⟨⟨a,0,fun h => ha (by rw [h]; rfl)⟩⟩

end
end MixedPowers.Rows
