module

public import TauCeti.FieldTheory.FunctionField.PlaneCurve.Projective
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-! # The line at infinity of a smooth conic

Let `F / K` be the function field of a smooth conic `G = 0`, with affine coordinates `x, y`
generating `F`. The divisor `E = (x)_∞ ⊔ (y)_∞` cut out on the conic by the line at infinity has
degree `2` (`TauCeti.exists_degree_eq_two_of_isHomogeneous`). Unlike
`TauCeti.degree_sup_poles_of_isHomogeneous`, the coordinates need not be transcendental or
nonzero: a translation and a swap of the coordinates reduce to that case. -/

@[expose] public section

open MvPolynomial Matrix
open scoped IntermediateField

namespace TauCeti

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Translating by a constant does not change the pole part of the order. -/
private theorem neg_ord_add_algebraMap_sup (P : Place K F) (y : F) (c : K) :
    -P.ord (y + algebraMap K F c) ⊔ 0 = -P.ord y ⊔ 0 := by
  have hc := P.algebraMap_mem_integers c
  by_cases hy : y ∈ P.integers
  · have h1 := (P.mem_integers_iff_ord_nonneg).mp hy
    have h2 := (P.mem_integers_iff_ord_nonneg).mp (add_mem hy hc)
    omega
  · have hy0 : y ≠ 0 := by rintro rfl; exact hy (zero_mem _)
    have hneg : P.ord y < 0 := by
      by_contra h; exact hy ((P.mem_integers_iff_ord_nonneg).mpr (by omega))
    by_cases hc0 : algebraMap K F c = 0
    · rw [hc0, add_zero]
    · have hc' := (P.mem_integers_iff_ord_nonneg).mp hc
      rw [P.ord_add_eq_min_of_ord_ne hy0 hc0 (by omega), min_eq_left (by omega)]

/-- **The line at infinity of a smooth conic has degree two.** For affine coordinates `x, y`
generating the function field `F` of a smooth conic `G(x, y, 1) = 0`, the divisor
`E = (x)_∞ ⊔ (y)_∞` cut out by the line at infinity has degree `2`. Unlike
`TauCeti.degree_sup_poles_of_isHomogeneous`, neither coordinate needs to be transcendental or
nonzero. -/
theorem exists_degree_eq_two_of_isHomogeneous [IsAlgClosed K] (hF : IsFunctionField K F)
    {G : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous 2)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    {x y : F} (hgen : K⟮x, y⟯ = ⊤) (h : aeval ![x, y, 1] G = 0) :
    ∃ E : Divisor K F, (∀ P : Place K F, E.coeff P = (-P.ord x ⊔ 0) ⊔ (-P.ord y ⊔ 0)) ∧
      Divisor.degree E = 2 := by
  -- Translate `y` to make it nonzero, when `x` is transcendental.
  have key (x y : F) (G : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2)
      (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
      (hx : Transcendental K x) (hgen : K⟮x, y⟯ = ⊤) (h : aeval ![x, y, 1] G = 0) :
      ∃ E : Divisor K F, (∀ P : Place K F, E.coeff P = (-P.ord x ⊔ 0) ⊔ (-P.ord y ⊔ 0)) ∧
        Divisor.degree E = 2 := by
    obtain ⟨c, hc⟩ : ∃ c : K, y + algebraMap K F c ≠ 0 := by
      by_cases hy : y = 0
      · exact ⟨1, by simp [hy]⟩
      · exact ⟨0, by simpa using hy⟩
    set M : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, -c; 0, 0, 1]
    have hM : M.det = 1 := by simp [M, Matrix.det_fin_three]
    have hv : M.map (algebraMap K F) *ᵥ ![x, y + algebraMap K F c, 1] = ![x, y, 1] := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hgen' : K⟮x, y + algebraMap K F c⟯ = ⊤ := by
      rw [← hgen]
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro w (hw | hw)
        · rw [hw]; exact IntermediateField.subset_adjoin _ _ (by simp)
        · rw [Set.mem_singleton_iff] at hw
          rw [hw]
          exact add_mem (IntermediateField.subset_adjoin _ _ (by simp))
            (IntermediateField.algebraMap_mem _ c)
      · rw [IntermediateField.adjoin_le_iff]
        rintro w (hw | hw)
        · rw [hw]; exact IntermediateField.subset_adjoin _ _ (by simp)
        · rw [Set.mem_singleton_iff] at hw
          rw [hw]
          have h₁ : y + algebraMap K F c ∈ K⟮x, y + algebraMap K F c⟯ :=
            IntermediateField.subset_adjoin _ _ (by simp)
          simpa using sub_mem h₁ (IntermediateField.algebraMap_mem _ c)
    set xu := Units.mk0 x hx.ne_zero
    set yu := Units.mk0 (y + algebraMap K F c) hc
    refine ⟨Divisor.poles hF xu ⊔ Divisor.poles hF yu, fun P ↦ ?_, ?_⟩
    · rw [AlgebraicGeometry.WeilDivisor.coeff_sup, Divisor.coeff_poles, Divisor.coeff_poles]
      change (-P.ord x ⊔ 0) ⊔ (-P.ord (y + algebraMap K F c) ⊔ 0) = _
      rw [neg_ord_add_algebraMap_sup]
    · have := degree_sup_poles_of_isHomogeneous (K := K) hF (hG.linearSubst M)
        (fun b hb hGb ↦ exists_aeval_pderiv_linearSubst_ne_zero (by rw [hM]; exact one_ne_zero)
          hsm hb hGb) (x := xu) (y := yu) hx hgen' (by
            rw [aeval_linearSubst]
            change aeval (_ *ᵥ ![x, y + algebraMap K F c, 1]) G = 0
            rw [hv]; exact h)
      exact_mod_cast this
  -- One of `x`, `y` is transcendental; swap them if necessary.
  by_cases hx : Transcendental K x
  · exact key x y G hG hsm hx hgen h
  have hy : Transcendental K y := by
    by_contra hy
    obtain ⟨t, ht⟩ := hF.exists_transcendental
    have hxa : IsAlgebraic K x := by simpa [Transcendental] using hx
    have hya : IsAlgebraic K y := by simpa [Transcendental] using hy
    have := IntermediateField.isAlgebraic_adjoin (K := K) (S := {x, y}) (by
      rintro _ (rfl | rfl)
      exacts [hxa.isIntegral, hya.isIntegral])
    rw [hgen] at this
    exact ht ((IntermediateField.topEquiv.isAlgebraic).isAlgebraic t)
  set Q : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  have hQ : Q.det = -1 := by simp [Q, Matrix.det_fin_three]
  have hv : Q.map (algebraMap K F) *ᵥ ![y, x, 1] = ![x, y, 1] := by
    ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨E, hE, hdeg⟩ := key y x _ (hG.linearSubst Q)
    (fun b hb hGb ↦ exists_aeval_pderiv_linearSubst_ne_zero (by rw [hQ]; norm_num) hsm hb hGb)
    hy (by rw [Set.pair_comm]; exact hgen)
    (by rw [aeval_linearSubst, hv]; exact h)
  exact ⟨E, fun P ↦ by rw [hE, sup_comm], hdeg⟩

end TauCeti
