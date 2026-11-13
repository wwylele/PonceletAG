module

public import PonceletAG.SquareRoot
public import PonceletAG.GenusOne
public import PonceletAG.Fibre
public import PonceletAG.Conic

/-! # The genus of `K(S)`

`K(S)` is a quadratic extension of the function field `K(A)` of the conic `A`, containing a square
root of `-D/x_k²` (`exists_sq_eq_neg_chartFunction_dualPoly`). In the affine coordinates
`x = x_i / x_k`, `y = x_j / x_k` of the chart `D₊(x k)`, the conic is `A(x, y, 1) = 0` and
`-D/x_k² = -D(x, y, 1)`. So `TauCeti.genus_eq_one_of_sq_eq'` computes the genus of `K(S)`, given
that `D = 0` meets `A` transversally (`genus_functionField_S`). -/

@[expose] public section

universe u

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits
open scoped IntermediateField

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

namespace QuadraticForm

variable (Q : QuadraticForm K M) [IsIntegral Q.scheme] (k : Fin (Module.finrank K M))
  [Nonempty (Spec (.of (Q.chartRing (X k))))]

/-- Rational functions of the chart are `K`-linear. -/
theorem chartFunction_algebraMap (c : K) :
    Q.chartFunction k (algebraMap K _ c) = algebraMap K Q.scheme.functionField c := by
  have hj : Q.chartι (X k) (isHomogeneous_X K k) ≫ (Q.scheme ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Q.chartRing (X k)))) := by
    rw [Category.assoc]
    exact Q.chartIsoSpec_inv_ι_toSpecK (X k) _
  exact Scheme.Hom.toFunctionField_algebraMap _ hj c

/-- The coordinate `x i / x k` as a rational function on the conic. -/
noncomputable abbrev coordFunction (i : Fin (Module.finrank K M)) : Q.scheme.functionField :=
  Q.chartFunction k (Ideal.Quotient.mk _ (X i))

/-- The rational function of `f / x kᵈ` is `f` evaluated at the coordinates. -/
theorem chartFunction_mk (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    Q.chartFunction k (Ideal.Quotient.mk _ f) = aeval (Q.coordFunction k) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← Q.chartFunction_algebraMap k a]
    rfl
  | add p q hp hq =>
    rw [map_add, RingHom.map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, RingHom.map_mul, hp, map_mul, aeval_X]

theorem coordFunction_self : Q.coordFunction k k = 1 := by
  rw [coordFunction, Q.chartRing_mk_p, RingHom.map_one]

end QuadraticForm

/-! ### Reordering the coordinates -/

/-- The reordering of the coordinates putting `k` last. -/
noncomputable def chartPerm (hM : Module.finrank K M = 3) (k : Fin (Module.finrank K M)) :
    Fin (Module.finrank K M) ≃ Fin 3 :=
  (finCongr hM).trans (Equiv.swap (finCongr hM k) 2)

omit [FiniteDimensional K M] in
theorem chartPerm_self (hM : Module.finrank K M = 3) (k : Fin (Module.finrank K M)) :
    chartPerm (K := K) (M := M) hM k k = 2 := by
  simp [chartPerm]

section Coordinates

variable (Q : QuadraticForm K M) [IsIntegral Q.scheme] (hM : Module.finrank K M = 3)
  (k : Fin (Module.finrank K M)) [Nonempty (Spec (.of (Q.chartRing (X k))))]

/-- The affine coordinates `(x, y)` of the chart `D₊(x k)`, with `1` in the last place. -/
noncomputable abbrev QuadraticForm.chartCoords : Fin 3 → Q.scheme.functionField :=
  ![Q.coordFunction k ((chartPerm hM k).symm 0), Q.coordFunction k ((chartPerm hM k).symm 1), 1]

theorem QuadraticForm.chartCoords_comp :
    Q.chartCoords hM k ∘ chartPerm hM k = Q.coordFunction k := by
  funext i
  simp only [Function.comp_apply, QuadraticForm.chartCoords]
  have h := (chartPerm hM k).symm_apply_apply i
  generalize hj : chartPerm hM k i = j at h
  fin_cases j
  · simp [← h]
  · simp [← h]
  · have : i = k := (chartPerm hM k).injective (by rw [hj, chartPerm_self]; rfl)
    subst this
    simp [Q.coordFunction_self]

/-- Evaluating a reordered polynomial at the affine coordinates gives its rational function. -/
theorem QuadraticForm.aeval_chartCoords_rename (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    aeval (Q.chartCoords hM k) (rename (chartPerm hM k) f) =
      Q.chartFunction k (Ideal.Quotient.mk _ f) := by
  rw [aeval_rename, Q.chartCoords_comp hM k, Q.chartFunction_mk]

/-- The conic in the reordered coordinates vanishes at the affine coordinates. -/
theorem QuadraticForm.aeval_chartCoords_eqn :
    aeval (Q.chartCoords hM k) (rename (chartPerm hM k) Q.eqn) = 0 := by
  rw [Q.aeval_chartCoords_rename]
  have : Ideal.Quotient.mk (Ideal.span {Q.eqn, X k - 1}) Q.eqn = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [this, map_zero]

/-- The two affine coordinates generate the function field. -/
theorem QuadraticForm.adjoin_chartCoords :
    K⟮Q.chartCoords hM k 0, Q.chartCoords hM k 1⟯ = ⊤ := by
  set L := K⟮Q.chartCoords hM k 0, Q.chartCoords hM k 1⟯
  set j := Q.chartι (X k) (isHomogeneous_X K k)
  -- Every chart function lies in `L`.
  have hcoord (i : Fin 3) : Q.chartCoords hM k i ∈ L := by
    fin_cases i
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact one_mem L
  have hchart (r : Q.chartRing (X k)) : Q.chartFunction k r ∈ L := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [Q.chartFunction_mk, ← Q.chartCoords_comp hM k]
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact L.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hcoord _)
  -- `K(A)` is the fraction field of the sections over the chart.
  have hU : IsAffineOpen (j ''ᵁ ⊤) := by
    rw [Scheme.Hom.image_top_eq_opensRange]; exact isAffineOpen_opensRange j
  have := functionField_isFractionRing_of_isAffineOpen (X := Q.scheme) (j ''ᵁ ⊤) hU
  have hsec (a : Γ(Q.scheme, j ''ᵁ ⊤)) : algebraMap _ Q.scheme.functionField a ∈ L := by
    have h := hchart ((Scheme.ΓSpecIso _).hom ((j.appIso ⊤).hom a))
    change Q.scheme.germToFunctionField (j ''ᵁ ⊤) ((j.appIso ⊤).inv ((Scheme.ΓSpecIso _).inv
      ((Scheme.ΓSpecIso _).hom ((j.appIso ⊤).hom a)))) ∈ L at h
    rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at h
    exact h
  rw [eq_top_iff]
  intro f _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(Q.scheme, j ''ᵁ ⊤)) f
  exact div_mem (hsec a) (hsec b)

end Coordinates

/-- The reordered conic is nonsingular. -/
theorem exists_aeval_pderiv_rename_eqn_ne_zero (Q : QuadraticForm K M)
    (hQ : Q.polarBilin.Nondegenerate)
    (e : Fin (Module.finrank K M) ≃ Fin 3) {L : Type*} [Field L] [Algebra K L] (b : Fin 3 → L)
    (hb : b ≠ 0) : ∃ j, aeval b (pderiv j (rename e Q.eqn)) ≠ 0 := by
  obtain ⟨k, hk⟩ := Q.exists_aeval_pderiv_eqn_ne_zero hQ (b ∘ e) (fun h ↦ hb (by
    funext j
    simpa using congrFun h (e.symm j)))
  refine ⟨e k, ?_⟩
  rwa [pderiv_rename e.injective, aeval_rename]

/-! ### The genus of `K(S)` -/

namespace Poncelet

/-- `S` lies over `Spec K`. -/
noncomputable instance : (S A B C).Over (Spec (.of K)) := ⟨sToA A B C ≫ A.toSpecK⟩

instance : (sToA A B C).IsOver (Spec (.of K)) := ⟨rfl⟩

/-- **`K(S)` has genus one**, given that the dual conic `D = 0` meets `A` transversally: in every
chart `D₊(x k)`, `D/x_k²` is nonzero and, at every place, `D` vanishes to order at most one. -/
theorem genus_functionField_S [IsAlgClosed K] [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hA : A.polarBilin.Nondegenerate) (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate)
    [IsIntegral A.scheme] [IsIntegral (S A B C)] [Surjective (sToA A B C)] [IsFinite (sToA A B C)]
    [Flat (sToA A B C)] (hfr : ∀ y, (sToA A B C).finrank y = 2)
    (hu : ∀ (k : Fin (Module.finrank K M)) [Nonempty (Spec (.of (A.chartRing (X k))))],
      A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM)) ≠ 0)
    (hloc : ∀ (k : Fin (Module.finrank K M)) [Nonempty (Spec (.of (A.chartRing (X k))))]
      (P : TauCeti.Place K A.scheme.functionField),
      P.ord (A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM))) +
        2 * ((-P.ord (A.chartCoords hM k 0) ⊔ 0) ⊔ (-P.ord (A.chartCoords hM k 1) ⊔ 0)) ≤ 1) :
    TauCeti.genus K (S A B C).functionField = 1 := by
  obtain ⟨k, hne, z, hz⟩ := exists_sq_eq_neg_chartFunction_dualPoly A B C hM hB hC
  let _ := functionFieldAlgebra (sToA A B C)
  have := isScalarTower_functionField (K := K) (sToA A B C)
  have hfin := finrank_functionField (sToA A B C) hfr
  have hF := A.isFunctionField_functionField hM hA
  set σ := chartPerm (K := K) (M := M) hM k
  have hev (f : MvPolynomial (Fin (Module.finrank K M)) K) :
      aeval ![A.chartCoords hM k 0, A.chartCoords hM k 1, 1] (rename σ f) =
        A.chartFunction k (Ideal.Quotient.mk _ f) := by
    exact A.aeval_chartCoords_rename hM k f
  have hD : (dualPoly B C hM).IsHomogeneous 2 := dualPoly_isHomogeneous B C hM
  refine TauCeti.genus_eq_one_of_sq_eq' hF (NeZero.ne 2) (G := rename σ A.eqn)
    (D := rename σ (-dualPoly B C hM)) (A.eqn_isHomogeneous.rename_isHomogeneous)
    (fun b hb _ ↦ exists_aeval_pderiv_rename_eqn_ne_zero A hA σ b hb)
    (hD.neg.rename_isHomogeneous) (A.adjoin_chartCoords hM k) ?_ hfin (z := z) ?_ ?_ ?_
  · rw [hev]
    have : Ideal.Quotient.mk (Ideal.span {A.eqn, X k - 1}) A.eqn = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [this, RingHom.map_zero]
  · rw [hev, map_neg, RingHom.map_neg]
    exact hz
  · rw [hev, map_neg, RingHom.map_neg, neg_ne_zero]
    exact hu k
  · intro P
    rw [hev, map_neg, RingHom.map_neg, TauCeti.Place.ord_neg]
    exact hloc k P

end Poncelet
