module

public import PonceletAG.Scheme.SquareRoot
public import PonceletAG.FunctionField.GenusOne
public import PonceletAG.AlgebraicGeometry.DoubleCover
public import PonceletAG.Scheme.Conic.PlaneCurve
public import PonceletAG.Scheme.Conic.FunctionField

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

/-! ### The genus of `K(S)` -/

namespace Poncelet

/-- `S` lies over `Spec K`. -/
noncomputable instance : (S A B C).Over (Spec ↧K) := ⟨sToA A B C ≫ A.toSpecK⟩

instance : (sToA A B C).IsOver (Spec ↧K) := ⟨rfl⟩

/-- **`K(S)` has genus one**, given that the dual conic `D = 0` meets `A` transversally: in every
chart `D₊(x k)`, `D/x_k²` is nonzero and, at every place, `D` vanishes to order at most one. -/
theorem genus_functionField_S [IsAlgClosed K] (hM : Module.finrank K M = 3)
    [NeZero (2 : K)] (hA : A.Nondegenerate) (hB : B.Nondegenerate) (hC : C.Nondegenerate)
    [IsIntegral A.scheme] [IsIntegral (S A B C)] [Surjective (sToA A B C)] [IsFinite (sToA A B C)]
    [Flat (sToA A B C)] (hfr : ∀ y, (sToA A B C).finrank y = 2)
    (hu : ∀ (k : Fin (Module.finrank K M)) [Nonempty (Spec ↧(A.chartRing (X k)))],
      A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM)) ≠ 0)
    (hloc : ∀ (k : Fin (Module.finrank K M)) [Nonempty (Spec ↧(A.chartRing (X k)))]
      (P : TauCeti.Place K A.scheme.functionField),
      P.ord (A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM))) +
        2 * ((-P.ord (A.chartCoords hM k 0) ⊔ 0) ⊔ (-P.ord (A.chartCoords hM k 1) ⊔ 0)) ≤ 1) :
    TauCeti.genus K (S A B C).functionField = 1 := by
  obtain ⟨k, hne, z, hz⟩ := exists_sq_eq_neg_chartFunction_dualPoly A B C hM hB hC
  let _ := functionFieldAlgebra (sToA A B C)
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
    (fun b hb _ ↦ A.exists_aeval_pderiv_rename_eqn_ne_zero hA σ b hb)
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
