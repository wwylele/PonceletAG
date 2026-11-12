module

public import PonceletAG.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.FlatDegree
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation

/-! # The fibre relation for a double cover of curves

Let `f : X ⟶ Y` be a finite flat dominant morphism of degree two between curves over an
algebraically closed field `K`, and let `σ` be a nontrivial automorphism of `X` over `Y`. If `Y`
has genus zero, then the divisors `x + σ x` of the fibres of `f` are all linearly equivalent
(`Poncelet.add_sub_add_mem_principalSubgroup`).

The proof passes to the function fields: `K(X) / K(Y)` is a quadratic Galois extension with
nontrivial automorphism `σ`, and the fibre relation there is
`Poncelet.exists_principal_eq_add_smul_sub_add_smul`. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Order

universe u

namespace AlgebraicGeometry.Scheme

/-- An isomorphism of schemes is an isomorphism of specialization orders. -/
noncomputable def Iso.toOrderIso {X Y : Scheme.{u}} (e : X ≅ Y) : X ≃o Y where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' {x y} := by
    change e.hom y ⤳ e.hom x ↔ y ⤳ x
    refine ⟨fun h ↦ ?_, fun h ↦ h.map e.hom.continuous⟩
    simpa using h.map e.inv.continuous

/-- An isomorphism of schemes maps codimension-one points to codimension-one points. -/
noncomputable def Iso.codimensionOnePoint {X Y : Scheme.{u}} (e : X ≅ Y) :
    CodimensionOnePoint X → CodimensionOnePoint Y :=
  fun x ↦ ⟨e.hom x.1, (coheight_orderIso (Iso.toOrderIso e) x.1).trans x.2⟩

end AlgebraicGeometry.Scheme

namespace Poncelet

section DoubleCover

variable {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsDominant f]

/-- `K(X)` as a `K(Y)`-algebra, by pullback along `f`. -/
noncomputable abbrev functionFieldAlgebra : Algebra Y.functionField X.functionField :=
  f.functionFieldMap.hom.toAlgebra

theorem isScalarTower_functionField :
    letI := functionFieldAlgebra f
    IsScalarTower K Y.functionField X.functionField := sorry

theorem finrank_functionField [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2) :
    letI := functionFieldAlgebra f
    Module.finrank Y.functionField X.functionField = 2 := sorry

/-- The automorphism of `K(X)` over `K(Y)` induced by an automorphism of `X` over `Y`. -/
noncomputable def functionFieldAut (σ : X ≅ X) (hσf : σ.hom ≫ f = f) :
    letI := functionFieldAlgebra f
    X.functionField ≃ₐ[Y.functionField] X.functionField := sorry

theorem functionFieldAut_ne_one [X.IsSeparated] (σ : X ≅ X) (hσf : σ.hom ≫ f = f)
    (hσ : σ.hom ≠ 𝟙 X) :
    letI := functionFieldAlgebra f
    functionFieldAut f σ hσf ≠ 1 := sorry

theorem isGalois_functionField [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2)
    (h2K : (2 : K) ≠ 0) [X.IsSeparated] (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (hσ : σ.hom ≠ 𝟙 X) :
    letI := functionFieldAlgebra f
    IsGalois Y.functionField X.functionField := sorry

theorem toPlace_codimensionOnePoint
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (x : CodimensionOnePoint X) :
    letI := functionFieldAlgebra f
    haveI := isScalarTower_functionField (K := K) f
    X.toPlace (k := K) (Scheme.Iso.codimensionOnePoint σ x : X) =
      functionFieldAut f σ hσf • X.toPlace (k := K) (x : X) := sorry

/-- **The fibre relation for a double cover of curves.** -/
theorem add_sub_add_mem_principalSubgroup [IsAlgClosed K] [IsNoetherian X] [X.IsSeparated]
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2) (h2K : (2 : K) ≠ 0)
    (hex : ValuativeCriterion.Existence (X ↘ Spec (.of K))) (hdim : ∀ x : X, coheight x ≤ 1)
    (hF : IsFunctionField K Y.functionField) (hF' : IsFunctionField K X.functionField)
    (hg : genus K Y.functionField = 0)
    (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (hσ : σ.hom ≠ 𝟙 X) (x y : CodimensionOnePoint X) :
    WeilDivisor.ofPoint x + WeilDivisor.ofPoint (Scheme.Iso.codimensionOnePoint σ x) -
        (WeilDivisor.ofPoint y + WeilDivisor.ofPoint (Scheme.Iso.codimensionOnePoint σ y)) ∈
      (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup := by
  let _ := functionFieldAlgebra f
  have := isScalarTower_functionField (K := K) f
  have : FiniteDimensional Y.functionField X.functionField :=
    Module.finite_of_finrank_eq_succ (finrank_functionField f hdeg)
  have := isGalois_functionField f hdeg h2K σ hσf hσ
  obtain ⟨z, hz⟩ := exists_principal_eq_add_smul_sub_add_smul (finrank_functionField f hdeg)
    (functionFieldAut f σ hσf) (functionFieldAut_ne_one f σ hσf hσ) hF hF' hg
    (X.toPlace (k := K) (x : X)) (X.toPlace (k := K) (y : X))
  rw [WeilDivisor.OrderSystem.mem_principalSubgroup]
  refine ⟨Additive.ofMul z, (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim).injective ?_⟩
  rw [SchemeWeilDivisor.equivFunctionFieldDivisor_principalDivisor hex hdim hF',
    Divisor.principalDivisor_eq, toMul_ofMul, hz, map_sub, map_add, map_add,
    SchemeWeilDivisor.equivFunctionFieldDivisor_ofPoint,
    SchemeWeilDivisor.equivFunctionFieldDivisor_ofPoint,
    SchemeWeilDivisor.equivFunctionFieldDivisor_ofPoint,
    SchemeWeilDivisor.equivFunctionFieldDivisor_ofPoint, toPlace_codimensionOnePoint f σ hσf,
    toPlace_codimensionOnePoint f σ hσf]

end DoubleCover

end Poncelet
