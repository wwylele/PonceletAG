module

public import PonceletAG.AlgebraicGeometry.CodimensionOnePoint
public import PonceletAG.FunctionField.QuadraticExtension
public import PonceletAG.AlgebraicGeometry.DivisorPullback
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation

/-! # The fibre relation for a double cover of curves

Let `f : X ⟶ Y` be a finite flat dominant morphism of degree two between curves over an
algebraically closed field `K`, and let `σ` be a nontrivial automorphism of `X` over `Y`. If `Y`
has genus zero, then the divisors `x + σ x` of the fibres of `f` are all linearly equivalent
(`Poncelet.add_sub_add_mem_principalSubgroup`).

The proof is the geometric one: `x + σ x` is the pullback of the point below `x`
(`Poncelet.pullbackDivisor_ofPoint_pointBelow_eq`), any two points of `Y` are linearly equivalent,
and pulling back preserves principal divisors (`PonceletAG.AlgebraicGeometry.DivisorPullback`).
Function fields enter only in the fibre computation: `K(X) / K(Y)` is a quadratic Galois extension
with nontrivial automorphism induced by `σ`, so the conorm of a place is `Q + σ Q`
(`Poncelet.conorm_restrict_eq`). -/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Order

universe u


namespace Poncelet

section DoubleCover

variable {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec ↧K)] [Y.Over (Spec ↧K)]
  [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [f.IsOver (Spec ↧K)] [IsDominant f]

theorem finrank_functionField [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2) :
    letI := functionFieldAlgebra f
    Module.finrank Y.functionField X.functionField = 2 := by
  let _ := functionFieldAlgebra f
  have h := f.finrank_eq_finrank_fieldRange_functionFieldMap (genericPoint Y)
  rw [hdeg] at h
  rw [h]
  exact Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
    (RingEquiv.refl _) (RingHom.ext fun _ ↦ rfl)

/-- The function field of a double cover is finite over the function field of its base. -/
theorem finiteDimensional_functionField [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2) :
    letI := functionFieldAlgebra f
    FiniteDimensional Y.functionField X.functionField :=
  letI := functionFieldAlgebra f
  Module.finite_of_finrank_eq_succ (finrank_functionField f hdeg)

theorem functionFieldMap_congr {Z : Scheme.{u}} [IsIntegral Z] {g h : X ⟶ Z} [IsDominant g]
    [IsDominant h] (e : g = h) : g.functionFieldMap = h.functionFieldMap := by
  subst e; rfl

theorem functionFieldMap_hom_inv (σ : X ≅ X) (a : X.functionField) :
    σ.hom.functionFieldMap (σ.inv.functionFieldMap a) = a := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
    functionFieldMap_congr σ.hom_inv_id, Scheme.Hom.functionFieldMap_id]
  rfl

theorem functionFieldMap_inv_hom (σ : X ≅ X) (a : X.functionField) :
    σ.inv.functionFieldMap (σ.hom.functionFieldMap a) = a := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
    functionFieldMap_congr σ.inv_hom_id, Scheme.Hom.functionFieldMap_id]
  rfl

/-- The inclusion of stalks into function fields intertwines the stalk map of a dominant morphism
with its pullback of rational functions. -/
theorem algebraMap_stalkMap {Z : Scheme.{u}} [IsIntegral Z] (g : X ⟶ Z) [IsDominant g] (x : X)
    (a : Z.presheaf.stalk (g x)) :
    algebraMap (X.presheaf.stalk x) X.functionField (g.stalkMap x a) =
      g.functionFieldMap (algebraMap (Z.presheaf.stalk (g x)) Z.functionField a) := by
  obtain ⟨U, hU, t, rfl⟩ := Z.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty (g ⁻¹ᵁ U) := ⟨⟨x, hU⟩⟩
  have h := congr(($(Scheme.Hom.germToFunctionField_functionFieldMap g U)).hom t)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  rw [Scheme.Hom.germ_stalkMap_apply,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := g ⁻¹ᵁ U) hU,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := Z) hU, h]

/-- The automorphism of `K(X)` over `K(Y)` induced by an automorphism `σ` of `X` over `Y`: the
pullback of rational functions along `σ⁻¹`, so that a function regular at `x` goes to a function
regular at `σ x`. -/
noncomputable def functionFieldAut (σ : X ≅ X) (hσf : σ.hom ≫ f = f) :
    letI := functionFieldAlgebra f
    X.functionField ≃ₐ[Y.functionField] X.functionField :=
  letI := functionFieldAlgebra f
  AlgEquiv.ofCommutes
    { toFun := σ.inv.functionFieldMap.hom
      invFun := σ.hom.functionFieldMap.hom
      left_inv := functionFieldMap_hom_inv σ
      right_inv := functionFieldMap_inv_hom σ
      map_mul' := map_mul _
      map_add' := map_add _ }
    fun r ↦ by
      have h : σ.inv ≫ f = f := by
        calc σ.inv ≫ f = σ.inv ≫ σ.hom ≫ f := by rw [hσf]
          _ = f := Iso.inv_hom_id_assoc _ _
      change σ.inv.functionFieldMap (f.functionFieldMap r) = f.functionFieldMap r
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
        functionFieldMap_congr h]

private theorem functionFieldAut_symm_apply (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (a : X.functionField)
    : letI := functionFieldAlgebra f
    (functionFieldAut f σ hσf).symm a = σ.hom.functionFieldMap a := rfl

theorem functionFieldAut_ne_one [IsSeparated (X ↘ Spec ↧K)] (σ : X ≅ X)
    (hσf : σ.hom ≫ f = f) (hσ : σ.hom ≠ 𝟙 X) :
    letI := functionFieldAlgebra f
    functionFieldAut f σ hσf ≠ 1 := by
  let _ := functionFieldAlgebra f
  intro h
  apply hσ
  have hinv : σ.inv ≫ f = f := by
    calc σ.inv ≫ f = σ.inv ≫ σ.hom ≫ f := by rw [hσf]
      _ = f := Iso.inv_hom_id_assoc _ _
  have : σ.inv.IsOver (Spec ↧K) :=
    ⟨by rw [← comp_over f (Spec ↧K), reassoc_of% hinv]⟩
  have h1 : σ.inv.functionFieldMap = Scheme.Hom.functionFieldMap (𝟙 X) := by
    rw [Scheme.Hom.functionFieldMap_id]
    ext a
    exact congr($h a)
  have h2 : σ.inv = 𝟙 X := Scheme.Hom.ext_of_functionFieldMap_eq (Spec ↧K) h1
  calc σ.hom = σ.hom ≫ σ.inv := by rw [h2, Category.comp_id]
    _ = 𝟙 X := σ.hom_inv_id

theorem isGalois_functionField [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2)
    [IsSeparated (X ↘ Spec ↧K)] (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (hσ : σ.hom ≠ 𝟙 X) :
    letI := functionFieldAlgebra f
    IsGalois Y.functionField X.functionField :=
  letI := functionFieldAlgebra f
  have : Algebra.IsQuadraticExtension Y.functionField X.functionField :=
    { finrank_eq_two' := finrank_functionField f hdeg }
  Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one _ _
    (functionFieldAut_ne_one (K := K) f σ hσf hσ)

theorem toPlace_codimensionOnePoint
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (x : CodimensionOnePoint X) :
    letI := functionFieldAlgebra f
    X.toPlace (k := K) (Scheme.Iso.codimensionOnePoint σ x : X) =
      functionFieldAut f σ hσf • X.toPlace (k := K) (x : X) := by
  let _ := functionFieldAlgebra f
  refine Place.integers_injective (SetLike.ext fun g ↦ ?_)
  rw [Place.mem_integers_smul_iff, Scheme.mem_toPlace_integers_iff_exists_stalk,
    Scheme.mem_toPlace_integers_iff_exists_stalk, functionFieldAut_symm_apply]
  change (∃ a : X.presheaf.stalk (σ.hom x), _ = g) ↔ _
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨σ.hom.stalkMap x a, algebraMap_stalkMap σ.hom x a⟩
  · rintro ⟨b, hb⟩
    refine ⟨inv (σ.hom.stalkMap x) b, σ.hom.functionFieldMap.hom.injective ?_⟩
    have h := algebraMap_stalkMap σ.hom (x : X) (inv (σ.hom.stalkMap (x : X)) b)
    rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply, hb] at h
    exact h.symm

end DoubleCover

/-! ### The fibre relation -/

section Fibre

variable {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec ↧K)] [Y.Over (Spec ↧K)]
  [X.IsCurveOver K] [Y.IsCurveOver K]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
  [∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))]
  (f : X ⟶ Y) [f.IsOver (Spec ↧K)] [IsDominant f] [IsFinite f] [Flat f]
  (hdeg : ∀ y, f.finrank y = 2)

/-- **The fibre of a double cover through `x` is `x + σ x`**: the pullback of the point below `x`
is `x + σ x`, whether `x ≠ σ x` are the two points of the fibre or `x = σ x` is a branch point. -/
theorem pullbackDivisor_ofPoint_pointBelow_eq [IsAlgClosed K] (σ : X ≅ X) (hσf : σ.hom ≫ f = f)
    (hσ : σ.hom ≠ 𝟙 X) (x : CodimensionOnePoint X) :
    pullbackDivisor K f (finiteDimensional_functionField f hdeg)
        (WeilDivisor.ofPoint (pointBelow K f (finiteDimensional_functionField f hdeg) x)) =
      WeilDivisor.ofPoint x + WeilDivisor.ofPoint (Scheme.Iso.codimensionOnePoint σ x) := by
  let _ := functionFieldAlgebra f
  have := finiteDimensional_functionField f hdeg
  have := isGalois_functionField (K := K) f hdeg σ hσf hσ
  rw [pullbackDivisor_ofPoint_pointBelow, curvePointEquiv_apply,
    conorm_restrict_eq (finrank_functionField f hdeg) (functionFieldAut f σ hσf)
      (functionFieldAut_ne_one (K := K) f σ hσf hσ) (Scheme.IsCurveOver.isFunctionField (X := Y))
      (Scheme.IsCurveOver.isFunctionField (X := X)),
    ← toPlace_codimensionOnePoint f σ hσf, map_add, ← curvePointEquiv_apply,
    ← curvePointEquiv_apply, curveDivisorEquiv_symm_ofPoint, curveDivisorEquiv_symm_ofPoint,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

include hdeg in
/-- **The fibre relation for a double cover of curves.** If the base has genus zero, the fibres
`x + σ x` are all linearly equivalent: they are the pullbacks of the points below, and any two
points of the base are linearly equivalent. -/
theorem add_sub_add_mem_principalSubgroup [IsAlgClosed K] [IsNoetherian X]
    (hg : genus K Y.functionField = 0) (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (hσ : σ.hom ≠ 𝟙 X)
    (x y : CodimensionOnePoint X) :
    WeilDivisor.ofPoint x + WeilDivisor.ofPoint (Scheme.Iso.codimensionOnePoint σ x) -
        (WeilDivisor.ofPoint y + WeilDivisor.ofPoint (Scheme.Iso.codimensionOnePoint σ y)) ∈
      (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup := by
  have := Scheme.IsCurveOver.isNoetherian K Y
  rw [← pullbackDivisor_ofPoint_pointBelow_eq (K := K) f hdeg σ hσf hσ x,
    ← pullbackDivisor_ofPoint_pointBelow_eq (K := K) f hdeg σ hσf hσ y, ← map_sub]
  exact pullbackDivisor_mem_principalSubgroup K f _
    (ofPoint_sub_ofPoint_mem_principalSubgroup K Y hg _ _)

end Fibre

end Poncelet
