module

public import PonceletAG.AlgebraicGeometry.AppLE
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import PonceletAG.FunctionField.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-! # Pulling back divisors along a dominant morphism of curves

For a curve `X` over `K` whose local rings at codimension-one points are discrete valuation rings,
the codimension-one points of `X` are the places of `K(X)`, and Weil divisors on `X` are divisors
of `K(X)` (`Poncelet.curveDivisorEquiv`). Through this dictionary:

* a dominant morphism `f : X ⟶ Y` of such curves, with `K(X)` finite over `K(Y)`, pulls Weil
  divisors on `Y` back to Weil divisors on `X` (`Poncelet.pullbackDivisor`), as the conorm of
  divisors of function fields. It takes principal divisors to principal divisors
  (`Poncelet.pullbackDivisor_principalDivisor`);
* each codimension-one point `x` of `X` lies over the codimension-one point `pointBelow f x` of `Y`
  whose place is the restriction of the place of `x`;
* on a curve of genus zero over an algebraically closed field, any two points are linearly
  equivalent (`Poncelet.ofPoint_sub_ofPoint_mem_principalSubgroup`). -/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Order

universe u

namespace Poncelet

/-! ### The function-field extension of a dominant morphism -/

section FunctionFieldAlgebra

variable {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec ↧K)] [Y.Over (Spec ↧K)]
  [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [f.IsOver (Spec ↧K)] [IsDominant f]

/-- `K(X)` as a `K(Y)`-algebra, by pullback along `f`. -/
noncomputable abbrev functionFieldAlgebra : Algebra Y.functionField X.functionField :=
  f.functionFieldMap.hom.toAlgebra

instance isScalarTower_functionField :
    letI := functionFieldAlgebra f
    IsScalarTower K Y.functionField X.functionField := by
  let _ := functionFieldAlgebra f
  have : Nonempty (f ⁻¹ᵁ (⊤ : Y.Opens)) := ⟨⟨Classical.choice inferInstance, trivial⟩⟩
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  change Scheme.baseRingToFunctionField K X c =
    f.functionFieldMap (Scheme.baseRingToFunctionField K Y c)
  rw [Scheme.baseRingToFunctionField_eq_comp_appLE K Y ⊤,
    Scheme.baseRingToFunctionField_eq_comp_appLE K X (f ⁻¹ᵁ ⊤)]
  simp only [RingHom.comp_apply]
  rw [← CommRingCat.comp_apply (Y.germToFunctionField ⊤),
    Scheme.Hom.germToFunctionField_functionFieldMap, CommRingCat.comp_apply,
    Scheme.Hom.app_eq_appLE, CommRingCat.comp_apply ((Scheme.ΓSpecIso _).inv),
    CommRingCat.comp_apply (f.appLE _ _ _)]
  have h := f.appLE_appLE' (Y ↘ Spec ↧K) (U := ⊤) (V := ⊤) (W := f ⁻¹ᵁ ⊤) le_top le_rfl
    ((Scheme.ΓSpecIso ↧K).inv c)
  rw [Scheme.Hom.appLE_of_eq (comp_over f (Spec ↧K)) _ le_top] at h
  exact congrArg (X.germToFunctionField (f ⁻¹ᵁ ⊤)).hom h.symm

end FunctionFieldAlgebra

/-! ### Divisors on a curve -/

section Curve

variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec ↧K)] [X.IsCurveOver K]

include K in
/-- A curve is separated. -/
theorem isSeparated_of_isCurveOver : X.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from (X ↘ Spec ↧K)]; infer_instance⟩

variable [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

/-- The codimension-one points of a curve with discrete valuation rings as local rings are the
places of its function field. -/
noncomputable def curvePointEquiv : CodimensionOnePoint X ≃ Place K X.functionField :=
  have := isSeparated_of_isCurveOver K X
  CodimensionOnePoint.equivPlace (Scheme.IsCurveOver.valuativeCriterion_existence K X)
    (Scheme.IsCurveOver.coheight_le_one (k := K))

theorem curvePointEquiv_apply (x : CodimensionOnePoint X) :
    curvePointEquiv K X x = X.toPlace (k := K) (x : X) := by
  have := isSeparated_of_isCurveOver K X
  dsimp only [curvePointEquiv]
  exact CodimensionOnePoint.equivPlace_apply _ _ x

/-- Weil divisors on a curve with discrete valuation rings as local rings are the divisors of its
function field. -/
noncomputable def curveDivisorEquiv : SchemeWeilDivisor X ≃+ Divisor K X.functionField :=
  have := isSeparated_of_isCurveOver K X
  SchemeWeilDivisor.equivFunctionFieldDivisor (Scheme.IsCurveOver.valuativeCriterion_existence K X)
    (Scheme.IsCurveOver.coheight_le_one (k := K))

theorem curveDivisorEquiv_ofPoint (x : CodimensionOnePoint X) :
    curveDivisorEquiv K X (WeilDivisor.ofPoint x) =
      WeilDivisor.ofPoint (curvePointEquiv K X x) := by
  have := isSeparated_of_isCurveOver K X
  rw [curvePointEquiv_apply]
  dsimp only [curveDivisorEquiv]
  exact SchemeWeilDivisor.equivFunctionFieldDivisor_ofPoint _ _ x

theorem coeff_curveDivisorEquiv (D : SchemeWeilDivisor X) (x : CodimensionOnePoint X) :
    WeilDivisor.coeff (curveDivisorEquiv K X D) (curvePointEquiv K X x) =
      WeilDivisor.coeff D x := by
  have := isSeparated_of_isCurveOver K X
  rw [curvePointEquiv_apply]
  dsimp only [curveDivisorEquiv]
  exact SchemeWeilDivisor.coeff_equivFunctionFieldDivisor_toPlace _ _ D x

theorem degree_curveDivisorEquiv (D : SchemeWeilDivisor X) :
    Divisor.degree (curveDivisorEquiv K X D) =
      SchemeWeilDivisor.relativeDegree (X ↘ Spec ↧K) D := by
  have := isSeparated_of_isCurveOver K X
  dsimp only [curveDivisorEquiv]
  exact SchemeWeilDivisor.degree_equivFunctionFieldDivisor _ _ D

theorem curveDivisorEquiv_symm_ofPoint (P : Place K X.functionField) :
    (curveDivisorEquiv K X).symm (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint ((curvePointEquiv K X).symm P) := by
  apply (curveDivisorEquiv K X).injective
  rw [AddEquiv.apply_symm_apply, curveDivisorEquiv_ofPoint, Equiv.apply_symm_apply]

variable [IsNoetherian X]

theorem curveDivisorEquiv_principalDivisor (z : X.functionFieldˣ) :
    curveDivisorEquiv K X
        ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul z)) =
      Divisor.principal (Scheme.IsCurveOver.isFunctionField (k := K) (X := X)) z := by
  have := isSeparated_of_isCurveOver K X
  dsimp only [curveDivisorEquiv]
  exact SchemeWeilDivisor.equivFunctionFieldDivisor_principal _ _ _ z

theorem curveDivisorEquiv_symm_principal (z : X.functionFieldˣ) :
    (curveDivisorEquiv K X).symm
        (Divisor.principal (Scheme.IsCurveOver.isFunctionField (k := K) (X := X)) z) =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul z) := by
  apply (curveDivisorEquiv K X).injective
  rw [AddEquiv.apply_symm_apply, curveDivisorEquiv_principalDivisor]

/-- **On a curve of genus zero, any two points are linearly equivalent.** Over an algebraically
closed field every place has degree one, so `P - Q` has degree zero, and by Riemann's inequality
`ℓ(P - Q) ≥ 1`, so it is principal. -/
theorem ofPoint_sub_ofPoint_mem_principalSubgroup [IsAlgClosed K]
    (hg : genus K X.functionField = 0) (p q : CodimensionOnePoint X) :
    WeilDivisor.ofPoint p - WeilDivisor.ofPoint q ∈
      (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup := by
  have hF := Scheme.IsCurveOver.isFunctionField (k := K) (X := X)
  set P := curvePointEquiv K X p
  set Q := curvePointEquiv K X q
  have hdeg : Divisor.degree (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) = 0 := by
    rw [map_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P := P) hF,
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P := Q) hF, sub_self]
  obtain ⟨z, hz⟩ := (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hdeg).mp (by
    have := Divisor.degree_add_one_sub_genus_le_dim hF
      (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q)
    rw [hdeg, hg] at this
    have h1 : (1 : ℤ) ≤ Divisor.dim (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) := by
      simpa using this
    exact_mod_cast h1)
  rw [WeilDivisor.OrderSystem.mem_principalSubgroup]
  refine ⟨Additive.ofMul z, ?_⟩
  rw [← curveDivisorEquiv_symm_principal K X z, hz, map_sub, curveDivisorEquiv_symm_ofPoint,
    curveDivisorEquiv_symm_ofPoint, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end Curve

/-! ### Pulling back divisors -/

section Pullback

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [X.Over (Spec ↧K)] [Y.Over (Spec ↧K)]
  [X.IsCurveOver K] [Y.IsCurveOver K]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
  [∀ y : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (y : Y))]
  (f : X ⟶ Y) [f.IsOver (Spec ↧K)] [IsDominant f]
  (hfin : letI := functionFieldAlgebra f; FiniteDimensional Y.functionField X.functionField)

/-- **The pullback of Weil divisors** along a dominant morphism of curves with finite
function-field extension: the conorm of divisors of function fields, read through the
point–place dictionary on both curves. -/
noncomputable def pullbackDivisor : SchemeWeilDivisor Y →+ SchemeWeilDivisor X :=
  letI := functionFieldAlgebra f
  haveI := hfin
  (curveDivisorEquiv K X).symm.toAddMonoidHom.comp
    ((Divisor.conorm K X.functionField).comp (curveDivisorEquiv K Y).toAddMonoidHom)

/-- The codimension-one point of `Y` below a codimension-one point `x` of `X`: the point whose
place is the restriction of the place of `x` to `K(Y)`. (It is the image of `x` under `f`.) -/
noncomputable def pointBelow (x : CodimensionOnePoint X) : CodimensionOnePoint Y :=
  letI := functionFieldAlgebra f
  haveI := hfin
  (curvePointEquiv K Y).symm ((curvePointEquiv K X x).restrict K Y.functionField)

theorem curvePointEquiv_pointBelow (x : CodimensionOnePoint X) :
    letI := functionFieldAlgebra f
    haveI := hfin
    curvePointEquiv K Y (pointBelow K f hfin x) =
      (curvePointEquiv K X x).restrict K Y.functionField := by
  rw [pointBelow, Equiv.apply_symm_apply]

/-- The pullback of a point is the conorm of its place. -/
theorem pullbackDivisor_ofPoint_pointBelow (x : CodimensionOnePoint X) :
    letI := functionFieldAlgebra f
    haveI := hfin
    pullbackDivisor K f hfin (WeilDivisor.ofPoint (pointBelow K f hfin x)) =
      (curveDivisorEquiv K X).symm (Divisor.conorm K X.functionField
        (WeilDivisor.ofPoint ((curvePointEquiv K X x).restrict K Y.functionField))) := by
  let _ := functionFieldAlgebra f
  have := hfin
  change (curveDivisorEquiv K X).symm (Divisor.conorm K X.functionField
    (curveDivisorEquiv K Y (WeilDivisor.ofPoint (pointBelow K f hfin x)))) = _
  rw [curveDivisorEquiv_ofPoint, curvePointEquiv_pointBelow]

variable [IsNoetherian X] [IsNoetherian Y]

/-- **Pulling back a principal divisor gives a principal divisor**: the divisor of `g` pulls back to
the divisor of `g ∘ f`. -/
theorem pullbackDivisor_principalDivisor (g : Y.functionFieldˣ) :
    pullbackDivisor K f hfin
        ((WeilDivisor.OrderSystem.ofScheme Y).principalDivisor (Additive.ofMul g)) =
      (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
        (Additive.ofMul (Units.map (f.functionFieldMap.hom : Y.functionField →* X.functionField) g))
    := by
  let _ := functionFieldAlgebra f
  have := hfin
  change (curveDivisorEquiv K X).symm (Divisor.conorm K X.functionField
    (curveDivisorEquiv K Y _)) = _
  rw [curveDivisorEquiv_principalDivisor, Divisor.conorm_principal _ _
    (Scheme.IsCurveOver.isFunctionField (k := K) (X := Y))
    (Scheme.IsCurveOver.isFunctionField (k := K) (X := X)),
    curveDivisorEquiv_symm_principal]
  rfl

theorem pullbackDivisor_mem_principalSubgroup {D : SchemeWeilDivisor Y}
    (hD : D ∈ (WeilDivisor.OrderSystem.ofScheme Y).principalSubgroup) :
    pullbackDivisor K f hfin D ∈ (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup := by
  rw [WeilDivisor.OrderSystem.mem_principalSubgroup] at hD ⊢
  obtain ⟨g, rfl⟩ := hD
  exact ⟨_, (pullbackDivisor_principalDivisor K f hfin (Additive.toMul g)).symm⟩

end Pullback

end Poncelet
