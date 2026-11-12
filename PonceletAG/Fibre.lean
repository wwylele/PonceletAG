module

public import PonceletAG.FunctionField
public import PonceletAG.SchemeLemma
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
  have h := f.appLE_appLE' (Y ↘ Spec (.of K)) (U := ⊤) (V := ⊤) (W := f ⁻¹ᵁ ⊤) le_top le_rfl
    ((Scheme.ΓSpecIso (.of K)).inv c)
  rw [Scheme.Hom.appLE_of_eq (comp_over f (Spec (.of K))) _ le_top] at h
  exact congrArg (X.germToFunctionField (f ⁻¹ᵁ ⊤)).hom h.symm

theorem finrank_functionField [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2) :
    letI := functionFieldAlgebra f
    Module.finrank Y.functionField X.functionField = 2 := by
  let _ := functionFieldAlgebra f
  have h := f.finrank_eq_finrank_fieldRange_functionFieldMap (genericPoint Y)
  rw [hdeg] at h
  rw [h]
  exact Algebra.finrank_eq_of_equiv_equiv f.functionFieldMap.hom.rangeRestrictFieldEquiv
    (RingEquiv.refl _) (RingHom.ext fun _ ↦ rfl)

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
  { toFun := σ.inv.functionFieldMap.hom
    invFun := σ.hom.functionFieldMap.hom
    left_inv := functionFieldMap_hom_inv σ
    right_inv := functionFieldMap_inv_hom σ
    map_mul' := map_mul _
    map_add' := map_add _
    commutes' := fun r ↦ by
      have h : σ.inv ≫ f = f := by
        calc σ.inv ≫ f = σ.inv ≫ σ.hom ≫ f := by rw [hσf]
          _ = f := Iso.inv_hom_id_assoc _ _
      change σ.inv.functionFieldMap (f.functionFieldMap r) = f.functionFieldMap r
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
        functionFieldMap_congr h] }

theorem functionFieldAut_apply (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (a : X.functionField) :
    letI := functionFieldAlgebra f
    functionFieldAut f σ hσf a = σ.inv.functionFieldMap a := rfl

theorem functionFieldAut_symm_apply (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (a : X.functionField) :
    letI := functionFieldAlgebra f
    (functionFieldAut f σ hσf).symm a = σ.hom.functionFieldMap a := rfl

theorem functionFieldAut_ne_one [IsSeparated (X ↘ Spec (.of K))] (σ : X ≅ X)
    (hσf : σ.hom ≫ f = f) (hσ : σ.hom ≠ 𝟙 X) :
    letI := functionFieldAlgebra f
    functionFieldAut f σ hσf ≠ 1 := by
  let _ := functionFieldAlgebra f
  intro h
  apply hσ
  have hinv : σ.inv ≫ f = f := by
    calc σ.inv ≫ f = σ.inv ≫ σ.hom ≫ f := by rw [hσf]
      _ = f := Iso.inv_hom_id_assoc _ _
  have : σ.inv.IsOver (Spec (.of K)) :=
    ⟨by rw [← comp_over f (Spec (.of K)), reassoc_of% hinv]⟩
  have h1 : σ.inv.functionFieldMap = Scheme.Hom.functionFieldMap (𝟙 X) := by
    rw [Scheme.Hom.functionFieldMap_id]
    ext a
    exact congr($h a)
  have h2 : σ.inv = 𝟙 X := Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of K)) h1
  calc σ.hom = σ.hom ≫ σ.inv := by rw [h2, Category.comp_id]
    _ = 𝟙 X := σ.hom_inv_id

theorem isGalois_functionField [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2)
    [IsSeparated (X ↘ Spec (.of K))] (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (hσ : σ.hom ≠ 𝟙 X) :
    letI := functionFieldAlgebra f
    IsGalois Y.functionField X.functionField := by
  classical
  let _ := functionFieldAlgebra f
  have h2 := finrank_functionField f hdeg
  have : FiniteDimensional Y.functionField X.functionField :=
    Module.finite_of_finrank_eq_succ h2
  refine IsGalois.of_card_aut_eq_finrank _ _ ?_
  rw [Nat.card_eq_fintype_card, h2]
  refine le_antisymm (AlgEquiv.card_le.trans h2.le) ?_
  rw [← Finset.card_pair (functionFieldAut_ne_one (K := K) f σ hσf hσ).symm]
  exact Finset.card_le_univ _

theorem toPlace_codimensionOnePoint
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (x : CodimensionOnePoint X) :
    letI := functionFieldAlgebra f
    haveI := isScalarTower_functionField (K := K) f
    X.toPlace (k := K) (Scheme.Iso.codimensionOnePoint σ x : X) =
      functionFieldAut f σ hσf • X.toPlace (k := K) (x : X) := by
  let _ := functionFieldAlgebra f
  have := isScalarTower_functionField (K := K) f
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

/-- **The fibre relation for a double cover of curves.** -/
theorem add_sub_add_mem_principalSubgroup [IsAlgClosed K] [IsNoetherian X] [X.IsSeparated]
    [IsSeparated (X ↘ Spec (.of K))]
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2)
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
  have := isGalois_functionField (K := K) f hdeg σ hσf hσ
  obtain ⟨z, hz⟩ := exists_principal_eq_add_smul_sub_add_smul (finrank_functionField f hdeg)
    (functionFieldAut f σ hσf) (functionFieldAut_ne_one (K := K) f σ hσf hσ) hF hF' hg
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
