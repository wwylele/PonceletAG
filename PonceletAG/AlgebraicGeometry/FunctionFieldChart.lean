module

import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-! # Rational functions from affine charts

For an open immersion `j : Spec R ⟶ X` into an irreducible scheme, with `Spec R` nonempty, an
element of `R` is a section of `𝒪_X` over the image of `j`, hence a rational function on `X`
(`Scheme.Hom.toFunctionField`). These are compatible with dominant morphisms: if
`j' ≫ f = Spec φ ≫ j`, then `f^*` sends the rational function of `r` to that of `φ r`
(`Scheme.Hom.functionFieldMap_toFunctionField`). -/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

theorem Scheme.Hom.isDominant_of_isOpenImmersion {R : CommRingCat.{u}} {X : Scheme.{u}}
    (j : Spec R ⟶ X) [IsOpenImmersion j] [IrreducibleSpace X] [Nonempty (Spec R)] :
    IsDominant j := by
  rw [isDominant_iff, DenseRange]
  exact j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)

instance Scheme.nonempty_top {Z : Scheme.{u}} [Nonempty Z] : Nonempty (⊤ : Z.Opens) :=
  ⟨⟨Classical.arbitrary Z, trivial⟩⟩

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
  [IsIntegral X] [Nonempty (Spec R)]

instance : Nonempty (j ''ᵁ ⊤) :=
  ⟨⟨j (Classical.arbitrary (Spec R)), ⟨_, trivial, rfl⟩⟩⟩

/-- The rational function on `X` given by an element of `R`, for an open immersion
`j : Spec R ⟶ X`. -/
noncomputable def Scheme.Hom.toFunctionField : R ⟶ X.functionField :=
  (Scheme.ΓSpecIso R).inv ≫ (j.appIso ⊤).inv ≫ X.germToFunctionField (j ''ᵁ ⊤)

/-- Pulling back along `j` gives back the function on `Spec R`. -/
theorem Scheme.Hom.toFunctionField_functionFieldMap [IsDominant j] [IsIntegral (Spec R)] :
    j.toFunctionField ≫ j.functionFieldMap =
      (Scheme.ΓSpecIso R).inv ≫ (Spec R).germToFunctionField ⊤ := by
  rw [Scheme.Hom.toFunctionField, Category.assoc, Category.assoc,
    Scheme.Hom.germToFunctionField_functionFieldMap, Scheme.Hom.appIso_inv_app_assoc]
  congr 1
  exact TopCat.Presheaf.germ_res _ _ _ _

omit [IsOpenImmersion j] [IsIntegral X] [Nonempty (Spec R)] in
private theorem Scheme.Hom.functionFieldMap_congr' {Y Z : Scheme.{u}} [IrreducibleSpace Y]
    [IrreducibleSpace Z] {g h : Y ⟶ Z} [IsDominant g] [IsDominant h] (e : g = h) :
    g.functionFieldMap = h.functionFieldMap := by
  subst e; rfl

/-- **Compatibility with dominant morphisms.** If `j' ≫ f = Spec φ ≫ j` for open immersions `j`,
`j'` from nonempty affine schemes, then `f^*` sends the rational function of `r` to that of
`φ r`. -/
theorem Scheme.Hom.functionFieldMap_toFunctionField {R' : CommRingCat.{u}} {Y : Scheme.{u}}
    [IsIntegral Y] (j' : Spec R' ⟶ Y) [IsOpenImmersion j'] [Nonempty (Spec R')]
    (f : Y ⟶ X) [IsDominant f] (φ : R ⟶ R') (h : j' ≫ f = Spec.map φ ≫ j) (r : R) :
    f.functionFieldMap (j.toFunctionField r) = j'.toFunctionField (φ r) := by
  have := j.isDominant_of_isOpenImmersion
  have := j'.isDominant_of_isOpenImmersion
  have : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion j
  have : IsDominant (Spec.map φ ≫ j) := h ▸ inferInstance
  have : IsDominant (Spec.map φ) := IsDominant.of_comp_of_isOpenImmersion _ j
  have : IsIntegral (Spec R') := isIntegral_of_isOpenImmersion j'
  apply j'.functionFieldMap.hom.injective
  have e₁ := congr(($(Scheme.Hom.functionFieldMap_comp j' f)).hom (j.toFunctionField r))
  have e₂ := congr(($(Scheme.Hom.functionFieldMap_comp (Spec.map φ) j)).hom
    (j.toFunctionField r))
  have e₃ := congr(($(j.toFunctionField_functionFieldMap)).hom r)
  have e₄ := congr(($(j'.toFunctionField_functionFieldMap)).hom (φ r))
  have e₅ := congr(($(Scheme.Hom.germToFunctionField_functionFieldMap (Spec.map φ) ⊤)).hom
    ((Scheme.ΓSpecIso R).inv r))
  simp only [CommRingCat.comp_apply] at e₁ e₂ e₃ e₄ e₅
  rw [← e₁, Scheme.Hom.functionFieldMap_congr' h, e₂, e₃, e₅, e₄]
  have e₆ := congr(($(Scheme.ΓSpecIso_inv_naturality φ)).hom r)
  simp only [CommRingCat.comp_apply] at e₆
  rw [e₆]
  rfl

/-- Rational functions from a chart over `Spec k` send constants to constants. -/
theorem Scheme.Hom.toFunctionField_algebraMap {k : Type u} [CommRing k] [X.Over (Spec (.of k))]
    [Algebra k R]
    (hj : j ≫ (X ↘ Spec (.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k R))) (c : k) :
    j.toFunctionField (algebraMap k R c) = algebraMap k X.functionField c := by
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_eq_comp_appLE k X (j ''ᵁ ⊤), Scheme.Hom.toFunctionField]
  simp only [CommRingCat.comp_apply, RingHom.comp_apply]
  congr 1
  apply (ConcreteCategory.bijective_of_isIso (j.appIso ⊤).hom).1
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, Scheme.Hom.appIso_hom',
    ← CommRingCat.comp_apply]
  have happ (g h : Spec R ⟶ Spec (.of k)) (e : g = h) (e₁ e₂) :
      g.appLE ⊤ ⊤ e₁ = h.appLE ⊤ ⊤ e₂ := by subst e; rfl
  have hmor : ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ (j ''ᵁ ⊤) le_top) ≫
      j.appLE (j ''ᵁ ⊤) ⊤ (j.preimage_image_eq ⊤).ge =
        CommRingCat.ofHom (algebraMap k R) ≫ (Scheme.ΓSpecIso R).inv := by
    rw [Category.assoc]
    erw [Scheme.Hom.appLE_comp_appLE]
    rw [happ _ _ hj _ le_top]
    refine Eq.trans ?_ (Scheme.ΓSpecIso_inv_naturality _).symm
    exact congrArg (fun t ↦ (Scheme.ΓSpecIso (.of k)).inv ≫ t) (Scheme.Hom.app_eq_appLE _).symm
  exact (congr(($hmor).hom c)).symm

/-- **Every rational function is a quotient of chart functions**: the function field of `X` is the
fraction field of the ring of a nonempty affine chart. -/
theorem Scheme.Hom.exists_eq_toFunctionField_div (f : X.functionField) :
    ∃ a b : R, j.toFunctionField b ≠ 0 ∧ f = j.toFunctionField a / j.toFunctionField b := by
  have hU : IsAffineOpen (j ''ᵁ ⊤) := by
    rw [Scheme.Hom.image_top_eq_opensRange]; exact isAffineOpen_opensRange j
  have := functionField_isFractionRing_of_isAffineOpen (X := X) (j ''ᵁ ⊤) hU
  have hsec (s : Γ(X, j ''ᵁ ⊤)) : j.toFunctionField ((Scheme.ΓSpecIso R).hom ((j.appIso ⊤).hom s)) =
      algebraMap _ X.functionField s := by
    change X.germToFunctionField (j ''ᵁ ⊤) ((j.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv
      ((Scheme.ΓSpecIso R).hom ((j.appIso ⊤).hom s)))) = _
    rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]
    rfl
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, j ''ᵁ ⊤)) f
  refine ⟨(Scheme.ΓSpecIso R).hom ((j.appIso ⊤).hom a),
    (Scheme.ΓSpecIso R).hom ((j.appIso ⊤).hom b), ?_, by rw [hsec, hsec]⟩
  rw [hsec]
  exact (IsFractionRing.injective Γ(X, j ''ᵁ ⊤) X.functionField).ne
    (nonZeroDivisors.ne_zero hb) |>.trans_eq (map_zero _)

end AlgebraicGeometry
