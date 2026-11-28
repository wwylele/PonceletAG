module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # Lemmas about morphisms of schemes

Variants of `Scheme.Hom.appLE` lemmas stated with explicit sections, which are easier to use with
`rw` on elements than the morphism-level versions. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

theorem res_appLE' {X Y : Scheme} (φ : X ⟶ Y) {U : Y.Opens} {V V' : X.Opens}
    (e : V ≤ φ ⁻¹ᵁ U) (h : V' ≤ V) (s : Γ(Y, U)) :
    X.presheaf.map (homOfLE h).op (φ.appLE U V e s) = φ.appLE U V' (h.trans e) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem appLE_res' {X Y : Scheme} (φ : X ⟶ Y) {U U' : Y.Opens} {V : X.Opens}
    (e : V ≤ φ ⁻¹ᵁ U) (h : U ≤ U') (s : Γ(Y, U')) :
    φ.appLE U V e (Y.presheaf.map (homOfLE h).op s) =
      φ.appLE U' V (e.trans (φ.preimage_mono h)) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

theorem res_app' {X Y : Scheme} (φ : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (h : V ≤ φ ⁻¹ᵁ U) (s : Γ(Y, U)) :
    X.presheaf.map (homOfLE h).op (φ.app U s) = φ.appLE U V h s := rfl

theorem appLE_appLE' {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) {U V W} (e₁ e₂)
    (s : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ s) = (f ≫ g).appLE U W
      (e₂.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE e₁)).le) s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

theorem comp_appLE' {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) {U V W}
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (e : W ≤ (f ≫ g) ⁻¹ᵁ U) (s : Γ(Z, U)) :
    (f ≫ g).appLE U W e s = f.appLE V W e₂ (g.appLE U V e₁ s) :=
  (f.appLE_appLE' g e₁ e₂ s).symm

theorem appLE_of_eq {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) {U V} (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ g ⁻¹ᵁ U) (s : Γ(Y, U)) : f.appLE U V e s = g.appLE U V e' s := by
  subst h; rfl

theorem resLE_appTop {X Y : Scheme} (f : X ⟶ Y) {U : Y.Opens}
    {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V e).appTop = U.topIso.hom ≫ f.appLE U V e ≫ V.topIso.inv :=
  Scheme.Hom.resLE_app_top ..

/-- If `σ ≫ g = h`, then `σ` pulls the restriction of `g.app U s` back to that of `h.app U s`. -/
theorem appLE_res_app_of_comp_eq {X Y Z : Scheme} (σ : X ⟶ Y) {g : Y ⟶ Z} {h : X ⟶ Z}
    (hc : σ ≫ g = h) {U : Z.Opens} {V : Y.Opens} {W : X.Opens} (hV : V ≤ g ⁻¹ᵁ U)
    (e : W ≤ σ ⁻¹ᵁ V) (hW : W ≤ h ⁻¹ᵁ U) (s : Γ(Z, U)) :
    σ.appLE V W e (Y.presheaf.map (homOfLE hV).op (g.app U s)) =
      X.presheaf.map (homOfLE hW).op (h.app U s) := by
  rw [g.res_app', σ.appLE_appLE', appLE_of_eq hc _ hW]
  rfl

end AlgebraicGeometry.Scheme.Hom

universe u

/-- A point of `Spec R` is in the image of `Spec R_g` iff `g` is not in it. -/
theorem mem_range_Spec_away {R : Type*} [CommRing R] (r : R) (x : Spec (.of R)) :
    x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))) ↔
      r ∉ x.asIdeal := by
  have := PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  exact (Set.ext_iff.mp this x).trans Iff.rfl

theorem nontrivial_of_mem_opensRange {X : Scheme} {R : Type*} [CommRing R]
    {f : Spec (.of R) ⟶ X} [IsOpenImmersion f] {x : X} (hx : x ∈ f.opensRange) :
    Nontrivial R := by
  obtain ⟨z, -⟩ := hx
  exact PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨z⟩

/-- `Spec R[s]/(g) → Spec R` for a monic `g` is finite and flat of rank `deg g`. -/
private theorem isFinite_flat_SpecMap_adjoinRoot {R : Type u} [CommRing R] (g : Polynomial R)
    (hg : g.Monic) : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot g)))) ∧
      Flat (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot g)))) ∧
      ∀ z, (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot g)))).finrank z =
        g.natDegree := by
  have : Module.Free R (AdjoinRoot g) := .of_basis (AdjoinRoot.powerBasis' hg).basis
  have : Module.Finite R (AdjoinRoot g) := .of_basis (AdjoinRoot.powerBasis' hg).basis
  refine ⟨?_, ?_, fun z ↦ ?_⟩
  · rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  · rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨z⟩
    refine (Scheme.Hom.finrank_SpecMap_algebraMap R (AdjoinRoot g) z).trans ?_
    rw [Module.rankAtStalk_eq_finrank_of_free]
    exact (AdjoinRoot.powerBasis' hg).finrank.trans (AdjoinRoot.powerBasis'_dim hg)

set_option backward.isDefEq.respectTransparency.types false in
/-- Gluing: a morphism that is locally on the target `Spec R[s]/(monic of degree n) → Spec R`
is finite and flat of rank `n`. -/
theorem isFinite_flat_finrank_of_localModel {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    (H : ∀ y, ∃ U : Y.affineOpens, y ∈ U.val ∧
      ∃ (R : Type u) (_ : CommRing R) (g : Polynomial R), g.Monic ∧ g.natDegree = n ∧
        Nonempty (Arrow.mk (f ∣_ U.val) ≅
          Arrow.mk (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot g)))))) :
    IsFinite f ∧ Flat f ∧ ∀ y, f.finrank y = n := by
  choose U hyU R _ g hg hdeg e using H
  have hU : ⨆ y, (U y).val = ⊤ :=
    top_le_iff.mp fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hyU y⟩
  have hmod := fun y ↦ isFinite_flat_SpecMap_adjoinRoot (g y) (hg y)
  have hfin : IsFinite f := IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) _ hU
    fun y ↦ (MorphismProperty.arrow_mk_iso_iff @IsFinite (e y).some).mpr (hmod y).1
  have hflat : Flat f := IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Flat) _ hU
    fun y ↦ (MorphismProperty.arrow_mk_iso_iff @Flat (e y).some).mpr (hmod y).2.1
  refine ⟨hfin, hflat, fun y ↦ ?_⟩
  have := (hmod y).1
  have := (hmod y).2.1
  have h₁ := Scheme.Hom.finrank_of_isPullback _ _ _ _
    (isPullback_morphismRestrict f (U y).val).flip (⟨y, hyU y⟩ : (U y).val)
  have sq : CommSq (e y).some.hom.left (f ∣_ (U y).val)
      (Spec.map (CommRingCat.ofHom (algebraMap (R y) (AdjoinRoot (g y)))))
      (e y).some.hom.right := ⟨(e y).some.hom.w⟩
  have h₂ := Scheme.Hom.finrank_of_isPullback _ _ _ _ (IsPullback.of_horiz_isIso sq)
    (⟨y, hyU y⟩ : (U y).val)
  rw [← hdeg y, ← (hmod y).2.2 _, ← h₂, h₁]
  rfl
