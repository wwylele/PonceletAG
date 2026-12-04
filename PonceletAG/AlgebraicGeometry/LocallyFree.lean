module

public import PonceletAG.AlgebraicGeometry.SchemeInvolution
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.Free

/-! # Finite flat morphisms of rank two are locally free of rank two

Let `f : X ⟶ Y` be finite and flat, with `Y` locally noetherian, and of rank `2` at every point.
Then every point of `Y` has a neighbourhood `U`, a basic open in an affine open, over which
`Γ(X, f⁻¹U)` is a free `Γ(Y, U)`-module of rank `2`
(`AlgebraicGeometry.Scheme.Hom.isLocallyFreeRankTwo_of_finrank_eq_two`). -/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- On an affine open `U`, the rank of a finite flat `f` at the point `p` of `U` is the rank of
`Γ(X, f⁻¹U)` at `p`. -/
private theorem finrank_fromSpec_eq_rankAtStalk [IsFinite f] [Flat f] {U : Y.Opens}
    (hU : IsAffineOpen U)
    (p : Spec Γ(Y, U)) :
    f.finrank (hU.fromSpec p) = (f.app U).hom.finrank p := by
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have H : IsPullback (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) hV.fromSpec hU.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
      (by rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec])
  have hfin : IsFinite (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) :=
    MorphismProperty.of_isPullback H.flip ‹_›
  have hflat : Flat (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) :=
    MorphismProperty.of_isPullback H.flip ‹_›
  rw [← finrank_of_isPullback _ _ _ _ H.flip, finrank_SpecMap_eq_finrank
    ((IsFinite.SpecMap_iff _).mp hfin) (Flat.SpecMap_iff.mp hflat), app_eq_appLE]

/-- The sections over an affine open of a finite flat morphism form a finite flat algebra. -/
private theorem finite_flat_app [IsFinite f] [Flat f] {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := f.algebraApp U
    Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) ∧ Module.Flat Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := by
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  have H : IsPullback (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) hV.fromSpec hU.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm
      (by rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec])
  have hfin : IsFinite (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) :=
    MorphismProperty.of_isPullback H.flip ‹_›
  have hflat : Flat (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) :=
    MorphismProperty.of_isPullback H.flip ‹_›
  rw [← app_eq_appLE] at hfin hflat
  exact ⟨(IsFinite.SpecMap_iff _).mp hfin, Flat.SpecMap_iff.mp hflat⟩

/-- **A finite flat morphism of constant rank two over a locally noetherian base is locally free
of rank two.** -/
theorem isLocallyFreeRankTwo_of_finrank_eq_two [IsFinite f] [Flat f] [IsLocallyNoetherian Y]
    (h : ∀ y, f.finrank y = 2) : f.IsLocallyFreeRankTwo := by
  intro y
  obtain ⟨U₀, hU₀, hyU₀, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let _ := f.algebraApp U₀
  obtain ⟨hfin, hflat⟩ := f.finite_flat_app hU₀
  have : IsNoetherianRing Γ(Y, U₀) := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  have := Module.finitePresentation_of_finite Γ(Y, U₀) Γ(X, f ⁻¹ᵁ U₀)
  obtain ⟨p, rfl⟩ : y ∈ Set.range hU₀.fromSpec := by rwa [hU₀.range_fromSpec]
  have := p.isPrime
  have hp : p ∈ Module.freeLocus Γ(Y, U₀) Γ(X, f ⁻¹ᵁ U₀) := by
    rw [Module.freeLocus_eq_univ]; trivial
  have := Module.mem_freeLocus.mp hp
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl Γ(X, f ⁻¹ᵁ U₀))
    (Localization.AtPrime p.asIdeal)
  -- The basic open `D(r)` and its rings of sections, which are localizations at `r`.
  set D := Y.basicOpen r
  have hD : IsAffineOpen D := hU₀.basicOpen r
  have hyD : hU₀.fromSpec p ∈ D := by
    change p ∈ hU₀.fromSpec ⁻¹ᵁ Y.basicOpen r
    rw [hU₀.fromSpec_preimage_basicOpen]
    exact hr
  have hle : f ⁻¹ᵁ D ≤ f ⁻¹ᵁ U₀ := f.preimage_mono (Y.basicOpen_le r)
  let _ : Algebra Γ(Y, D) Γ(X, f ⁻¹ᵁ D) := f.algebraApp D
  let _ : Algebra Γ(Y, U₀) Γ(Y, D) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
  let _ : Algebra Γ(X, f ⁻¹ᵁ U₀) Γ(X, f ⁻¹ᵁ D) := (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  let _ : Algebra Γ(Y, U₀) Γ(X, f ⁻¹ᵁ D) :=
    (f.app U₀ ≫ X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have : IsScalarTower Γ(Y, U₀) Γ(X, f ⁻¹ᵁ U₀) Γ(X, f ⁻¹ᵁ D) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Y, U₀) Γ(Y, D) Γ(X, f ⁻¹ᵁ D) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (congr($(f.naturality (homOfLE (Y.basicOpen_le r)).op).hom x)).symm
  have : IsLocalization (Submonoid.powers r) Γ(Y, D) :=
    hU₀.isLocalization_of_eq_basicOpen r (homOfLE (Y.basicOpen_le r)) rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid Γ(X, f ⁻¹ᵁ U₀) (Submonoid.powers r))
      Γ(X, f ⁻¹ᵁ D) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact (hU₀.preimage f).isLocalization_of_eq_basicOpen (f.app U₀ r) (homOfLE hle)
      (Scheme.preimage_basicOpen f r)
  let g := (IsScalarTower.toAlgHom Γ(Y, U₀) Γ(X, f ⁻¹ᵁ U₀) Γ(X, f ⁻¹ᵁ D)).toLinearMap
  have : IsLocalizedModule (Submonoid.powers r) g := isLocalizedModule_iff_isLocalization.mpr ‹_›
  -- Transfer freeness from `LocalizedModule.Away r Γ(X, f⁻¹U₀)` to `Γ(X, f⁻¹D)`.
  let e : Localization.Away r ≃ₐ[Γ(Y, U₀)] Γ(Y, D) :=
    IsLocalization.algEquiv (Submonoid.powers r) _ _
  let _ : Module (Localization.Away r) Γ(X, f ⁻¹ᵁ D) :=
    Module.compHom Γ(X, f ⁻¹ᵁ D) (e : Localization.Away r →+* Γ(Y, D))
  have : IsScalarTower Γ(Y, U₀) (Localization.Away r) Γ(X, f ⁻¹ᵁ D) :=
    IsScalarTower.of_algebraMap_smul fun a x ↦ by
      change e (algebraMap _ _ a) • x = a • x
      rw [e.commutes, algebraMap_smul]
  let φ := (IsLocalizedModule.iso (Submonoid.powers r) g).extendScalarsOfIsLocalization
    (Submonoid.powers r) (Localization.Away r)
  have : Module.Free (Localization.Away r) Γ(X, f ⁻¹ᵁ D) := Module.Free.of_equiv φ
  have hfreeD : Module.Free Γ(Y, D) Γ(X, f ⁻¹ᵁ D) :=
    .of_basis ((Module.Free.chooseBasis (Localization.Away r) Γ(X, f ⁻¹ᵁ D)).mapCoeffs
      e.toRingEquiv (fun _ _ ↦ rfl))
  have hfinD : Module.Finite Γ(Y, D) Γ(X, f ⁻¹ᵁ D) :=
    Module.Finite.of_isLocalizedModule (Submonoid.powers r) (Rₚ := Γ(Y, D)) g
  -- The rank is the rank of `f` at the point.
  obtain ⟨q, hq⟩ : hU₀.fromSpec p ∈ Set.range hD.fromSpec := by rwa [hD.range_fromSpec]
  have hrank := f.finrank_fromSpec_eq_rankAtStalk hD q
  rw [hq, h] at hrank
  have h2 : 2 = Module.rankAtStalk (R := Γ(Y, D)) Γ(X, f ⁻¹ᵁ D) q := hrank
  rw [Module.rankAtStalk_eq_finrank_of_free] at h2
  exact ⟨D, hD, ⟨hfreeD, hfinD, h2.symm⟩, hyD⟩

/-- **The standard involution is not the identity** when the source is nonempty and `2` is
invertible on the base. -/
theorem involution_ne_id [IsAffineHom f] (H : f.IsLocallyFreeRankTwo) [Nonempty X]
    (h2 : ∀ U : Y.Opens, IsUnit (2 : Γ(Y, U))) : involution H ≠ 𝟙 X := by
  intro heq
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, hfr, -⟩ := H (f x)
  have hι := ι_involution H ⟨U, hU, hfr⟩
  rw [heq, Category.comp_id, localInvolution, ← IsAffineOpen.endOfSectionHom_ι] at hι
  have h1 : (hU.preimage f).endOfSectionHom (f.sectionInvolution U hfr) = 𝟙 _ := by
    rw [← cancel_mono (f ⁻¹ᵁ U).ι, Category.id_comp]
    exact hι.symm
  have hσ : f.sectionInvolution U hfr = 𝟙 _ := by
    rw [IsAffineOpen.endOfSectionHom] at h1
    have h3 : Spec.map (f.sectionInvolution U hfr) = 𝟙 _ := by
      have := congr((hU.preimage f).isoSpec.inv ≫ $h1 ≫ (hU.preimage f).isoSpec.hom)
      simpa [← IsAffineOpen.isoSpec_hom] using this
    exact Spec.map_injective (h3.trans (Spec.map_id _).symm)
  let _ := f.algebraApp U
  have := hfr.1
  have := hfr.2.1
  refine Algebra.quadInvolution_ne_id hfr.2.2 (h2 U) (AlgHom.ext fun a ↦ ?_)
  exact congr($hσ a)

end AlgebraicGeometry.Scheme.Hom
