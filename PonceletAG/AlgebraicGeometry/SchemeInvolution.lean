module

public import PonceletAG.Algebra.QuadInvolution
public import PonceletAG.AlgebraicGeometry.SchemeLemma

/-! # The standard involution of a locally free rank-2 morphism

Let `f : X ⟶ Y` be an affine morphism such that `Y` is covered by affine opens `U` over which
`Γ(X, f⁻¹U)` is a free `Γ(Y, U)`-module of rank 2. On each `f⁻¹U` we have the morphism
`Spec` of the standard involution `x ↦ Tr(x) - x` of `Γ(X, f⁻¹U)` (`Scheme.Hom.localInvolution`).
These agree on overlaps, because the standard involution commutes with localization, so they
glue to an involution of `X` over `Y` (`Scheme.Hom.involution`). -/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The morphism `V ⟶ X` induced by an endomorphism of `Γ(X, V)`, for `V` affine. -/
noncomputable def IsAffineOpen.ofSectionHom {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (φ : Γ(X, V) ⟶ Γ(X, V)) : V.toScheme ⟶ X :=
  V.toSpecΓ ≫ Spec.map φ ≫ hV.fromSpec

/-- `ofSectionHom` is compatible with restriction to a smaller affine open. -/
private theorem IsAffineOpen.homOfLE_ofSectionHom {X : Scheme.{u}} {V W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V) (φ : Γ(X, V) ⟶ Γ(X, V))
    (ψ : Γ(X, W) ⟶ Γ(X, W))
    (hc : φ ≫ X.presheaf.map (homOfLE h).op = X.presheaf.map (homOfLE h).op ≫ ψ) :
    X.homOfLE h ≫ hV.ofSectionHom φ = hW.ofSectionHom ψ := by
  rw [ofSectionHom, ofSectionHom, ← Category.assoc,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map, Category.assoc, ← Spec.map_comp_assoc, hc,
    Spec.map_comp_assoc, IsAffineOpen.map_fromSpec]

/-- The endomorphism of `V` induced by an endomorphism of `Γ(X, V)`. -/
noncomputable def IsAffineOpen.endOfSectionHom {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (φ : Γ(X, V) ⟶ Γ(X, V)) : V.toScheme ⟶ V.toScheme :=
  V.toSpecΓ ≫ Spec.map φ ≫ hV.isoSpec.inv

theorem IsAffineOpen.endOfSectionHom_ι {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (φ : Γ(X, V) ⟶ Γ(X, V)) : hV.endOfSectionHom φ ≫ V.ι = hV.ofSectionHom φ := by
  simp [endOfSectionHom, ofSectionHom, IsAffineOpen.isoSpec_inv_ι]

private theorem IsAffineOpen.endOfSectionHom_ofSectionHom {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (φ ψ : Γ(X, V) ⟶ Γ(X, V)) :
    hV.endOfSectionHom φ ≫ hV.ofSectionHom ψ = hV.ofSectionHom (ψ ≫ φ) := by
  simp [endOfSectionHom, ofSectionHom, Spec.map_comp]

private theorem IsAffineOpen.ofSectionHom_id {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V) :
    hV.ofSectionHom (𝟙 _) = V.ι := by
  simp [ofSectionHom]

private theorem IsAffineOpen.fromSpec_comp {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec := by
  rw [← IsAffineOpen.isoSpec_inv_ι, ← IsAffineOpen.isoSpec_inv_ι, Category.assoc,
    ← morphismRestrict_ι, Iso.inv_comp_eq, IsAffineOpen.isoSpec_hom,
    Scheme.Opens.toSpecΓ_naturality_assoc, ← IsAffineOpen.isoSpec_hom hU, Iso.hom_inv_id_assoc]

/-- If `φ` fixes the image of `Γ(Y, U)`, then `ofSectionHom φ` lies over `Y`. -/
private theorem IsAffineOpen.ofSectionHom_comp {X Y : Scheme.{u}} (f : X ⟶ Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (φ : Γ(X, f ⁻¹ᵁ U) ⟶ Γ(X, f ⁻¹ᵁ U))
    (hφ : f.app U ≫ φ = f.app U) :
    hV.ofSectionHom φ ≫ f = (f ⁻¹ᵁ U).ι ≫ f := by
  rw [ofSectionHom, Category.assoc, Category.assoc, fromSpec_comp f hU hV, ← Spec.map_comp_assoc,
    hφ, ← fromSpec_comp f hU hV, ← Category.assoc, ← IsAffineOpen.isoSpec_hom hV,
    IsAffineOpen.isoSpec_hom_fromSpec]

/-- Two morphisms out of an open `P` agree if they agree on a neighbourhood of every point. -/
private theorem Scheme.Opens.hom_ext_of_forall_homOfLE {X Z : Scheme.{u}} {P : X.Opens}
    (a b : P.toScheme ⟶ Z)
    (H : ∀ x ∈ P, ∃ (W : X.Opens) (hW : W ≤ P), x ∈ W ∧ X.homOfLE hW ≫ a = X.homOfLE hW ≫ b) :
    a = b := by
  refine Scheme.hom_ext_of_forall a b fun z ↦ ?_
  obtain ⟨W, hW, hzW, hab⟩ := H z.val z.property
  refine ⟨P.ι ⁻¹ᵁ W, hzW, ?_⟩
  let e : (P.ι ⁻¹ᵁ W).toScheme ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι ((P.ι ⁻¹ᵁ W).ι ≫ P.ι) (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact y.property)
  have he : (P.ι ⁻¹ᵁ W).ι = e ≫ X.homOfLE hW := by
    rw [← cancel_mono P.ι, Category.assoc, Scheme.homOfLE_ι]
    exact (IsOpenImmersion.lift_fac _ _ _).symm
  rw [he, Category.assoc, Category.assoc, hab]

namespace Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `Γ(X, f⁻¹U)` as a `Γ(Y, U)`-algebra. -/
noncomputable abbrev algebraApp (U : Y.Opens) : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
  (f.app U).hom.toAlgebra

/-- `Γ(X, f⁻¹U)` is a free `Γ(Y, U)`-module of rank 2. -/
def IsFreeRankTwoOver (U : Y.Opens) : Prop :=
  letI := f.algebraApp U
  Module.Free Γ(Y, U) Γ(X, f ⁻¹ᵁ U) ∧ Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) ∧
    Module.finrank Γ(Y, U) Γ(X, f ⁻¹ᵁ U) = 2

/-- The standard involution of `Γ(X, f⁻¹U)` over `Γ(Y, U)`. -/
noncomputable def sectionInvolution (U : Y.Opens) (hU : f.IsFreeRankTwoOver U) :
    Γ(X, f ⁻¹ᵁ U) ⟶ Γ(X, f ⁻¹ᵁ U) :=
  letI := f.algebraApp U
  haveI := hU.1
  haveI := hU.2.1
  CommRingCat.ofHom (Algebra.quadInvolution hU.2.2).toRingHom

variable {f} in
/-- Over a nonempty basic open `D(r)` of an affine `U` over which `f` is free of rank 2, `f` is
still free of rank 2, and the standard involutions are compatible with restriction. -/
private theorem exists_sectionInvolution_basicOpen [IsAffineHom f] {U : Y.Opens}
    (hU : IsAffineOpen U)
    (h : f.IsFreeRankTwoOver U) (r : Γ(Y, U)) [Nonempty (Y.basicOpen r)] :
    ∃ h' : f.IsFreeRankTwoOver (Y.basicOpen r),
      f.sectionInvolution U h ≫
          X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le r))).op =
        X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le r))).op ≫
          f.sectionInvolution _ h' := by
  set D := Y.basicOpen r
  have hle : f ⁻¹ᵁ D ≤ f ⁻¹ᵁ U := f.preimage_mono (Y.basicOpen_le r)
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := f.algebraApp U
  let _ : Algebra Γ(Y, D) Γ(X, f ⁻¹ᵁ D) := f.algebraApp D
  let _ : Algebra Γ(Y, U) Γ(Y, D) := (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
  let _ : Algebra Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ D) := (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ D) :=
    (f.app U ≫ X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(X, f ⁻¹ᵁ D) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Γ(Y, U) Γ(Y, D) Γ(X, f ⁻¹ᵁ D) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (congr($(f.naturality (homOfLE (Y.basicOpen_le r)).op).hom x)).symm
  have : IsLocalization (Submonoid.powers r) Γ(Y, D) :=
    hU.isLocalization_of_eq_basicOpen r (homOfLE (Y.basicOpen_le r)) rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid Γ(X, f ⁻¹ᵁ U) (Submonoid.powers r))
      Γ(X, f ⁻¹ᵁ D) := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact (hU.preimage f).isLocalization_of_eq_basicOpen (f.app U r) (homOfLE hle)
      (Scheme.preimage_basicOpen f r)
  have := h.1
  have := h.2.1
  obtain ⟨h₁, h₂, h₃⟩ := Algebra.free_finite_finrank_localization Γ(Y, U) h.2.2
    (Rₘ := Γ(Y, D)) (Sₘ := Γ(X, f ⁻¹ᵁ D)) (Submonoid.powers r)
  refine ⟨⟨h₁, h₂, h₃⟩, ?_⟩
  ext x
  exact (Algebra.quadInvolution_localization Γ(Y, U) h.2.2 (Submonoid.powers r) h₃ x).symm

@[reassoc (attr := simp)]
private theorem app_sectionInvolution (U : Y.Opens) (h : f.IsFreeRankTwoOver U) :
    f.app U ≫ f.sectionInvolution U h = f.app U := by
  let _ := f.algebraApp U
  have := h.1
  have := h.2.1
  ext x
  exact (Algebra.quadInvolution h.2.2).commutes x

@[simp]
private theorem sectionInvolution_sectionInvolution (U : Y.Opens) (h : f.IsFreeRankTwoOver U) :
    f.sectionInvolution U h ≫ f.sectionInvolution U h = 𝟙 _ := by
  let _ := f.algebraApp U
  have := h.1
  have := h.2.1
  ext x
  exact Algebra.quadInvolution_quadInvolution h.2.2 x

section Glue

variable [IsAffineHom f]

/-- The standard involution of `f⁻¹U`, as a morphism `f⁻¹U ⟶ X`. -/
noncomputable def localInvolution {U : Y.Opens} (hU : IsAffineOpen U)
    (h : f.IsFreeRankTwoOver U) : (f ⁻¹ᵁ U).toScheme ⟶ X :=
  (hU.preimage f).ofSectionHom (f.sectionInvolution U h)

variable {f} in
/-- The local involution restricts to the local involution on a nonempty basic open. -/
private theorem homOfLE_localInvolution {U : Y.Opens} (hU : IsAffineOpen U)
    (h : f.IsFreeRankTwoOver U)
    (r : Γ(Y, U)) [Nonempty (Y.basicOpen r)] {W : Y.Opens} (hW : IsAffineOpen W)
    (h' : f.IsFreeRankTwoOver W) (e : W = Y.basicOpen r) (hle : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U) :
    X.homOfLE hle ≫ f.localInvolution hU h = f.localInvolution hW h' := by
  subst e
  obtain ⟨h'', hc⟩ := exists_sectionInvolution_basicOpen hU h r
  exact IsAffineOpen.homOfLE_ofSectionHom _ _ hle _ _ hc

/-- The affine opens over which `f` is free of rank 2. -/
def FreeRankTwoChart : Type u := {U : Y.Opens // IsAffineOpen U ∧ f.IsFreeRankTwoOver U}

/-- `Y` is covered by affine opens over which `f` is free of rank 2. -/
def IsLocallyFreeRankTwo : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, IsAffineOpen U ∧ f.IsFreeRankTwoOver U ∧ y ∈ U

variable {f}

/-- The cover of `X` by the preimages of the free rank-2 charts. -/
noncomputable def freeRankTwoCover (H : f.IsLocallyFreeRankTwo) : X.OpenCover :=
  X.openCoverOfIsOpenCover (fun i : f.FreeRankTwoChart ↦ f ⁻¹ᵁ i.val) (by
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨U, hU, h, hx⟩ := H (f x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU, h⟩, hx⟩)

private theorem localInvolution_compat (i j : f.FreeRankTwoChart) :
    X.homOfLE (inf_le_left : f ⁻¹ᵁ i.val ⊓ f ⁻¹ᵁ j.val ≤ _) ≫
        f.localInvolution i.property.1 i.property.2 =
      X.homOfLE inf_le_right ≫ f.localInvolution j.property.1 j.property.2 := by
  refine Scheme.Opens.hom_ext_of_forall_homOfLE _ _ fun x hx ↦ ?_
  obtain ⟨r, r', hrr', hr⟩ := exists_basicOpen_le_affine_inter i.property.1 j.property.1 (f x) hx
  have : Nonempty (Y.basicOpen r) := ⟨⟨f x, hr⟩⟩
  have : Nonempty (Y.basicOpen r') := ⟨⟨f x, hrr' ▸ hr⟩⟩
  have hW := i.property.1.basicOpen r
  obtain ⟨h', -⟩ := exists_sectionInvolution_basicOpen (f := f) i.property.1 i.property.2 r
  have hle : f ⁻¹ᵁ Y.basicOpen r ≤ f ⁻¹ᵁ i.val ⊓ f ⁻¹ᵁ j.val :=
    le_inf (f.preimage_mono (Y.basicOpen_le r)) (f.preimage_mono (hrr' ▸ Y.basicOpen_le r'))
  refine ⟨_, hle, hr, ?_⟩
  rw [Scheme.homOfLE_homOfLE_assoc, Scheme.homOfLE_homOfLE_assoc,
    homOfLE_localInvolution i.property.1 i.property.2 r hW h' rfl,
    homOfLE_localInvolution j.property.1 j.property.2 r' hW h' hrr']

/-- The standard involution of a locally free rank-2 affine morphism. -/
noncomputable def involution (H : f.IsLocallyFreeRankTwo) : X ⟶ X :=
  (freeRankTwoCover H).glueMorphisms
    (fun i : f.FreeRankTwoChart ↦ f.localInvolution i.property.1 i.property.2)
    fun (i j : f.FreeRankTwoChart) ↦ by
    change pullback.fst (f ⁻¹ᵁ i.val).ι (f ⁻¹ᵁ j.val).ι ≫ _ =
      pullback.snd (f ⁻¹ᵁ i.val).ι (f ⁻¹ᵁ j.val).ι ≫ _
    have hp := isPullback_opens_inf (f ⁻¹ᵁ i.val) (f ⁻¹ᵁ j.val)
    rw [← cancel_epi hp.isoPullback.hom, ← Category.assoc, ← Category.assoc,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
    exact localInvolution_compat i j

@[reassoc (attr := simp)]
theorem ι_involution (H : f.IsLocallyFreeRankTwo) (i : f.FreeRankTwoChart) :
    (f ⁻¹ᵁ i.val).ι ≫ involution H = f.localInvolution i.property.1 i.property.2 :=
  Scheme.Cover.ι_glueMorphisms (freeRankTwoCover H) _ _ i

/-- The involution lies over `Y`. -/
@[reassoc (attr := simp)]
theorem involution_comp (H : f.IsLocallyFreeRankTwo) : involution H ≫ f = f := by
  refine Scheme.Cover.hom_ext (freeRankTwoCover H) _ _ fun (i : f.FreeRankTwoChart) ↦ ?_
  change (f ⁻¹ᵁ i.val).ι ≫ _ = (f ⁻¹ᵁ i.val).ι ≫ f
  rw [ι_involution_assoc, localInvolution]
  exact IsAffineOpen.ofSectionHom_comp f i.property.1 _ _
    (app_sectionInvolution f i.val i.property.2)

/-- The involution is an involution. -/
@[reassoc (attr := simp)]
theorem involution_involution (H : f.IsLocallyFreeRankTwo) :
    involution H ≫ involution H = 𝟙 X := by
  refine Scheme.Cover.hom_ext (freeRankTwoCover H) _ _ fun (i : f.FreeRankTwoChart) ↦ ?_
  change (f ⁻¹ᵁ i.val).ι ≫ _ = (f ⁻¹ᵁ i.val).ι ≫ 𝟙 X
  rw [ι_involution_assoc, localInvolution, ← IsAffineOpen.endOfSectionHom_ι, Category.assoc,
    ι_involution, localInvolution, IsAffineOpen.endOfSectionHom_ofSectionHom,
    sectionInvolution_sectionInvolution, IsAffineOpen.ofSectionHom_id, Category.comp_id]

end Glue

end Scheme.Hom

end AlgebraicGeometry
