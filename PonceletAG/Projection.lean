module

public import PonceletAG.Scheme

/-! # The projections of `S`

The projections `sToA`, `sToB` of `S ⊆ A × B`. A map of products that respects the charts and the
local equations transfers the ideal sheaf of `S` (`sIdealSheaf_comap_of`). In particular
`S A B C → A` is the base change of `S 0 B C → ℙ²` along `A ⊆ ℙ²` (`isPullback_sToA`). -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The closed immersion of `S` into `A × B`. -/
noncomputable abbrev sToProd : S A B C ⟶ prodAB A B :=
  (sIdealSheaf A B C).subschemeι

/-- The projection `(X, Y) ↦ X` from `S` to `A`. -/
noncomputable abbrev sToA : S A B C ⟶ A.scheme :=
  sToProd A B C ≫ pullback.fst _ _

/-- The projection `(X, Y) ↦ Y` from `S` to `B`. -/
noncomputable abbrev sToB : S A B C ⟶ B.scheme :=
  sToProd A B C ≫ pullback.snd _ _

theorem sToProd_app_vEqn (k l : Fin (Module.finrank K M)) :
    (sToProd A B C).app (V A B k l) (vEqn A B C k l) = 0 := by
  rw [← RingHom.mem_ker, Scheme.IdealSheafData.ker_subschemeι_app (sIdealSheaf A B C)
    ⟨V A B k l, isAffineOpen_V A B k l⟩, sIdealSheaf_ideal_V]
  exact Ideal.subset_span rfl

section Transfer

/-! ### Transferring the ideal sheaf along maps of products

A map `f : A × B ⟶ A' × B'` that sends each chart `V A' B' k' l'` back to a chart of `A × B`,
and the local equation of `S A' B' C'` there to that of `S A B C`, pulls the ideal sheaf of
`S A' B' C'` back to that of `S A B C`. -/

variable {A B C} {A' B' : QuadraticForm K M} {C' : LinearMap.BilinForm K M}
  (f : prodAB A B ⟶ prodAB A' B')
  (τ : Fin (Module.finrank K M) × Fin (Module.finrank K M) →
    Fin (Module.finrank K M) × Fin (Module.finrank K M))
  (hpre : ∀ kl : Fin (Module.finrank K M) × Fin (Module.finrank K M),
    f ⁻¹ᵁ V A' B' kl.1 kl.2 = V A B (τ kl).1 (τ kl).2)
  (happ : ∀ kl : Fin (Module.finrank K M) × Fin (Module.finrank K M),
    f.appLE (V A' B' kl.1 kl.2) (V A B (τ kl).1 (τ kl).2) (hpre kl).ge
      (vEqn A' B' C' kl.1 kl.2) = vEqn A B C (τ kl).1 (τ kl).2)

include happ in
theorem comp_app_vEqn_of (kl : Fin (Module.finrank K M) × Fin (Module.finrank K M)) :
    (sToProd A B C ≫ f).app (V A' B' kl.1 kl.2) (vEqn A' B' C' kl.1 kl.2) = 0 := by
  have e : (sToProd A B C ≫ f) ⁻¹ᵁ V A' B' kl.1 kl.2 ≤
      sToProd A B C ⁻¹ᵁ V A B (τ kl).1 (τ kl).2 := by
    rw [Scheme.Hom.comp_preimage, hpre]
  rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.comp_appLE' _ _ (hpre kl).ge e, happ,
    ← Scheme.Hom.res_app', sToProd_app_vEqn, map_zero]

include happ in
/-- If `f` maps charts to charts and local equations to local equations, the ideal sheaf of
`S A' B' C'` pulls back into that of `S A B C`. -/
theorem sIdealSheaf_le_map_of : sIdealSheaf A' B' C' ≤ (sIdealSheaf A B C).map f := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U x hx
  set g := sToProd A B C ≫ f
  rw [RingHom.mem_ker]
  refine (S A B C).sheaf.eq_of_locally_eq'
    (fun kl : Fin (Module.finrank K M) × Fin (Module.finrank K M) ↦
      g ⁻¹ᵁ (U.val ⊓ V A' B' kl.1 kl.2)) (g ⁻¹ᵁ U.val)
    (fun kl ↦ homOfLE (g.preimage_mono inf_le_left)) ?_ _ _ fun kl ↦ ?_
  · intro z hz
    have : g z ∈ ⨆ k, ⨆ l, V A' B' k l := by rw [iSup_V]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp this
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨(k, l), hz, hl⟩
  · obtain ⟨k, l⟩ := kl
    have hx' := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hx k) l
    rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hx'
    obtain ⟨a, ha⟩ := hx'
    have hW : g ⁻¹ᵁ (U.val ⊓ V A' B' k l) ≤ g ⁻¹ᵁ (U.val ⊓ V A' B' k l) := le_rfl
    have e1 : (S A B C).presheaf.map (homOfLE (g.preimage_mono inf_le_left)).op (g.app U x) =
        g.appLE (U.val ⊓ V A' B' k l) _ hW (openComapper A' B' U k l x) := by
      rw [g.res_app', g.appLE_res']
    have e2 : g.appLE (U.val ⊓ V A' B' k l) _ hW (openMapper A' B' U k l (vEqn A' B' C' k l)) =
        0 := by
      rw [g.appLE_res',
        ← g.res_appLE' le_rfl (g.preimage_mono inf_le_right),
        ← Scheme.Hom.app_eq_appLE, comp_app_vEqn_of f τ hpre happ (k, l), map_zero]
    refine (e1.trans ?_).trans (map_zero _).symm
    rw [← ha, map_mul, e2, mul_zero]

include happ in
/-- If `f` maps charts to charts and local equations to local equations, the ideal sheaf of
`S A' B' C'` pulls back to that of `S A B C`. -/
theorem sIdealSheaf_comap_of [IsAffineHom f] :
    (sIdealSheaf A' B' C').comap f = sIdealSheaf A B C := by
  refine le_antisymm (Scheme.IdealSheafData.le_map_iff_comap_le.mp
    (sIdealSheaf_le_map_of f τ hpre happ)) ?_
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun kl : Fin (Module.finrank K M) × Fin (Module.finrank K M) ↦
      ⟨V A B (τ kl).1 (τ kl).2, isAffineOpen_V A B _ _⟩) ?_ fun kl ↦ ?_
  · have h : ⨆ kl : Fin (Module.finrank K M) × Fin (Module.finrank K M),
        f ⁻¹ᵁ V A' B' kl.1 kl.2 = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, iSup_prod, iSup_V, Scheme.Hom.preimage_top]
    simpa only [hpre] using h
  rw [sIdealSheaf_ideal_V, Ideal.span_le, Set.singleton_subset_iff]
  set J := sIdealSheaf A' B' C'
  have hmem : (f.app (V A' B' kl.1 kl.2)) (vEqn A' B' C' kl.1 kl.2) ∈
      (J.comap f).ideal ⟨_, (isAffineOpen_V A' B' kl.1 kl.2).preimage f⟩ := by
    have := (Scheme.IdealSheafData.le_map_comap J f) ⟨V A' B' kl.1 kl.2, isAffineOpen_V A' B' _ _⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, sIdealSheaf_ideal_V] at this
    exact this (Ideal.subset_span rfl)
  have key : ∀ (W : (prodAB A B).affineOpens) (hW : W.val = f ⁻¹ᵁ V A' B' kl.1 kl.2),
      f.appLE (V A' B' kl.1 kl.2) W hW.le (vEqn A' B' C' kl.1 kl.2) ∈ (J.comap f).ideal W := by
    rintro ⟨W, hW'⟩ hW
    simp only at hW
    subst hW
    rw [← Scheme.Hom.app_eq_appLE]
    exact hmem
  have := key ⟨V A B (τ kl).1 (τ kl).2, isAffineOpen_V A B _ _⟩ (hpre kl).symm
  rwa [happ] at this

end Transfer

/-- The map `A × B ⟶ ℙ² × B` induced by the inclusion `A ⊆ ℙ²`. -/
noncomputable def prodToFstZero : prodAB A B ⟶ prodAB 0 B :=
  pullback.map _ _ _ _ A.toZero (𝟙 B.scheme) (𝟙 Spec ↧K) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem prodToFstZero_fst : prodToFstZero A B ≫ pullback.fst _ _ = pullback.fst _ _ ≫ A.toZero :=
  pullback.lift_fst ..

@[reassoc (attr := simp)]
theorem prodToFstZero_snd : prodToFstZero A B ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd ..).trans (Category.comp_id _)

theorem prodToFstZero_preimage_V (k l : Fin (Module.finrank K M)) :
    prodToFstZero A B ⁻¹ᵁ V 0 B k l = V A B k l := by
  simp only [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, prodToFstZero_fst,
    prodToFstZero_snd]
  rw [Scheme.Hom.comp_preimage, A.toZero_preimage_basicOpen]

theorem prodToFstZero_appLE_vEqn (k l : Fin (Module.finrank K M)) :
    (prodToFstZero A B).appLE (V 0 B k l) (V A B k l) (prodToFstZero_preimage_V A B k l).ge
      (vEqn 0 B C k l) = vEqn A B C k l := by
  simp only [vEqn, wEqn, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  congrm ?_ * ?_
  · have hA : V A B k l ≤ pullback.fst A.toSpecK B.toSpecK ⁻¹ᵁ
      Proj.basicOpen A.grading (A.coord k) := inf_le_left
    have hA' : V A B k l ≤ (pullback.fst A.toSpecK B.toSpecK ≫ A.toZero) ⁻¹ᵁ
        Proj.basicOpen Q0(K, M).grading (Q0(K, M).coord k) := by
      rw [Scheme.Hom.comp_preimage, A.toZero_preimage_basicOpen]; exact hA
    refine ((prodToFstZero A B).appLE_appLE' (pullback.fst _ _) _ _ _).trans ?_
    rw [Scheme.Hom.appLE_of_eq (prodToFstZero_fst A B) _ hA', Scheme.Hom.comp_appLE' _ _
      (A.toZero_preimage_basicOpen k).ge hA, A.toZero_appLE_ratio]
    exact (Scheme.Hom.res_app' _ _ _).symm
  · have hB : V A B k l ≤ pullback.snd A.toSpecK B.toSpecK ⁻¹ᵁ
      Proj.basicOpen B.grading (B.coord l) := inf_le_right
    refine ((prodToFstZero A B).appLE_appLE' (pullback.snd _ _) _ _ _).trans ?_
    rw [Scheme.Hom.appLE_of_eq (prodToFstZero_snd A B) _ hB]
    exact (Scheme.Hom.res_app' _ _ _).symm

/-- The ideal sheaf of `S 0 B C` pulls back into the ideal sheaf of `S A B C`. -/
theorem sIdealSheaf_fst_zero_le_map :
    sIdealSheaf 0 B C ≤ (sIdealSheaf A B C).map (prodToFstZero A B) :=
  sIdealSheaf_le_map_of (prodToFstZero A B) id (fun kl ↦ prodToFstZero_preimage_V A B kl.1 kl.2)
    (fun kl ↦ prodToFstZero_appLE_vEqn A B C kl.1 kl.2)

noncomputable def sToFstZero : S A B C ⟶ S 0 B C :=
  Scheme.IdealSheafData.subschemeMap _ _ (prodToFstZero A B) (sIdealSheaf_fst_zero_le_map A B C)

/-- `A × B` is the base change of `ℙ² × B` along `A ⊆ ℙ²`. -/
theorem isPullback_prodToFstZero :
    IsPullback (prodToFstZero A B) (pullback.fst _ _) (pullback.fst _ _) A.toZero := by
  refine IsPullback.of_right (h₁₂ := pullback.snd Q0(K, M).toSpecK B.toSpecK)
    (h₂₂ := Q0(K, M).toSpecK) ?_ (prodToFstZero_fst A B) (IsPullback.of_hasPullback _ _).flip
  rw [prodToFstZero_snd A B, A.toZero_toSpecK]
  exact (IsPullback.of_hasPullback A.toSpecK B.toSpecK).flip

instance : IsAffineHom (prodToFstZero A B) :=
  MorphismProperty.of_isPullback (isPullback_prodToFstZero A B).flip inferInstance

theorem sToFstZero_sToProd : sToFstZero A B C ≫ sToProd 0 B C = sToProd A B C ≫ prodToFstZero A B :=
  Scheme.IdealSheafData.subschemeMap_subschemeι ..

/-- The ideal sheaf of `S 0 B C` pulls back to the ideal sheaf of `S A B C`. -/
theorem sIdealSheaf_comap : (sIdealSheaf 0 B C).comap (prodToFstZero A B) = sIdealSheaf A B C :=
  sIdealSheaf_comap_of (prodToFstZero A B) id (fun kl ↦ prodToFstZero_preimage_V A B kl.1 kl.2)
    (fun kl ↦ prodToFstZero_appLE_vEqn A B C kl.1 kl.2)

/-- `S A B C` is the base change of `S 0 B C` along `A ⊆ ℙ²`. -/
theorem isPullback_sToA : IsPullback (sToFstZero A B C) (sToA A B C) (sToA 0 B C) A.toZero := by
  refine CategoryTheory.IsPullback.paste_vert ?_ (isPullback_prodToFstZero A B)
  refine (isPullback_of_isClosedImmersion (sToProd A B C) (sToProd 0 B C) (sToFstZero A B C)
    (prodToFstZero A B) (sToFstZero_sToProd A B C).symm ?_).flip
  rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
  exact sIdealSheaf_comap A B C

/-- The projection `S → A` is proper: it is a closed immersion into `A × B` followed by the
base change of the proper map `B → Spec K`. -/
example : IsProper (sToA A B C) := inferInstance
