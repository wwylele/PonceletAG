module

public import PonceletAG.Scheme.Projection

/-! # Charts of `S`

On the chart `W p q = D₊(p) × D₊(q)` of `A × B`, `S` is `Spec` of the explicit ring
`K[x, y]/(A(x), B(y), p(x) - 1, q(y) - 1, C(x, y))` (`sChartIso`), and the projections to `A`
and `B` are `Spec` of the evident ring maps. -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

namespace Poncelet

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The bilinear form `C(x, y)` as a polynomial in the variables `x` (`Sum.inl`) and
`y` (`Sum.inr`). -/
noncomputable def _root_.LinearMap.BilinForm.poly (C : LinearMap.BilinForm K M) :
    MvPolynomial (Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M)) K :=
  ∑ j, rename Sum.inl (C.linForm j) * X (Sum.inr j)

/-- The coordinate ring of `S` on the chart `W p q`:
`K[x, y]/(A(x), B(y), p(x) - 1, q(y) - 1, C(x, y))`. -/
abbrev sChartRing (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)
    (p q : MvPolynomial (Fin (Module.finrank K M)) K) : Type _ :=
  MvPolynomial (Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M)) K ⧸
    Ideal.span {rename Sum.inl A.eqn, rename Sum.inr B.eqn, rename Sum.inl p - 1,
      rename Sum.inr q - 1, C.poly}

/-- The projection `S → A` on charts, as a ring map. -/
noncomputable def sChartMap (p q : MvPolynomial (Fin (Module.finrank K M)) K) :
    A.chartRing p →+* sChartRing A B C p q :=
  Ideal.quotientMap _ (rename Sum.inl).toRingHom
    (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> exact Ideal.subset_span (by simp)))

/-- The projection `S → B` on charts, as a ring map. -/
noncomputable def sChartMapB (p q : MvPolynomial (Fin (Module.finrank K M)) K) :
    B.chartRing q →+* sChartRing A B C p q :=
  Ideal.quotientMap _ (rename Sum.inr).toRingHom
    (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> exact Ideal.subset_span (by simp)))

section SChartIso

/-! ### (3) The chart of `S` over `W p q`

`W p q ≅ D₊(p) ×_K D₊(q) ≅ Spec (K[x]/(A, p - 1) ⊗_K K[y]/(B, q - 1))`
(`wIso`), and the tensor product is `wChartRing = K[x, y]/(A(x), B(y), p(x) - 1, q(y) - 1)`
(`tensorEquivWChart`). Under `Γ(W p q) ≅ wChartRing` (`wChartRingEquiv`), `wEqn` is `C(x, y)`,
so the chart of `S` over `W p q` is `Spec (sChartRing A B C p q)` (`sChartIso`), and on it the
projection `S → A` is `Spec` of `sChartMap` (`sChartIso_hom_sChartMap`). -/

open TensorProduct

variable (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
  (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)

/-- The open immersion `D₊(p) ×_K D₊(q) ⟶ A × B` with image `W p q`. -/
noncomputable abbrev wι :
    pullback ((Proj.basicOpen A.grading (Ideal.Quotient.mk _ p)).ι ≫ A.toSpecK)
    ((Proj.basicOpen B.grading (Ideal.Quotient.mk _ q)).ι ≫ B.toSpecK) ⟶ prodAB A B :=
  pullback.map _ _ _ _ (Proj.basicOpen A.grading _).ι (Proj.basicOpen B.grading _).ι (𝟙 _)
    (by simp) (by simp)

instance : IsOpenImmersion (wι A B p q) := Scheme.pullback_map_isOpenImmersion ..

private theorem range_wι : Set.range (wι A B p q) = (W A B p q : Set (prodAB A B)) := by
  rw [Scheme.Pullback.range_map]
  simp

/-- `W p q ≅ D₊(p) ×_K D₊(q)`. -/
noncomputable def wPullbackIso : (W A B p q).toScheme ≅
    pullback ((Proj.basicOpen A.grading (Ideal.Quotient.mk _ p)).ι ≫ A.toSpecK)
      ((Proj.basicOpen B.grading (Ideal.Quotient.mk _ q)).ι ≫ B.toSpecK) :=
  IsOpenImmersion.isoOfRangeEq (W A B p q).ι (wι A B p q) (by
    rw [Scheme.Opens.range_ι, range_wι])

/-- `W p q ≅ Spec (K[x]/(A, p - 1) ⊗_K K[y]/(B, q - 1))`. -/
noncomputable def wIso : (W A B p q).toScheme ≅ Spec ↧(A.chartRing p ⊗[K] B.chartRing q) :=
  wPullbackIso A B p q ≪≫
    asIso (pullback.map _ _ (Spec.map (CommRingCat.ofHom (algebraMap K (A.chartRing p))))
      (Spec.map (CommRingCat.ofHom (algebraMap K (B.chartRing q))))
      (A.chartIsoSpec p hp).hom (B.chartIsoSpec q hq).hom (𝟙 _)
      (by rw [Category.comp_id, ← Iso.inv_comp_eq, A.chartIsoSpec_inv_ι_toSpecK])
      (by rw [Category.comp_id, ← Iso.inv_comp_eq, B.chartIsoSpec_inv_ι_toSpecK])) ≪≫
    pullbackSpecIso K _ _

private theorem wIso_hom_includeLeft :
    (wIso A B p hp q hq).hom ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
      (pullback.fst A.toSpecK B.toSpecK).resLE _ (W A B p q) inf_le_left ≫
        (A.chartIsoSpec p hp).hom := by
  rw [wIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, pullbackSpecIso_hom_fst,
    asIso_hom, pullback.lift_fst]
  rw [← Category.assoc]
  congr 1
  rw [← cancel_mono (Proj.basicOpen A.grading _).ι, Scheme.Hom.resLE_comp_ι, Category.assoc,
    show pullback.fst _ _ ≫ (Proj.basicOpen A.grading _).ι = wι A B p q ≫ pullback.fst _ _ from
      (pullback.lift_fst ..).symm, ← Category.assoc, wPullbackIso,
    IsOpenImmersion.isoOfRangeEq_hom_fac]

private theorem wIso_hom_includeRight :
    (wIso A B p hp q hq).hom ≫ Spec.map (CommRingCat.ofHom
      (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
        B.chartRing q →ₐ[K] A.chartRing p ⊗[K] B.chartRing q))) =
      (pullback.snd A.toSpecK B.toSpecK).resLE _ (W A B p q) inf_le_right ≫
        (B.chartIsoSpec q hq).hom := by
  rw [wIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, pullbackSpecIso_hom_snd,
    asIso_hom, pullback.lift_snd]
  rw [← Category.assoc]
  congr 1
  rw [← cancel_mono (Proj.basicOpen B.grading _).ι, Scheme.Hom.resLE_comp_ι, Category.assoc,
    show pullback.snd _ _ ≫ (Proj.basicOpen B.grading _).ι = wι A B p q ≫ pullback.snd _ _ from
      (pullback.lift_snd ..).symm, ← Category.assoc, wPullbackIso,
    IsOpenImmersion.isoOfRangeEq_hom_fac]

/-- `Γ(W p q) ≅ K[x]/(A, p - 1) ⊗_K K[y]/(B, q - 1)` in `CommRingCat`. -/
noncomputable def wRingIso :
    CommRingCat.of (A.chartRing p ⊗[K] B.chartRing q) ≅ Γ(prodAB A B, W A B p q) :=
  (Scheme.ΓSpecIso ↧(A.chartRing p ⊗[K] B.chartRing q)).symm ≪≫
    Scheme.Γ.mapIso (wIso A B p hp q hq).op ≪≫ (W A B p q).topIso

private theorem wRingIso_hom_apply (x : A.chartRing p ⊗[K] B.chartRing q) :
    (wRingIso A B p hp q hq).hom x =
    (W A B p q).topIso.hom ((wIso A B p hp q hq).hom.appTop ((Scheme.ΓSpecIso _).inv x)) := rfl

theorem wRingIso_hom_includeLeft (f : MvPolynomial (Fin (Module.finrank K M)) K)
    (hf : f.IsHomogeneous 1) :
    (wRingIso A B p hp q hq).hom
      (Algebra.TensorProduct.includeLeftRingHom (Ideal.Quotient.mk _ f)) =
      (prodAB A B).presheaf.map (homOfLE inf_le_left).op
        ((pullback.fst A.toSpecK B.toSpecK).app _ (A.ratioBy f hf p hp)) := by
  have key := congrArg (fun g ↦ (Scheme.ΓSpecIso _).inv ≫ Scheme.Hom.appTop g)
    (wIso_hom_includeLeft A B p hp q hq)
  simp only [Scheme.Hom.comp_appTop] at key
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc] at key
  rw [Scheme.Hom.resLE_appTop] at key
  have := ConcreteCategory.congr_hom key (Ideal.Quotient.mk _ f)
  rw [wRingIso_hom_apply]
  refine (congrArg (W A B p q).topIso.hom this).trans ?_
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, A.chartIsoSpec_hom_appTop p hp f hf,
    CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact (Scheme.Hom.res_app' _ _ _).symm

theorem wRingIso_hom_includeRight (f : MvPolynomial (Fin (Module.finrank K M)) K)
    (hf : f.IsHomogeneous 1) :
    (wRingIso A B p hp q hq).hom (Algebra.TensorProduct.includeRight (Ideal.Quotient.mk _ f)) =
      (prodAB A B).presheaf.map (homOfLE inf_le_right).op
        ((pullback.snd A.toSpecK B.toSpecK).app _ (B.ratioBy f hf q hq)) := by
  have key := congrArg (fun g ↦ (Scheme.ΓSpecIso _).inv ≫ Scheme.Hom.appTop g)
    (wIso_hom_includeRight A B p hp q hq)
  simp only [Scheme.Hom.comp_appTop] at key
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc] at key
  rw [Scheme.Hom.resLE_appTop] at key
  have := ConcreteCategory.congr_hom key (Ideal.Quotient.mk _ f)
  rw [wRingIso_hom_apply]
  refine (congrArg (W A B p q).topIso.hom this).trans ?_
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, B.chartIsoSpec_hom_appTop q hq f hf,
    CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact (Scheme.Hom.res_app' _ _ _).symm

/-- `C(x, y)` in `K[x]/(A, p - 1) ⊗_K K[y]/(B, q - 1)`. -/
noncomputable def tEqn : A.chartRing p ⊗[K] B.chartRing q :=
  ∑ j, Algebra.TensorProduct.includeLeftRingHom (Ideal.Quotient.mk _ (C.linForm j)) *
    Algebra.TensorProduct.includeRight (Ideal.Quotient.mk _ (X j))

theorem wRingIso_hom_tEqn :
    (wRingIso A B p hp q hq).hom (tEqn A B C p q) = wEqn A B C p hp q hq := by
  rw [tEqn, wEqn]
  refine (map_sum (wRingIso A B p hp q hq).hom.hom _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, wRingIso_hom_includeLeft A B p hp q hq _ (C.linForm_isHomogeneous j),
    wRingIso_hom_includeRight A B p hp q hq _ (isHomogeneous_X K j)]

section ChartRingEquiv

/-- The coordinate ring of the chart `W p q` of `A × B`:
`K[x, y]/(A(x), B(y), p(x) - 1, q(y) - 1)`. -/
abbrev wChartRing (A B : QuadraticForm K M) (p q : MvPolynomial (Fin (Module.finrank K M)) K) :
    Type _ :=
  MvPolynomial (Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M)) K ⧸
    Ideal.span {rename Sum.inl A.eqn, rename Sum.inr B.eqn, rename Sum.inl p - 1,
      rename Sum.inr q - 1}

/-- `K[x]/(A, p - 1) → wChartRing`, `x ↦ x`. -/
noncomputable def wChartInl : A.chartRing p →ₐ[K] wChartRing A B p q :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (rename Sum.inl)) fun a ha ↦ by
    refine (Ideal.span_le (I := RingHom.ker ((Ideal.Quotient.mkₐ K _).comp
      (rename (R := K) (Sum.inl (β := Fin (Module.finrank K M))))))).mpr ?_ ha
    rintro _ (rfl | rfl) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        map_sub, map_one] <;>
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- `K[y]/(B, q - 1) → wChartRing`, `y ↦ y`. -/
noncomputable def wChartInr : B.chartRing q →ₐ[K] wChartRing A B p q :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (rename Sum.inr)) fun a ha ↦ by
    refine (Ideal.span_le (I := RingHom.ker ((Ideal.Quotient.mkₐ K _).comp
      (rename (R := K) (Sum.inr (α := Fin (Module.finrank K M))))))).mpr ?_ ha
    rintro _ (rfl | rfl) <;>
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        map_sub, map_one] <;>
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

@[simp]
private theorem wChartInl_mk (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    wChartInl A B p q (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (rename Sum.inl f) := rfl

@[simp]
private theorem wChartInr_mk (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    wChartInr A B p q (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (rename Sum.inr f) := rfl

/-- `K[x]/(A, p - 1) ⊗_K K[y]/(B, q - 1) → wChartRing`. -/
noncomputable def tensorToWChart : A.chartRing p ⊗[K] B.chartRing q →ₐ[K] wChartRing A B p q :=
  Algebra.TensorProduct.lift (wChartInl A B p q) (wChartInr A B p q) fun _ _ ↦ Commute.all _ _

/-- The generators of `wChartRing` in the tensor product. -/
noncomputable def wChartGen :
    Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M) → A.chartRing p ⊗[K] B.chartRing q :=
  Sum.elim
    (fun i ↦ Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := A.chartRing p)
      (B := B.chartRing q) (Ideal.Quotient.mk _ (X i)))
    (fun j ↦ Algebra.TensorProduct.includeRight (R := K) (A := A.chartRing p)
      (B := B.chartRing q) (Ideal.Quotient.mk _ (X j)))

private theorem aeval_wChartGen_inl (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    aeval (wChartGen A B p q) (rename Sum.inl f) =
      Algebra.TensorProduct.includeLeft (R := K) (S := K) (B := B.chartRing q)
        (Ideal.Quotient.mk _ f) := by
  rw [aeval_rename]
  have : aeval (wChartGen A B p q ∘ Sum.inl) =
      (Algebra.TensorProduct.includeLeft (R := K) (S := K) (B := B.chartRing q)).comp
        (Ideal.Quotient.mkₐ K _) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [wChartGen]
  exact congr($this f)

private theorem aeval_wChartGen_inr (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    aeval (wChartGen A B p q) (rename Sum.inr f) =
      Algebra.TensorProduct.includeRight (R := K) (A := A.chartRing p)
        (Ideal.Quotient.mk _ f) := by
  rw [aeval_rename]
  have : aeval (wChartGen A B p q ∘ Sum.inr) =
      (Algebra.TensorProduct.includeRight (R := K) (A := A.chartRing p)).comp
        (Ideal.Quotient.mkₐ K _) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [wChartGen]
  exact congr($this f)

/-- `wChartRing → K[x]/(A, p - 1) ⊗_K K[y]/(B, q - 1)`. -/
noncomputable def wChartToTensor : wChartRing A B p q →ₐ[K] A.chartRing p ⊗[K] B.chartRing q :=
  Ideal.Quotient.liftₐ _ (aeval (wChartGen A B p q)) fun a ha ↦ by
    refine (Ideal.span_le (I := RingHom.ker (aeval (R := K) (wChartGen A B p q)))).mpr ?_ ha
    rintro _ (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
    · erw [aeval_wChartGen_inl, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (by simp) : A.eqn ∈ Ideal.span {A.eqn, p - 1}), map_zero]
    · erw [aeval_wChartGen_inr, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (by simp) : B.eqn ∈ Ideal.span {B.eqn, q - 1}), map_zero]
    · rw [show rename Sum.inl p - 1 = rename (R := K)
        (Sum.inl (β := Fin (Module.finrank K M))) (p - 1) by simp]
      erw [aeval_wChartGen_inl, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (by simp) : p - 1 ∈ Ideal.span {A.eqn, p - 1}), map_zero]
    · rw [show rename Sum.inr q - 1 = rename (R := K)
        (Sum.inr (α := Fin (Module.finrank K M))) (q - 1) by simp]
      erw [aeval_wChartGen_inr, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (by simp) : q - 1 ∈ Ideal.span {B.eqn, q - 1}), map_zero]

@[simp]
private theorem wChartToTensor_mk (f) :
    wChartToTensor A B p q (Ideal.Quotient.mk _ f) = aeval (wChartGen A B p q) f := rfl

/-- `K[x]/(A, p - 1) ⊗_K K[y]/(B, q - 1) ≃ K[x, y]/(A(x), B(y), p(x) - 1, q(y) - 1)`. -/
noncomputable def tensorEquivWChart : A.chartRing p ⊗[K] B.chartRing q ≃ₐ[K] wChartRing A B p q :=
  AlgEquiv.ofAlgHom (tensorToWChart A B p q) (wChartToTensor A B p q)
    (by
      refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
      rcases i with i | i
      · simp [wChartGen, tensorToWChart]
      · simp [wChartGen, tensorToWChart])
    (by
      refine Algebra.TensorProduct.ext (Ideal.Quotient.algHom_ext _
        (MvPolynomial.algHom_ext fun i ↦ ?_)) (Ideal.Quotient.algHom_ext _
          (MvPolynomial.algHom_ext fun i ↦ ?_))
      · simp [wChartGen, tensorToWChart]
      · simp [wChartGen, tensorToWChart])

end ChartRingEquiv

/-- `Γ(W p q) ≅ K[x, y]/(A(x), B(y), p(x) - 1, q(y) - 1)`. -/
noncomputable def wChartRingEquiv : wChartRing A B p q ≃+* Γ(prodAB A B, W A B p q) :=
  RingEquiv.ofRingHom
    ((wRingIso A B p hp q hq).hom.hom.comp (tensorEquivWChart A B p q).symm.toRingHom)
    ((tensorEquivWChart A B p q).toRingHom.comp (wRingIso A B p hp q hq).inv.hom)
    (RingHom.ext fun x ↦ by
      change (wRingIso A B p hp q hq).hom ((tensorEquivWChart A B p q).symm
        ((tensorEquivWChart A B p q) ((wRingIso A B p hp q hq).inv x))) = x
      rw [AlgEquiv.symm_apply_apply]
      exact ConcreteCategory.congr_hom (wRingIso A B p hp q hq).inv_hom_id x)
    (RingHom.ext fun x ↦ by
      change (tensorEquivWChart A B p q) ((wRingIso A B p hp q hq).inv
        ((wRingIso A B p hp q hq).hom ((tensorEquivWChart A B p q).symm x))) = x
      have := ConcreteCategory.congr_hom (wRingIso A B p hp q hq).hom_inv_id
        ((tensorEquivWChart A B p q).symm x)
      refine (congrArg (tensorEquivWChart A B p q) this).trans ?_
      exact AlgEquiv.apply_symm_apply _ _)

private theorem aeval_wChartGen_poly : aeval (wChartGen A B p q) C.poly = tEqn A B C p q := by
  rw [LinearMap.BilinForm.poly, tEqn]
  refine (map_sum (aeval (wChartGen A B p q)).toRingHom _ _).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  refine (map_mul (aeval (wChartGen A B p q)).toRingHom _ _).trans ?_
  erw [aeval_wChartGen_inl, aeval_X]
  rfl

private theorem wChartRingEquiv_poly :
    wChartRingEquiv A B p hp q hq (Ideal.Quotient.mk _ C.poly) = wEqn A B C p hp q hq := by
  change (wRingIso A B p hp q hq).hom ((tensorEquivWChart A B p q).symm _) = _
  rw [← wRingIso_hom_tEqn A B C p hp q hq, ← aeval_wChartGen_poly]
  rfl

theorem sChartRing_ideal_eq :
    Ideal.span {rename Sum.inl A.eqn, rename Sum.inr B.eqn, rename Sum.inl p - 1,
      rename Sum.inr q - 1, C.poly} =
    Ideal.span {rename Sum.inl A.eqn, rename Sum.inr B.eqn, rename Sum.inl p - 1,
      rename Sum.inr q - 1} ⊔ Ideal.span {C.poly} := by
  rw [← Ideal.span_union]
  congr 1
  ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  tauto

/-- `sChartRing ≃ wChartRing/(C(x, y))`. -/
noncomputable def sChartEquivQuot :
    sChartRing A B C p q ≃+* wChartRing A B p q ⧸ Ideal.span {Ideal.Quotient.mk _ C.poly} :=
  ((Ideal.quotEquivOfEq (sChartRing_ideal_eq A B C p q)).trans
    (DoubleQuot.quotQuotEquivQuotSup _ _).symm).trans
    (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton]))

/-- The ring of the chart of `S` over `W p q`. -/
noncomputable def sChartRingEquiv :
    sChartRing A B C p q ≃+* Γ(prodAB A B, W A B p q) ⧸
      (sIdealSheaf A B C).ideal ⟨W A B p q, isAffineOpen_W A B p hp q hq⟩ :=
  (sChartEquivQuot A B C p q).trans
    ((Ideal.quotientEquiv _ _ (wChartRingEquiv A B p hp q hq) (by
      rw [Ideal.map_span, Set.image_singleton]
      exact congrArg (fun x ↦ Ideal.span {x}) (wChartRingEquiv_poly A B C p hp q hq).symm)).trans
      (Ideal.quotEquivOfEq (sIdealSheaf_ideal_W A B C p hp q hq).symm))

theorem sChartRingEquiv_mk (g) :
    sChartRingEquiv A B C p hp q hq (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (wChartRingEquiv A B p hp q hq (Ideal.Quotient.mk _ g)) := rfl

/-- The chart `W p q` as an affine open. -/
noncomputable abbrev wAff : (prodAB A B).affineOpens := ⟨W A B p q, isAffineOpen_W A B p hp q hq⟩

instance : IsOpenImmersion ((sIdealSheaf A B C).subschemeCover.f (wAff A B p hp q hq)) :=
  (sIdealSheaf A B C).subschemeCover.map_prop _

/-- The chart of `S` over `W p q` is `Spec (sChartRing A B C p q)`. -/
noncomputable def sChartIso :
    (sToProd A B C ⁻¹ᵁ W A B p q).toScheme ≅ Spec ↧(sChartRing A B C p q) :=
  IsOpenImmersion.isoOfRangeEq (sToProd A B C ⁻¹ᵁ W A B p q).ι
    ((sIdealSheaf A B C).subschemeCover.f (wAff A B p hp q hq)) (by
      rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange,
        Scheme.IdealSheafData.opensRange_subschemeCover_map]) ≪≫
    Scheme.Spec.mapIso (sChartRingEquiv A B C p hp q hq).toCommRingCatIso.op

private theorem isoSpec_inv_wIso_hom :
    (isAffineOpen_W A B p hp q hq).isoSpec.inv ≫ (wIso A B p hp q hq).hom =
      Spec.map (wRingIso A B p hp q hq).hom := by
  apply ext_to_Spec
  simp only [Scheme.Γ_map_op]
  rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_inv_appTop]
  exact Scheme.ΓSpecIso_inv_naturality (wRingIso A B p hp q hq).hom

private theorem sChartMap_comp_sChartRingEquiv :
    CommRingCat.ofHom (sChartMap A B C p q) ≫
      CommRingCat.ofHom (sChartRingEquiv A B C p hp q hq).toRingHom =
    CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ (wRingIso A B p hp q hq).hom ≫
      CommRingCat.ofHom (Ideal.Quotient.mk _) := by
  refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : wChartRingEquiv A B p hp q hq (Ideal.Quotient.mk _ (rename Sum.inl f)) =
      (wRingIso A B p hp q hq).hom
        (Algebra.TensorProduct.includeLeftRingHom (Ideal.Quotient.mk _ f)) := by
    change (wRingIso A B p hp q hq).hom (aeval (wChartGen A B p q) (rename Sum.inl f)) = _
    rw [aeval_wChartGen_inl]
    rfl
  change sChartRingEquiv A B C p hp q hq (Ideal.Quotient.mk _ (rename Sum.inl f)) =
    Ideal.Quotient.mk _ ((wRingIso A B p hp q hq).hom
      (Algebra.TensorProduct.includeLeftRingHom (Ideal.Quotient.mk _ f)))
  rw [sChartRingEquiv_mk, h]

/-- (3) On the chart `W p q`, the projection `S → A` is `Spec` of `sChartMap`. -/
theorem sChartIso_hom_sChartMap :
    (sChartIso A B C p hp q hq).hom ≫ Spec.map (CommRingCat.ofHom (sChartMap A B C p q)) =
      (sToA A B C).resLE (Proj.basicOpen A.grading (Ideal.Quotient.mk _ p))
        (sToProd A B C ⁻¹ᵁ W A B p q) ((sToProd A B C).preimage_mono inf_le_left) ≫
        (A.chartIsoSpec p hp).hom := by
  have e1 : (pullback.fst A.toSpecK B.toSpecK).resLE _ (W A B p q) inf_le_left =
      (wIso A B p hp q hq).hom ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
          (A.chartIsoSpec p hp).inv := by
    rw [← Category.assoc, wIso_hom_includeLeft, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_mono ((A.chartIsoSpec p hp).inv ≫ (Proj.basicOpen A.grading _).ι),
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  refine Eq.trans ?_ (Scheme.Hom.resLE_comp_ι _ _).symm
  rw [sChartIso, Iso.trans_hom, Category.assoc]
  conv_rhs => rw [← IsOpenImmersion.isoOfRangeEq_hom_fac (sToProd A B C ⁻¹ᵁ W A B p q).ι
    ((sIdealSheaf A B C).subschemeCover.f (wAff A B p hp q hq)) (by
      rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange,
        Scheme.IdealSheafData.opensRange_subschemeCover_map])]
  rw [Category.assoc, cancel_epi]
  have e3 := congrArg (· ≫ pullback.fst A.toSpecK B.toSpecK)
    (Scheme.IdealSheafData.subschemeCover_map_subschemeι (sIdealSheaf A B C) (wAff A B p hp q hq))
  simp only [Category.assoc] at e3
  refine Eq.trans ?_ e3.symm
  change (Spec.map (CommRingCat.ofHom (sChartRingEquiv A B C p hp q hq).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (sChartMap A B C p q)) ≫ (A.chartIsoSpec p hp).inv ≫
        (Proj.basicOpen A.grading (Ideal.Quotient.mk _ p)).ι :
      Spec ↧(Γ(prodAB A B, W A B p q) ⧸ (sIdealSheaf A B C).ideal (wAff A B p hp q hq)) ⟶
        A.scheme) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫
      (isAffineOpen_W A B p hp q hq).isoSpec.inv ≫ (W A B p q).ι ≫ pullback.fst _ _
  rw [← Scheme.Hom.resLE_comp_ι (pullback.fst A.toSpecK B.toSpecK) (inf_le_left :
      W A B p q ≤ _), e1]
  have key : Spec.map (CommRingCat.ofHom (sChartRingEquiv A B C p hp q hq).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (sChartMap A B C p q)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫
        (isAffineOpen_W A B p hp q hq).isoSpec.inv ≫ (wIso A B p hp q hq).hom ≫
          Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
    rw [← Category.assoc ((isAffineOpen_W A B p hp q hq).isoSpec.inv), isoSpec_inv_wIso_hom,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, sChartMap_comp_sChartRingEquiv]
    simp
  calc _ = (Spec.map (CommRingCat.ofHom (sChartRingEquiv A B C p hp q hq).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (sChartMap A B C p q))) ≫ (A.chartIsoSpec p hp).inv ≫
          (Proj.basicOpen A.grading (Ideal.Quotient.mk _ p)).ι := (Category.assoc _ _ _).symm
    _ = _ := by rw [key]; simp only [Category.assoc]

/-- `includeRight` as a ring map. -/
noncomputable abbrev incR : B.chartRing q →+* A.chartRing p ⊗[K] B.chartRing q :=
  RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
    B.chartRing q →ₐ[K] A.chartRing p ⊗[K] B.chartRing q)

private theorem sChartMapB_comp_sChartRingEquiv :
    CommRingCat.ofHom (sChartMapB A B C p q) ≫
      CommRingCat.ofHom (sChartRingEquiv A B C p hp q hq).toRingHom =
    CommRingCat.ofHom (incR A B p q) ≫
      (wRingIso A B p hp q hq).hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk _) := by
  refine CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : wChartRingEquiv A B p hp q hq (Ideal.Quotient.mk _ (rename Sum.inr f)) =
      (wRingIso A B p hp q hq).hom
        (Algebra.TensorProduct.includeRight (R := K) (A := A.chartRing p)
          (Ideal.Quotient.mk _ f)) := by
    change (wRingIso A B p hp q hq).hom (aeval (wChartGen A B p q) (rename Sum.inr f)) = _
    rw [aeval_wChartGen_inr]
  change sChartRingEquiv A B C p hp q hq (Ideal.Quotient.mk _ (rename Sum.inr f)) =
    Ideal.Quotient.mk _ ((wRingIso A B p hp q hq).hom
      (Algebra.TensorProduct.includeRight (R := K) (A := A.chartRing p) (Ideal.Quotient.mk _ f)))
  rw [sChartRingEquiv_mk, h]

/-- On the chart `W p q`, the projection `S → B` is `Spec` of `sChartMapB`. -/
theorem sChartIso_hom_sChartMapB :
    (sChartIso A B C p hp q hq).hom ≫ Spec.map (CommRingCat.ofHom (sChartMapB A B C p q)) =
      (sToB A B C).resLE (Proj.basicOpen B.grading (Ideal.Quotient.mk _ q))
        (sToProd A B C ⁻¹ᵁ W A B p q) ((sToProd A B C).preimage_mono inf_le_right) ≫
        (B.chartIsoSpec q hq).hom := by
  have e1 : (pullback.snd A.toSpecK B.toSpecK).resLE _ (W A B p q) inf_le_right =
      (wIso A B p hp q hq).hom ≫
        Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
          B.chartRing q →ₐ[K] A.chartRing p ⊗[K] B.chartRing q))) ≫
          (B.chartIsoSpec q hq).inv := by
    rw [← Category.assoc, wIso_hom_includeRight, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [← cancel_mono ((B.chartIsoSpec q hq).inv ≫ (Proj.basicOpen B.grading _).ι),
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  refine Eq.trans ?_ (Scheme.Hom.resLE_comp_ι _ _).symm
  rw [sChartIso, Iso.trans_hom, Category.assoc]
  conv_rhs => rw [← IsOpenImmersion.isoOfRangeEq_hom_fac (sToProd A B C ⁻¹ᵁ W A B p q).ι
    ((sIdealSheaf A B C).subschemeCover.f (wAff A B p hp q hq)) (by
      rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange,
        Scheme.IdealSheafData.opensRange_subschemeCover_map])]
  rw [Category.assoc, cancel_epi]
  have e3 := congrArg (· ≫ pullback.snd A.toSpecK B.toSpecK)
    (Scheme.IdealSheafData.subschemeCover_map_subschemeι (sIdealSheaf A B C) (wAff A B p hp q hq))
  simp only [Category.assoc] at e3
  refine Eq.trans ?_ e3.symm
  change (Spec.map (CommRingCat.ofHom (sChartRingEquiv A B C p hp q hq).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (sChartMapB A B C p q)) ≫ (B.chartIsoSpec q hq).inv ≫
        (Proj.basicOpen B.grading (Ideal.Quotient.mk _ q)).ι :
      Spec ↧(Γ(prodAB A B, W A B p q) ⧸ (sIdealSheaf A B C).ideal (wAff A B p hp q hq)) ⟶
        B.scheme) =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫
      (isAffineOpen_W A B p hp q hq).isoSpec.inv ≫ (W A B p q).ι ≫ pullback.snd _ _
  rw [← Scheme.Hom.resLE_comp_ι (pullback.snd A.toSpecK B.toSpecK) (inf_le_right :
      W A B p q ≤ _), e1]
  have key : Spec.map (CommRingCat.ofHom (sChartRingEquiv A B C p hp q hq).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (sChartMapB A B C p q)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫
        (isAffineOpen_W A B p hp q hq).isoSpec.inv ≫ (wIso A B p hp q hq).hom ≫
          Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight :
            B.chartRing q →ₐ[K] A.chartRing p ⊗[K] B.chartRing q))) := by
    rw [← Category.assoc ((isAffineOpen_W A B p hp q hq).isoSpec.inv), isoSpec_inv_wIso_hom,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, sChartMapB_comp_sChartRingEquiv]
    simp
  calc _ = (Spec.map (CommRingCat.ofHom (sChartRingEquiv A B C p hp q hq).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (sChartMapB A B C p q))) ≫ (B.chartIsoSpec q hq).inv ≫
          (Proj.basicOpen B.grading (Ideal.Quotient.mk _ q)).ι := (Category.assoc _ _ _).symm
    _ = _ := by rw [key]; simp only [Category.assoc]

end SChartIso

end Poncelet
