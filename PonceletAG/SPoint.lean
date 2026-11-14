module

public import PonceletAG.ConicPoint
public import PonceletAG.GenusS
public import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints

/-! # `K`-points of `S`

On the chart `V k l` of `A × B`, `S` is `Spec K[x, y]/(A(x), B(y), x k - 1, y l - 1, C(x, y))`
(`sChartIso`). A solution `(x, y)` of these equations gives the `K`-point `sKPoint` of `S`, whose
projections to `A` and `B` are the `K`-points with coordinates `x` and `y` (`sKPoint_sToA`,
`sKPoint_sToB`), and every `K`-point of `S` is of this form (`exists_eq_sKPoint`).

In projective terms, every pair `z ∈ s A B C` gives a `K`-point `sPPoint z` of `S`, with
projections `pPoint z.1` and `pPoint z.2`, and every `K`-point of `S` is one of these
(`exists_eq_sPPoint`). The closed points of `S` are exactly the points `sPt z` of these `K`-points
(`exists_sPt_eq`), and `sPt` is injective (`sPt_injective`). -/

@[expose] public section

universe u

open MvPolynomial AlgebraicGeometry CategoryTheory Limits
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

namespace Poncelet

/-! ### Points on a chart of `S` -/

section Chart

variable {k l : Fin (Module.finrank K M)} {x y : Fin (Module.finrank K M) → K}

/-- The equations of `S` on the chart `V k l` vanish at a solution `(x, y)`. -/
theorem sChartIdeal_le_ker (hx : aeval x A.eqn = 0) (hy : aeval y B.eqn = 0) (hxk : x k = 1)
    (hyl : y l = 1) (hc : eval (Sum.elim x y) C.poly = 0) :
    Ideal.span {rename Sum.inl A.eqn, rename Sum.inr B.eqn, rename Sum.inl (X k) - 1,
      rename Sum.inr (X l) - 1, C.poly} ≤ RingHom.ker (eval (Sum.elim x y)) := by
  have hx' : eval x A.eqn = 0 := by simpa [coe_aeval_eq_eval] using hx
  have hy' : eval y B.eqn = 0 := by simpa [coe_aeval_eq_eval] using hy
  rw [Ideal.span_le]
  rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
    simp [eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, hx', hy', hxk, hyl, hc]

/-- Evaluation at a solution `(x, y)` on the chart ring of `S`. -/
noncomputable def sEval (hx : aeval x A.eqn = 0) (hy : aeval y B.eqn = 0) (hxk : x k = 1)
    (hyl : y l = 1) (hc : eval (Sum.elim x y) C.poly = 0) :
    sChartRing A B C (X k) (X l) →+* K :=
  Ideal.Quotient.lift _ (eval (Sum.elim x y)) fun _ ha ↦
    sChartIdeal_le_ker A B C hx hy hxk hyl hc ha

theorem sEval_mk (hx : aeval x A.eqn = 0) (hy : aeval y B.eqn = 0) (hxk : x k = 1)
    (hyl : y l = 1) (hc : eval (Sum.elim x y) C.poly = 0) (f) :
    sEval A B C hx hy hxk hyl hc (Ideal.Quotient.mk _ f) = eval (Sum.elim x y) f :=
  Ideal.Quotient.lift_mk ..

/-- The `K`-point `(x, y)` of `S`, read on the chart `V k l`. -/
noncomputable def sKPoint (hx : aeval x A.eqn = 0) (hy : aeval y B.eqn = 0) (hxk : x k = 1)
    (hyl : y l = 1) (hc : eval (Sum.elim x y) C.poly = 0) : Spec (.of K) ⟶ S A B C :=
  Spec.map (CommRingCat.ofHom (sEval A B C hx hy hxk hyl hc)) ≫
    (sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)).inv ≫
      (sToProd A B C ⁻¹ᵁ V A B k l).ι

variable (k l) in
/-- On the chart `V k l`, the projection `S → A` is `Spec` of `sChartMap`. -/
@[reassoc]
theorem sChartIso_inv_ι_sToA :
    (sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)).inv ≫
        (sToProd A B C ⁻¹ᵁ V A B k l).ι ≫ sToA A B C =
      Spec.map (CommRingCat.ofHom (sChartMap A B C (X k) (X l))) ≫
        (A.chartIsoSpec (X k) (isHomogeneous_X K k)).inv ≫
          (Proj.basicOpen A.grading (Ideal.Quotient.mk _ (X k))).ι := by
  have e : sToProd A B C ⁻¹ᵁ V A B k l ≤
      sToA A B C ⁻¹ᵁ Proj.basicOpen A.grading (Ideal.Quotient.mk _ (X k)) :=
    (sToProd A B C).preimage_mono inf_le_left
  have h1 := sChartIso_hom_sChartMap A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)
  have h2 : (sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)).inv ≫
      (sToA A B C).resLE _ _ e = Spec.map (CommRingCat.ofHom (sChartMap A B C (X k) (X l))) ≫
        (A.chartIsoSpec (X k) (isHomogeneous_X K k)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h1.symm
  rw [← Scheme.Hom.resLE_comp_ι _ e, reassoc_of% h2]

variable (k l) in
/-- On the chart `V k l`, the projection `S → B` is `Spec` of `sChartMapB`. -/
@[reassoc]
theorem sChartIso_inv_ι_sToB :
    (sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)).inv ≫
        (sToProd A B C ⁻¹ᵁ V A B k l).ι ≫ sToB A B C =
      Spec.map (CommRingCat.ofHom (sChartMapB A B C (X k) (X l))) ≫
        (B.chartIsoSpec (X l) (isHomogeneous_X K l)).inv ≫
          (Proj.basicOpen B.grading (Ideal.Quotient.mk _ (X l))).ι := by
  have e : sToProd A B C ⁻¹ᵁ V A B k l ≤
      sToB A B C ⁻¹ᵁ Proj.basicOpen B.grading (Ideal.Quotient.mk _ (X l)) :=
    (sToProd A B C).preimage_mono inf_le_right
  have h1 := sChartIso_hom_sChartMapB A B C (X k) (isHomogeneous_X K k) (X l)
    (isHomogeneous_X K l)
  have h2 : (sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)).inv ≫
      (sToB A B C).resLE _ _ e = Spec.map (CommRingCat.ofHom (sChartMapB A B C (X k) (X l))) ≫
        (B.chartIsoSpec (X l) (isHomogeneous_X K l)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact h1.symm
  rw [← Scheme.Hom.resLE_comp_ι _ e, reassoc_of% h2]

theorem sKPoint_sToA (hx : aeval x A.eqn = 0) (hy : aeval y B.eqn = 0) (hxk : x k = 1)
    (hyl : y l = 1) (hc : eval (Sum.elim x y) C.poly = 0) :
    sKPoint A B C hx hy hxk hyl hc ≫ sToA A B C =
      A.kPoint hx k (by rw [hxk]; exact one_ne_zero) := by
  rw [sKPoint, Category.assoc, Category.assoc, sChartIso_inv_ι_sToA, ← Category.assoc,
    ← Spec.map_comp, ← A.chartEval_kPoint hx]
  congr 2
  refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun f ↦ ?_))
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [sChartMap, Ideal.quotientMap_mk, sEval_mk, QuadraticForm.chartEval_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename, Sum.elim_comp_inl, hxk, inv_one,
    one_smul]

theorem sKPoint_sToB (hx : aeval x A.eqn = 0) (hy : aeval y B.eqn = 0) (hxk : x k = 1)
    (hyl : y l = 1) (hc : eval (Sum.elim x y) C.poly = 0) :
    sKPoint A B C hx hy hxk hyl hc ≫ sToB A B C =
      B.kPoint hy l (by rw [hyl]; exact one_ne_zero) := by
  rw [sKPoint, Category.assoc, Category.assoc, sChartIso_inv_ι_sToB, ← Category.assoc,
    ← Spec.map_comp, ← B.chartEval_kPoint hy]
  congr 2
  refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun f ↦ ?_))
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [sChartMapB, Ideal.quotientMap_mk, sEval_mk, QuadraticForm.chartEval_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_rename, Sum.elim_comp_inr, hyl, inv_one,
    one_smul]

/-- **Every `K`-point of `S` is a solution on a chart.** -/
theorem exists_eq_sKPoint (t : Spec (.of K) ⟶ S A B C) (ht : t ≫ sToA A B C ≫ A.toSpecK = 𝟙 _) :
    ∃ (k l : Fin (Module.finrank K M)) (x y : Fin (Module.finrank K M) → K)
      (hx : aeval x A.eqn = 0) (hy : aeval y B.eqn = 0) (hxk : x k = 1) (hyl : y l = 1)
      (hc : eval (Sum.elim x y) C.poly = 0), t = sKPoint A B C hx hy hxk hyl hc := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_V A B).ge (trivial : sToProd A B C (t (IsLocalRing.closedPoint K)) ∈ ⊤))
  obtain ⟨l, hkl⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
  have hrange : Set.range t ⊆ Set.range (sToProd A B C ⁻¹ᵁ V A B k l).ι := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint K), Scheme.Opens.range_ι]
    exact hkl
  have hfac := IsOpenImmersion.lift_fac _ t hrange
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (IsOpenImmersion.lift _ t hrange ≫
    (sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)).hom)
  have ht' : t = Spec.map ψ ≫
      (sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)).inv ≫
        (sToProd A B C ⁻¹ᵁ V A B k l).ι := by
    rw [hψ, Category.assoc, Iso.hom_inv_id_assoc, hfac]
  -- `ψ` is a homomorphism over `K`
  have hlin (a : K) : ψ.hom (algebraMap K _ a) = a := by
    have e : Spec.map ψ ≫ ((sChartIso A B C (X k) (isHomogeneous_X K k) (X l)
        (isHomogeneous_X K l)).inv ≫ (sToProd A B C ⁻¹ᵁ V A B k l).ι ≫ sToA A B C) ≫
          A.toSpecK = 𝟙 _ := by
      rw [← ht, ht']
      simp only [Category.assoc]
    rw [sChartIso_inv_ι_sToA, Category.assoc, Category.assoc,
      QuadraticForm.chartIsoSpec_inv_ι_toSpecK, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_id] at e
    have := congr($(Spec.map_injective e).hom a)
    exact (by simpa [sChartMap] using this :
      ψ.hom (Ideal.Quotient.mk _ (MvPolynomial.C a)) = a)
  set x : Fin (Module.finrank K M) → K := fun i ↦ ψ.hom (Ideal.Quotient.mk _ (X (Sum.inl i)))
  set y : Fin (Module.finrank K M) → K := fun j ↦ ψ.hom (Ideal.Quotient.mk _ (X (Sum.inr j)))
  have hψ' : ψ.hom.comp (Ideal.Quotient.mk _) = eval (Sum.elim x y) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · rw [eval_C, RingHom.comp_apply]
      exact hlin a
    · rcases i with i | j <;> (rw [eval_X, RingHom.comp_apply]; rfl)
  have hgen {g} (hg : g ∈ ({rename Sum.inl A.eqn, rename Sum.inr B.eqn, rename Sum.inl (X k) - 1,
      rename Sum.inr (X l) - 1, C.poly} : Set _)) : eval (Sum.elim x y) g = 0 := by
    rw [← hψ', RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg),
      map_zero]
  have hx : aeval x A.eqn = 0 := by
    have := hgen (g := rename Sum.inl A.eqn) (by simp)
    simpa [eval_rename, Sum.elim_comp_inl, coe_aeval_eq_eval] using this
  have hy : aeval y B.eqn = 0 := by
    have := hgen (g := rename Sum.inr B.eqn) (by simp)
    simpa [eval_rename, Sum.elim_comp_inr, coe_aeval_eq_eval] using this
  have hxk : x k = 1 := by
    have := hgen (g := rename Sum.inl (X k) - 1) (by simp)
    simpa [sub_eq_zero] using this
  have hyl : y l = 1 := by
    have := hgen (g := rename Sum.inr (X l) - 1) (by simp)
    simpa [sub_eq_zero] using this
  have hc : eval (Sum.elim x y) C.poly = 0 := hgen (by simp)
  refine ⟨k, l, x, y, hx, hy, hxk, hyl, hc, ?_⟩
  rw [ht', sKPoint]
  congr 1
  refine congrArg Spec.map (CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext ?_))
  rw [hψ', CommRingCat.hom_ofHom]
  exact (RingHom.ext fun f ↦ (sEval_mk A B C hx hy hxk hyl hc f).symm)

end Chart

/-! ### Points with projective coordinates -/

section Projective

/-- The equation `C(x, y)` of `S` in coordinates. -/
theorem eval_poly (x y : Fin (Module.finrank K M) → K) :
    eval (Sum.elim x y) C.poly =
      ∑ j, (∑ i, C (Module.finBasis K M i) (Module.finBasis K M j) * x i) * y j := by
  simp [LinearMap.BilinForm.poly, LinearMap.BilinForm.linForm]

theorem eval_poly_smul (a b : K) (x y : Fin (Module.finrank K M) → K) :
    eval (Sum.elim (a • x) (b • y)) C.poly = a * b * eval (Sum.elim x y) C.poly := by
  simp only [eval_poly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem eval_poly_coords (v w : M) :
    eval (Sum.elim (QuadraticForm.coords K v) (QuadraticForm.coords K w)) C.poly = C v w := by
  rw [eval_poly, ← QuadraticForm.toBilin'_coords C v w, Matrix.toBilin'_apply, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.BilinForm.toMatrix_apply]
      ring

/-- Two `K`-points of `S` with the same projections are equal. -/
theorem sPoint_ext {t₁ t₂ : Spec (.of K) ⟶ S A B C} (h₁ : t₁ ≫ sToA A B C = t₂ ≫ sToA A B C)
    (h₂ : t₁ ≫ sToB A B C = t₂ ≫ sToB A B C) : t₁ = t₂ := by
  rw [← cancel_mono (sToProd A B C)]
  exact pullback.hom_ext (by simpa using h₁) (by simpa using h₂)

variable [NeZero (2 : K)] {A B C}

/-- The normalized coordinates `v / v k` of a nonzero vector. -/
noncomputable abbrev normCoords (v : M) (k : Fin (Module.finrank K M)) :
    Fin (Module.finrank K M) → K :=
  (QuadraticForm.coords K v k)⁻¹ • QuadraticForm.coords K v

theorem aeval_normCoords {Q : QuadraticForm K M} {v : M} (hv : Q v = 0)
    (k : Fin (Module.finrank K M)) : aeval (normCoords v k) Q.eqn = 0 := by
  have h := MvPolynomial.eval_smul_of_isHomogeneous Q.eqn_isHomogeneous
    (QuadraticForm.coords K v k)⁻¹ (QuadraticForm.coords K v)
  have h' : eval (QuadraticForm.coords K v) Q.eqn = 0 := by
    have := Q.aeval_coords_eqn v
    rw [hv] at this
    simpa [coe_aeval_eq_eval] using this
  have : eval (normCoords v k) Q.eqn = 0 := by rw [normCoords, h, h', mul_zero]
  simpa [coe_aeval_eq_eval] using this

omit [NeZero (2 : K)] in
theorem normCoords_self {v : M} {k : Fin (Module.finrank K M)}
    (hk : QuadraticForm.coords K v k ≠ 0) : normCoords v k k = 1 := by
  rw [normCoords, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hk]

/-- The `K`-point of `S` at a pair `z ∈ s A B C`. -/
noncomputable def sPPoint (z : s A B C) : Spec (.of K) ⟶ S A B C :=
  sKPoint A B C
    (aeval_normCoords ((A.pass_iff_rep _).mp z.2.1) (QuadraticForm.exists_coords_ne_zero
      z.1.1.rep_ne_zero).choose)
    (aeval_normCoords ((B.pass_iff_rep _).mp z.2.2.1) (QuadraticForm.exists_coords_ne_zero
      z.1.2.rep_ne_zero).choose)
    (normCoords_self (QuadraticForm.exists_coords_ne_zero z.1.1.rep_ne_zero).choose_spec)
    (normCoords_self (QuadraticForm.exists_coords_ne_zero z.1.2.rep_ne_zero).choose_spec)
    (by
      rw [eval_poly_smul, eval_poly_coords]
      have : C z.1.1.rep z.1.2.rep = 0 := by
        have h := z.2.2.2
        rw [← Projectivization.mk_rep z.1.1, ← Projectivization.mk_rep z.1.2] at h
        exact h
      rw [this, mul_zero])

theorem sPPoint_sToA (z : s A B C) : sPPoint z ≫ sToA A B C = A.pPoint z.1.1 z.2.1 := by
  rw [sPPoint, sKPoint_sToA, QuadraticForm.pPoint, QuadraticForm.kPoint_eq_kPoint_iff]
  have h := (QuadraticForm.exists_coords_ne_zero (K := K) z.1.1.rep_ne_zero).choose_spec
  exact ⟨_, h, by rw [normCoords, smul_smul, mul_inv_cancel₀ h, one_smul]⟩

theorem sPPoint_sToB (z : s A B C) : sPPoint z ≫ sToB A B C = B.pPoint z.1.2 z.2.2.1 := by
  rw [sPPoint, sKPoint_sToB, QuadraticForm.pPoint, QuadraticForm.kPoint_eq_kPoint_iff]
  have h := (QuadraticForm.exists_coords_ne_zero (K := K) z.1.2.rep_ne_zero).choose_spec
  exact ⟨_, h, by rw [normCoords, smul_smul, mul_inv_cancel₀ h, one_smul]⟩

@[reassoc (attr := simp)]
theorem sPPoint_over (z : s A B C) : sPPoint z ≫ sToA A B C ≫ A.toSpecK = 𝟙 _ := by
  rw [← Category.assoc, sPPoint_sToA, QuadraticForm.pPoint_toSpecK]

/-- **Every `K`-point of `S` is a pair of `s`.** -/
theorem exists_eq_sPPoint (t : Spec (.of K) ⟶ S A B C) (ht : t ≫ sToA A B C ≫ A.toSpecK = 𝟙 _) :
    ∃ z : s A B C, t = sPPoint z := by
  obtain ⟨k, l, x, y, hx, hy, hxk, hyl, hc, rfl⟩ := exists_eq_sKPoint A B C t ht
  set v := (Module.finBasis K M).equivFun.symm x
  set w := (Module.finBasis K M).equivFun.symm y
  have hcv : QuadraticForm.coords K v = x := (Module.finBasis K M).equivFun.apply_symm_apply x
  have hcw : QuadraticForm.coords K w = y := (Module.finBasis K M).equivFun.apply_symm_apply y
  have hvk : QuadraticForm.coords K v k ≠ 0 := by rw [hcv, hxk]; exact one_ne_zero
  have hwl : QuadraticForm.coords K w l ≠ 0 := by rw [hcw, hyl]; exact one_ne_zero
  have hv : v ≠ 0 := fun h ↦ hvk (by rw [h]; simp)
  have hw : w ≠ 0 := fun h ↦ hwl (by rw [h]; simp)
  have hA : A.pass (.mk K v hv) := by
    change A v = 0
    rw [← A.aeval_coords_eqn, hcv, hx]
  have hB : B.pass (.mk K w hw) := by
    change B w = 0
    rw [← B.aeval_coords_eqn, hcw, hy]
  have hC : C.pass (.mk K v hv) (.mk K w hw) := by
    change C v w = 0
    rw [← eval_poly_coords, hcv, hcw, hc]
  refine ⟨⟨(.mk K v hv, .mk K w hw), hA, hB, hC⟩, sPoint_ext A B C ?_ ?_⟩
  · rw [sKPoint_sToA, sPPoint_sToA, QuadraticForm.pPoint_eq_kPoint hv hA hvk,
      QuadraticForm.kPoint_eq_kPoint_iff]
    exact ⟨1, one_ne_zero, by rw [one_smul, hcv]⟩
  · rw [sKPoint_sToB, sPPoint_sToB, QuadraticForm.pPoint_eq_kPoint hw hB hwl,
      QuadraticForm.kPoint_eq_kPoint_iff]
    exact ⟨1, one_ne_zero, by rw [one_smul, hcw]⟩

/-- The point of `S` at a pair `z ∈ s A B C`. -/
noncomputable def sPt (z : s A B C) : S A B C := sPPoint z (IsLocalRing.closedPoint K)

theorem sToA_sPt (z : s A B C) :
    sToA A B C (sPt z) = A.pPoint z.1.1 z.2.1 (IsLocalRing.closedPoint K) := by
  rw [sPt, ← sPPoint_sToA]
  rfl

theorem sToB_sPt (z : s A B C) :
    sToB A B C (sPt z) = B.pPoint z.1.2 z.2.2.1 (IsLocalRing.closedPoint K) := by
  rw [sPt, ← sPPoint_sToB]
  rfl

theorem fst_eq_of_sToA_sPt_eq {z w : s A B C} (h : sToA A B C (sPt z) = sToA A B C (sPt w)) :
    z.1.1 = w.1.1 := by
  rw [sToA_sPt, sToA_sPt] at h
  exact A.eq_of_pPoint_apply_eq _ _ _ _ h

theorem snd_eq_of_sToB_sPt_eq {z w : s A B C} (h : sToB A B C (sPt z) = sToB A B C (sPt w)) :
    z.1.2 = w.1.2 := by
  rw [sToB_sPt, sToB_sPt] at h
  exact B.eq_of_pPoint_apply_eq _ _ _ _ h

theorem sPt_injective : Function.Injective (sPt (A := A) (B := B) (C := C)) := fun z w h ↦
  Subtype.ext (Prod.ext (fst_eq_of_sToA_sPt_eq (by rw [h]))
    (snd_eq_of_sToB_sPt_eq (by rw [h])))

theorem isClosed_sPt (z : s A B C) : IsClosed {sPt z} :=
  TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (sPPoint_over z)

/-- **Every closed point of `S` is a pair of `s`**: by the Nullstellensatz on a chart. -/
theorem exists_sPt_eq [IsAlgClosed K] (x : S A B C) (hx : IsClosed {x}) :
    ∃ z : s A B C, sPt z = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_V A B).ge (trivial : sToProd A B C x ∈ ⊤))
  obtain ⟨l, hkl⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
  set U := sToProd A B C ⁻¹ᵁ V A B k l
  set e := sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)
  set x' : U.toScheme := ⟨x, hkl⟩
  have hx' : U.ι x' = x := rfl
  have hcl : IsClosed {e.hom x'} := by
    have : {e.hom x'} = e.inv ⁻¹' {x'} := by
      ext q
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact Scheme.hom_inv_apply e x'
      · rintro h; rw [← h, Scheme.inv_hom_apply]
    rw [this]
    refine IsClosed.preimage e.inv.continuous ?_
    have : {x'} = U.ι ⁻¹' {x} := by
      ext q
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h ▸ hx', fun h ↦ U.ι.isOpenEmbedding.injective (h.trans hx'.symm)⟩
    rw [this]
    exact hx.preimage U.ι.continuous
  obtain ⟨ψ, hψ⟩ := PrimeSpectrum.exists_kernelPoint_eq_of_isClosed (k := K) _ hcl
  set t := Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ e.inv ≫ U.ι
  have ht : t ≫ sToA A B C ≫ A.toSpecK = 𝟙 _ := by
    simp only [t, Category.assoc]
    rw [sChartIso_inv_ι_sToA_assoc, QuadraticForm.chartIsoSpec_inv_ι_toSpecK, ← Spec.map_comp,
      ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    simp only [sChartMap, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      CommRingCat.hom_id, RingHom.id_apply]
    change ψ (Ideal.quotientMap _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C a))) = a
    rw [Ideal.quotientMap_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
    exact ψ.commutes a
  obtain ⟨z, hz⟩ := exists_eq_sPPoint t ht
  refine ⟨z, ?_⟩
  rw [sPt, ← hz]
  change U.ι (e.inv (Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint K))) = x
  have : Spec.map (CommRingCat.ofHom ψ.toRingHom) (IsLocalRing.closedPoint K) = e.hom x' := by
    rw [← hψ]
    apply PrimeSpectrum.ext
    rw [AlgHom.kernelPoint_asIdeal]
    change Ideal.comap ψ.toRingHom (IsLocalRing.maximalIdeal K) = _
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
    rfl
  rw [this, Scheme.hom_inv_apply]
  exact hx'

end Projective

end Poncelet
