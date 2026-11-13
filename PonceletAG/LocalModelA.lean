module

public import PonceletAG.Discriminant

/-! # Local charts of `S → A` for a general conic `A`

The versions of `chartAwayι`, `sAwayι` and `localModel_of_chart'` for an arbitrary conic `A`
in place of `ℙ²`: the basic open `D(g)` of the chart `D₊(p)` of `A`, the corresponding open of
`S A B C`, and the reduction of a local model of `S → A` to a ring isomorphism. -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section LocalModelAssemblyA

variable (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
  (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)

/-- The basic open `D(g)` of the chart `D₊(p) ≅ Spec K[x]/(p - 1)` of `ℙ²`, for
`g ∈ K[x]/(p - 1)`, as an open immersion `Spec (K[x]/(p - 1))_g ⟶ ℙ²`. -/
noncomputable def chartAwayιA (g : A.chartRing p) :
    Spec (.of (Localization.Away g)) ⟶ A.scheme :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ (A.chartIsoSpec p hp).inv ≫
    (Proj.basicOpen A.grading (Ideal.Quotient.mk _ p)).ι

instance (g : A.chartRing p) : IsOpenImmersion (chartAwayιA A p hp g) := by
  unfold chartAwayιA; infer_instance

variable (g : A.chartRing p)

/-- The basic open `D(g)` of the chart `W p q` of `S A B C`, as an open immersion. -/
noncomputable def sAwayιA :
    Spec (.of (Localization.Away (sChartMap A B C p q g))) ⟶ S A B C :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ (sChartIso A B C p hp q hq).inv ≫
    (sToProd A B C ⁻¹ᵁ W A B p q).ι

instance : IsOpenImmersion (sAwayιA A B C p hp q hq g) := by
  unfold sAwayιA; infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem sAwayιA_sToA : sAwayιA A B C p hp q hq g ≫ sToA A B C =
    Spec.map (CommRingCat.ofHom (R := Localization.Away g)
      (S := Localization.Away (sChartMap A B C p q g))
        (Localization.awayMap (sChartMap A B C p q) g)) ≫
      chartAwayιA A p hp g := by
  have h₁ : Spec.map (CommRingCat.ofHom (sChartMap A B C p q)) ≫ (A.chartIsoSpec p hp).inv =
      (sChartIso A B C p hp q hq).inv ≫ (sToA A B C).resLE _ (sToProd A B C ⁻¹ᵁ W A B p q)
        ((sToProd A B C).preimage_mono inf_le_left) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, sChartIso_hom_sChartMap, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have h₂ : Spec.map (CommRingCat.ofHom (R := Localization.Away g)
      (S := Localization.Away (sChartMap A B C p q g))
        (Localization.awayMap (sChartMap A B C p q) g)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) =
      Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫
        Spec.map (CommRingCat.ofHom (sChartMap A B C p q)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact IsLocalization.map_comp _
  rw [chartAwayιA]
  conv_rhs => rw [← Category.assoc, h₂, Category.assoc, reassoc_of% h₁, Scheme.Hom.resLE_comp_ι]
  rw [sAwayιA]
  simp only [Category.assoc]

theorem range_sAwayιA
    (hcont : sToA A B C ⁻¹ᵁ (chartAwayιA A p hp g).opensRange ≤ sToProd A B C ⁻¹ᵁ W A B p q) :
    Set.range (sAwayιA A B C p hp q hq g) =
      (sToA A B C ⁻¹ᵁ (chartAwayιA A p hp g).opensRange : Set (S A B C)) := by
  apply subset_antisymm
  · rintro _ ⟨w, rfl⟩
    change sToA A B C (sAwayιA A B C p hp q hq g w) ∈ Set.range (chartAwayιA A p hp g)
    rw [← Scheme.Hom.comp_apply, sAwayιA_sToA, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · intro z hz
    have hzW := hcont hz
    obtain ⟨t, ht⟩ := hz
    let z₁ : (sToProd A B C ⁻¹ᵁ W A B p q).toScheme := ⟨z, hzW⟩
    set w := (sChartIso A B C p hp q hq).hom z₁
    have hsq := congrArg (fun h ↦ h z₁) (sChartIso_hom_sChartMap A B C p hp q hq)
    have hle : sToProd A B C ⁻¹ᵁ W A B p q ≤
        sToA A B C ⁻¹ᵁ Proj.basicOpen A.grading (Ideal.Quotient.mk _ p) :=
      (sToProd A B C).preimage_mono inf_le_left
    have hres := congrArg (fun h ↦ h z₁) (Scheme.Hom.resLE_comp_ι (sToA A B C) hle)
    simp only [Scheme.Hom.comp_apply] at hsq hres
    rw [chartAwayιA, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at ht
    have h₁ : (A.chartIsoSpec p hp).inv
        (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t) =
        (sToA A B C).resLE _ (sToProd A B C ⁻¹ᵁ W A B p q) hle z₁ :=
      (Proj.basicOpen A.grading _).ι.isOpenEmbedding.injective (ht.trans hres.symm)
    have h₂ : Spec.map (CommRingCat.ofHom (sChartMap A B C p q)) w =
        Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t := by
      rw [hsq, ← h₁, Scheme.inv_hom_apply]
    have h₃ : w ∈ Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap _ (Localization.Away (sChartMap A B C p q g))))) := by
      rw [mem_range_Spec_away]
      have := (mem_range_Spec_away g _).mp ⟨t, h₂.symm⟩
      exact this
    obtain ⟨w', hw'⟩ := h₃
    refine ⟨w', ?_⟩
    rw [sAwayιA, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw', Scheme.hom_inv_apply]
    rfl

include hq in
/-- (Plumbing) If, over `D(g)`, all of `S A B C` lies in the chart `W p q`, and the chart ring
`sChartRing` localized at `g` is `R[s]/(f)` over `R = (K[x]/(p - 1))_g`, then over `D(g)` the
projection `S A B C → ℙ²` is `Spec R[s]/(f) → Spec R`. -/
theorem localModel_of_chartA
    (hcont : sToA A B C ⁻¹ᵁ (chartAwayιA A p hp g).opensRange ≤ sToProd A B C ⁻¹ᵁ W A B p q)
    (f : Polynomial (Localization.Away g))
    (e : Localization.Away (sChartMap A B C p q g) ≃+* AdjoinRoot f)
    (he : e.toRingHom.comp (Localization.awayMap (sChartMap A B C p q) g) =
      algebraMap (Localization.Away g) (AdjoinRoot f)) :
    ∃ E : Arrow.mk (sToA A B C ∣_ (chartAwayιA A p hp g).opensRange) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.Away g) (AdjoinRoot f)))),
      E.hom.right ≫ chartAwayιA A p hp g = (chartAwayιA A p hp g).opensRange.ι := by
  let Rr := IsOpenImmersion.isoOfRangeEq (chartAwayιA A p hp g).opensRange.ι (chartAwayιA A p hp g)
    (by rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange])
  let L' := IsOpenImmersion.isoOfRangeEq (sToA A B C ⁻¹ᵁ (chartAwayιA A p hp g).opensRange).ι
    (sAwayιA A B C p hp q hq g)
    (by rw [Scheme.Opens.range_ι, range_sAwayιA A B C p hp q hq g hcont])
  let E := Scheme.Spec.mapIso e.toCommRingCatIso.op
  refine ⟨Arrow.isoMk (L' ≪≫ E.symm) Rr ?_, IsOpenImmersion.isoOfRangeEq_hom_fac _ _
    (by rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange])⟩
  have hE : E.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away g) (AdjoinRoot f))) =
      Spec.map (CommRingCat.ofHom (R := Localization.Away g)
        (S := Localization.Away (sChartMap A B C p q g))
        (Localization.awayMap (sChartMap A B C p q) g)) := by
    rw [Iso.inv_comp_eq, ← he]
    exact Spec.map_comp (CommRingCat.ofHom (R := Localization.Away g)
      (S := Localization.Away (sChartMap A B C p q g))
        (Localization.awayMap (sChartMap A B C p q) g))
      (CommRingCat.ofHom (R := Localization.Away (sChartMap A B C p q g)) (S := AdjoinRoot f)
        e.toRingHom)
  rw [← cancel_mono (chartAwayιA A p hp g)]
  simp only [Iso.trans_hom, Iso.symm_hom, Arrow.mk_hom, Category.assoc]
  rw [reassoc_of% hE, ← sAwayιA_sToA A B C p hp q hq g, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, morphismRestrict_ι]

end LocalModelAssemblyA

/-! ### From `ℙ²` to `A` on charts -/

section Quot

variable (p q : MvPolynomial (Fin (Module.finrank K M)) K)

/-- The chart ring of `ℙ²` maps onto that of `A`. -/
noncomputable def chartQuot : Q0(K, M).chartRing p →ₐ[K] A.chartRing p :=
  Ideal.Quotient.factorₐ K (Ideal.span_le.mpr (by
    rintro _ (rfl | rfl)
    · simp
    · exact Ideal.subset_span (by simp)))

@[simp]
theorem chartQuot_mk (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    chartQuot A p (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f := rfl

/-- The chart ring of `S 0 B C` maps onto that of `S A B C`. -/
noncomputable def sChartQuot : sChartRing 0 B C p q →ₐ[K] sChartRing A B C p q :=
  Ideal.Quotient.factorₐ K (Ideal.span_le.mpr (by
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · simp
    all_goals exact Ideal.subset_span (by simp)))

@[simp]
theorem sChartQuot_mk (f : MvPolynomial (Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M)) K) :
    sChartQuot A B C p q (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f := rfl

theorem sChartMap_chartQuot (x : Q0(K, M).chartRing p) :
    sChartMap A B C p q (chartQuot A p x) = sChartQuot A B C p q (sChartMap 0 B C p q x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

end Quot

section ContainmentA

open Matrix

/-- (Containment) Over `D(g)` with `B(v) ∣ g`, all of `S A B C` lies in the chart `W p q`. -/
theorem sToA_preimage_le_W_A (hM : Module.finrank K M = 3)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (a : Fin (Module.finrank K M) → K)
    (g : A.chartRing p) (hg : chartQuot A p (MvPolynomial.aeval (crossVec C hM p a) B.eqn) ∣ g) :
    sToA A B C ⁻¹ᵁ (chartAwayιA A p hp g).opensRange ≤
      sToProd A B C ⁻¹ᵁ W A B p (linOfVec a) := by
  intro z hz
  obtain ⟨t, ht⟩ := hz
  rw [chartAwayιA, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at ht
  have hzp : sToA A B C z ∈ Proj.basicOpen A.grading (Ideal.Quotient.mk _ p) := by
    rw [← ht]; exact Subtype.prop _
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [B.iSup_basicOpen_coord]; trivial : sToB A B C z ∈ _)
  have hlX := isHomogeneous_X K l
  have hzW : z ∈ sToProd A B C ⁻¹ᵁ W A B p (X l) := ⟨hzp, hl⟩
  let z₁ : (sToProd A B C ⁻¹ᵁ W A B p (X l)).toScheme := ⟨z, hzW⟩
  set w := (sChartIso A B C p hp (X l) hlX).hom z₁
  -- `φ g ∉ w`
  have hsq := congrArg (fun h ↦ h z₁) (sChartIso_hom_sChartMap A B C p hp (X l) hlX)
  have hle : sToProd A B C ⁻¹ᵁ W A B p (X l) ≤
      sToA A B C ⁻¹ᵁ Proj.basicOpen A.grading (Ideal.Quotient.mk _ p) :=
    (sToProd A B C).preimage_mono inf_le_left
  have hres := congrArg (fun h ↦ h z₁) (Scheme.Hom.resLE_comp_ι (sToA A B C) hle)
  simp only [Scheme.Hom.comp_apply] at hsq hres
  have h₁ : (A.chartIsoSpec p hp).inv
      (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t) =
      (sToA A B C).resLE _ (sToProd A B C ⁻¹ᵁ W A B p (X l)) hle z₁ :=
    (Proj.basicOpen A.grading _).ι.isOpenEmbedding.injective (ht.trans hres.symm)
  have h₂ : Spec.map (CommRingCat.ofHom (sChartMap A B C p (X l))) w =
      Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t := by
    rw [hsq, ← h₁, Scheme.inv_hom_apply]
  have hgw : sChartMap A B C p (X l) g ∉ w.asIdeal := by
    have := (mem_range_Spec_away g _).mp ⟨t, h₂.symm⟩
    exact this
  -- `q(y) ∉ w`
  have hqw : Ideal.Quotient.mk _ (rename Sum.inr (linOfVec a)) ∉ w.asIdeal := by
    intro hq
    apply hgw
    obtain ⟨r, hr⟩ := hg
    rw [hr, map_mul, sChartMap_chartQuot]
    refine w.asIdeal.mul_mem_right _ ?_
    have hmem := Ideal.mem_map_of_mem (sChartQuot A B C p (X l))
      (sChartMap_B_crossVec_mem B C hM p a l)
    rw [Ideal.map_span, Set.image_singleton] at hmem
    exact (Ideal.span_singleton_le_iff_mem _).mpr hq hmem
  -- transfer to `B`
  have hsqB := congrArg (fun h ↦ h z₁) (sChartIso_hom_sChartMapB A B C p hp (X l) hlX)
  have hleB : sToProd A B C ⁻¹ᵁ W A B p (X l) ≤
      sToB A B C ⁻¹ᵁ Proj.basicOpen B.grading (Ideal.Quotient.mk _ (X l)) :=
    (sToProd A B C).preimage_mono inf_le_right
  have hresB := congrArg (fun h ↦ h z₁) (Scheme.Hom.resLE_comp_ι (sToB A B C) hleB)
  simp only [Scheme.Hom.comp_apply] at hsqB hresB
  set u := (sToB A B C).resLE _ (sToProd A B C ⁻¹ᵁ W A B p (X l)) hleB z₁
  have hqu : Ideal.Quotient.mk _ (linOfVec a) ∉ ((B.chartIsoSpec (X l) hlX).hom u).asIdeal := by
    rw [← hsqB]
    exact hqw
  have hzq := (B.mem_basicOpen_iff_chartIsoSpec (X l) hlX (linOfVec a)
    (linOfVec_isHomogeneous a) u).mpr hqu
  rw [hresB] at hzq
  exact ⟨hzp, hzq⟩

end ContainmentA

/-- Around every point of `A` there is a chart `D(ḡ)` of `D₊(x k)`, with `ḡ` the image of a
`chartUnit`. -/
theorem exists_mem_chartAwayιA [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) (z : A.scheme) :
    ∃ (k : Fin (Module.finrank K M)) (a : Fin (Module.finrank K M) → K)
      (l : Fin (Module.finrank K M)),
      z ∈ (chartAwayιA A (X k) (isHomogeneous_X K k)
        (chartQuot A (X k) (chartUnit B C hM (X k) a l))).opensRange := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [A.iSup_basicOpen_coord]; trivial : z ∈ ⨆ k, Proj.basicOpen A.grading (A.coord k))
  let z' : (Proj.basicOpen A.grading (Ideal.Quotient.mk _ (X k))).toScheme := ⟨z, hk⟩
  set P := (A.chartIsoSpec (X k) (isHomogeneous_X K k)).hom z'
  obtain ⟨a, l, h⟩ := exists_chartUnit_of_prime B C hM hB hC k
    (PrimeSpectrum.comap (chartQuot A (X k)).toRingHom P)
  refine ⟨k, a, l, ?_⟩
  obtain ⟨t, ht⟩ := (mem_range_Spec_away (chartQuot A (X k) (chartUnit B C hM (X k) a l)) P).mpr h
  refine ⟨t, ?_⟩
  rw [chartAwayιA, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ht, Scheme.hom_inv_apply]
  rfl

/-! ### A square root of the dual conic on the charts of `S → A` -/

section SquareRoot

variable (hM : Module.finrank K M = 3) (p : MvPolynomial (Fin (Module.finrank K M)) K)
  (a : Fin (Module.finrank K M) → K) (l : Fin (Module.finrank K M))

/-- In `R[s]/(f)` for a monic quadratic `f = s² + b s + c`, `(2 s + b)² = b² - 4 c`. -/
theorem AdjoinRoot.two_mul_root_add_sq {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) (hdeg : f.natDegree = 2) :
    (2 * AdjoinRoot.root f + algebraMap R _ (f.coeff 1)) ^ 2 =
      algebraMap R _ (f.coeff 1 ^ 2 - 4 * f.coeff 0) := by
  have hf' : f = Polynomial.X ^ 2 + Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 0) := by
    have := Polynomial.as_sum_range' f 3 (by omega)
    rw [this]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show f.coeff 2 = 1 by rw [← hdeg]; exact hf.coeff_natDegree]
    simp [Polynomial.C_mul_X_pow_eq_monomial.symm]
    ring
  have hρ : AdjoinRoot.root f ^ 2 + algebraMap R _ (f.coeff 1) * AdjoinRoot.root f +
      algebraMap R _ (f.coeff 0) = 0 := by
    have : Polynomial.aeval (AdjoinRoot.root f) (Polynomial.X ^ 2 +
        Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0)) = 0 := by
      rw [← hf', AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_add] using this
  rw [map_sub, map_mul, map_pow, map_ofNat (algebraMap R (AdjoinRoot f)) 4]
  linear_combination 4 * hρ

/-- Transport of `y₀² = κ₀(d)` with `d + w² D = 0` along a commutative square of rings. -/
theorem sq_add_eq_zero_of_comm {R₀ S₀ R S : Type*} [CommRing R₀] [CommRing S₀] [CommRing R]
    [CommRing S] (κ₀ : R₀ →+* S₀) (κ : R →+* S) (σ : R₀ →+* R) (ρ : S₀ →+* S)
    (hcomm : ρ.comp κ₀ = κ.comp σ) (y₀ : S₀) (d w D : R₀) (D' : R) (hy₀ : y₀ ^ 2 = κ₀ d)
    (hd : d + w ^ 2 * D = 0) (hD : σ D = D') :
    ρ y₀ ^ 2 + κ (σ w ^ 2 * D') = 0 := by
  have h := congrArg (κ.comp σ) hd
  simp only [RingHom.comp_apply, map_add, map_mul, map_pow, map_zero] at h
  have h3 : ρ y₀ ^ 2 = κ (σ d) := by
    rw [← map_pow, hy₀, ← RingHom.comp_apply, hcomm, RingHom.comp_apply]
  rw [← hD, map_mul, map_pow, h3]
  linear_combination h

/-- **A square root of `-D` on the chart `D(ḡ)` of `S → A`.** There are `y` on the chart of `S`
and a unit `w` on the chart of `A` with `y² + w² D = 0`. -/
theorem exists_sq_eq_dualPoly_A [Nontrivial (Localization.Away (chartUnit B C hM p a l))] :
    ∃ (y : Localization.Away (sChartMap A B C p (linOfVec a)
        (chartQuot A p (chartUnit B C hM p a l))))
      (w : Localization.Away (chartQuot A p (chartUnit B C hM p a l))), IsUnit w ∧
      y ^ 2 + Localization.awayMap (sChartMap A B C p (linOfVec a))
        (chartQuot A p (chartUnit B C hM p a l))
          (w ^ 2 * algebraMap (A.chartRing p) _
            (Ideal.Quotient.mk (Ideal.span {A.eqn, p - 1}) (dualPoly B C hM))) = 0 := by
  set g := chartUnit B C hM p a l
  set q := linOfVec a
  -- The localized quotient maps from `ℙ²` to `A`.
  have hσ : IsUnit ((algebraMap (A.chartRing p) (Localization.Away (chartQuot A p g))).comp
      (chartQuot A p).toRingHom g) :=
    show IsUnit (algebraMap (A.chartRing p) (Localization.Away (chartQuot A p g))
      (chartQuot A p g)) from
      IsLocalization.Away.algebraMap_isUnit _
  let σ : Localization.Away g →+* Localization.Away (chartQuot A p g) :=
    IsLocalization.Away.lift g hσ
  have hρ : IsUnit ((algebraMap (sChartRing A B C p q)
      (Localization.Away (sChartMap A B C p q (chartQuot A p g)))).comp
        (sChartQuot A B C p q).toRingHom
      (sChartMap 0 B C p q g)) := by
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ← sChartMap_chartQuot]
    exact IsLocalization.Away.algebraMap_isUnit _
  let ρ : Localization.Away (sChartMap 0 B C p q g) →+*
      Localization.Away (sChartMap A B C p q (chartQuot A p g)) :=
    IsLocalization.Away.lift (sChartMap 0 B C p q g) hρ
  have hcomm : ρ.comp (Localization.awayMap (sChartMap 0 B C p q) g) =
      (Localization.awayMap (sChartMap A B C p q) (chartQuot A p g)).comp σ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers g) (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, Localization.awayMap, IsLocalization.Away.map,
      IsLocalization.map_eq, ρ, σ, IsLocalization.Away.lift, IsLocalization.lift_eq]
    exact congrArg (algebraMap _ (Localization.Away (sChartMap A B C p q (chartQuot A p g))))
      (sChartMap_chartQuot A B C p q x).symm
  have hσD : σ (algebraMap (Q0(K, M).chartRing p) _
      (Ideal.Quotient.mk (Ideal.span {Q0(K, M).eqn, p - 1}) (dualPoly B C hM))) =
      algebraMap (A.chartRing p) (Localization.Away (chartQuot A p g))
        (Ideal.Quotient.mk (Ideal.span {A.eqn, p - 1}) (dualPoly B C hM)) := by
    simp only [σ, IsLocalization.Away.lift, IsLocalization.lift_eq]
    rfl
  -- The square root on the local model of `S 0 B C`.
  have := (monic_lineQuadratic B C hM p a l)
  obtain ⟨eS, he_def⟩ : ∃ eS, eS = RingEquiv.ofRingHom (sAwayToModel B C hM p a l)
      (modelToSChart B C hM p a l) (sAwayToModel_modelToSChart B C hM p a l)
      (modelToSChart_sAwayToModel B C hM p a l) := ⟨_, rfl⟩
  have hE (x) : eS x = sAwayToModel B C hM p a l x := by
    rw [← RingEquiv.coe_toRingHom, he_def, RingEquiv.toRingHom_ofRingHom]
  have he := sAwayToModel_comp_kappa B C hM p a l
  set y₀ := eS.symm (2 * AdjoinRoot.root (lineQuadratic B C hM p a l) +
    algebraMap _ _ ((lineQuadratic B C hM p a l).coeff 1))
  have hy₀ : y₀ ^ 2 = Localization.awayMap (sChartMap 0 B C p q) g
      ((lineQuadratic B C hM p a l).coeff 1 ^ 2 - 4 * (lineQuadratic B C hM p a l).coeff 0) := by
    apply eS.injective
    rw [map_pow, RingEquiv.apply_symm_apply,
      AdjoinRoot.two_mul_root_add_sq (monic_lineQuadratic B C hM p a l)
        (natDegree_lineQuadratic B C hM p a l)]
    rw [hE]
    exact (RingHom.congr_fun he _).symm
  obtain ⟨w, hw, hdisc⟩ := disc_lineQuadratic_eq_dualPoly B C hM p a l
  have h0 : ((lineQuadratic B C hM p a l).coeff 1 ^ 2 - 4 * (lineQuadratic B C hM p a l).coeff 0)
      + w ^ 2 * algebraMap (Q0(K, M).chartRing p) _
        (Ideal.Quotient.mk (Ideal.span {Q0(K, M).eqn, p - 1}) (dualPoly B C hM)) = 0 := by
    rw [hdisc]; ring
  exact ⟨ρ y₀, σ w, RingHom.isUnit_map σ hw,
    sq_add_eq_zero_of_comm _ _ σ ρ hcomm y₀ _ w _ _ hy₀ h0 hσD⟩
