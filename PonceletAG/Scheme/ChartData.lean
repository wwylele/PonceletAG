module

public import PonceletAG.Scheme.Chart

/-! # Local charts over `ℙ²`

Basic opens `D(g)` of the charts of `ℙ²` and of `S 0 B C` (`chartAwayι`, `sAwayι`), the reduction
of the local model to a ring isomorphism (`localModel_of_chart`), and the data used to choose the
chart (`linOfVec`, `cVec`, `crossVec`, `chartUnit`). -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

namespace Poncelet

attribute [local instance] MvPolynomial.gradedAlgebra

section LocalModelAssembly

variable (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
  (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)

/-- The basic open `D(g)` of the chart `D₊(p) ≅ Spec K[x]/(p - 1)` of `ℙ²`, for
`g ∈ K[x]/(p - 1)`, as an open immersion `Spec (K[x]/(p - 1))_g ⟶ ℙ²`. -/
noncomputable def chartAwayι (g : Q0(K, M).chartRing p) :
    Spec ↧(Localization.Away g) ⟶ Q0(K, M).scheme :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ (Q0(K, M).chartIsoSpec p hp).inv ≫
    (Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ p)).ι

instance (g : Q0(K, M).chartRing p) : IsOpenImmersion (chartAwayι p hp g) := by
  unfold chartAwayι; infer_instance

variable (g : Q0(K, M).chartRing p)

/-- The basic open `D(g)` of the chart `W p q` of `S 0 B C`, as an open immersion. -/
noncomputable def sAwayι :
    Spec ↧(Localization.Away (sChartMap 0 B C p q g)) ⟶ S 0 B C :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫ (sChartIso 0 B C p hp q hq).inv ≫
    (sToProd 0 B C ⁻¹ᵁ W 0 B p q).ι

instance : IsOpenImmersion (sAwayι B C p hp q hq g) := by
  unfold sAwayι; infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem sAwayι_sToA : sAwayι B C p hp q hq g ≫ sToA 0 B C =
    Spec.map (CommRingCat.ofHom (R := Localization.Away g)
      (S := Localization.Away (sChartMap 0 B C p q g))
        (Localization.awayMap (sChartMap 0 B C p q) g)) ≫
      chartAwayι p hp g := by
  have h₁ : Spec.map (CommRingCat.ofHom (sChartMap 0 B C p q)) ≫ (Q0(K, M).chartIsoSpec p hp).inv =
      (sChartIso 0 B C p hp q hq).inv ≫ (sToA 0 B C).resLE _ (sToProd 0 B C ⁻¹ᵁ W 0 B p q)
        ((sToProd 0 B C).preimage_mono inf_le_left) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, sChartIso_hom_sChartMap, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have h₂ : Spec.map (CommRingCat.ofHom (R := Localization.Away g)
      (S := Localization.Away (sChartMap 0 B C p q g))
        (Localization.awayMap (sChartMap 0 B C p q) g)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) =
      Spec.map (CommRingCat.ofHom (algebraMap _ _)) ≫
        Spec.map (CommRingCat.ofHom (sChartMap 0 B C p q)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact IsLocalization.map_comp _
  rw [chartAwayι]
  conv_rhs => rw [← Category.assoc, h₂, Category.assoc, reassoc_of% h₁, Scheme.Hom.resLE_comp_ι]
  rw [sAwayι]
  simp only [Category.assoc]

private theorem range_sAwayι
    (hcont : sToA 0 B C ⁻¹ᵁ (chartAwayι p hp g).opensRange ≤ sToProd 0 B C ⁻¹ᵁ W 0 B p q) :
    Set.range (sAwayι B C p hp q hq g) =
      (sToA 0 B C ⁻¹ᵁ (chartAwayι p hp g).opensRange : Set (S 0 B C)) := by
  apply subset_antisymm
  · rintro _ ⟨w, rfl⟩
    change sToA 0 B C (sAwayι B C p hp q hq g w) ∈ Set.range (chartAwayι p hp g)
    rw [← Scheme.Hom.comp_apply, sAwayι_sToA, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · intro z hz
    have hzW := hcont hz
    obtain ⟨t, ht⟩ := hz
    let z₁ : (sToProd 0 B C ⁻¹ᵁ W 0 B p q).toScheme := ⟨z, hzW⟩
    set w := (sChartIso 0 B C p hp q hq).hom z₁
    have hsq := congrArg (fun h ↦ h z₁) (sChartIso_hom_sChartMap 0 B C p hp q hq)
    have hle : sToProd 0 B C ⁻¹ᵁ W 0 B p q ≤
        sToA 0 B C ⁻¹ᵁ Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ p) :=
      (sToProd 0 B C).preimage_mono inf_le_left
    have hres := congrArg (fun h ↦ h z₁) (Scheme.Hom.resLE_comp_ι (sToA 0 B C) hle)
    simp only [Scheme.Hom.comp_apply] at hsq hres
    rw [chartAwayι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at ht
    have h₁ : (Q0(K, M).chartIsoSpec p hp).inv
        (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t) =
        (sToA 0 B C).resLE _ (sToProd 0 B C ⁻¹ᵁ W 0 B p q) hle z₁ :=
      (Proj.basicOpen Q0(K, M).grading _).ι.isOpenEmbedding.injective (ht.trans hres.symm)
    have h₂ : Spec.map (CommRingCat.ofHom (sChartMap 0 B C p q)) w =
        Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t := by
      rw [hsq, ← h₁, Scheme.inv_hom_apply]
    have h₃ : w ∈ Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap _ (Localization.Away (sChartMap 0 B C p q g))))) := by
      rw [mem_range_Spec_away]
      have := (mem_range_Spec_away g _).mp ⟨t, h₂.symm⟩
      exact this
    obtain ⟨w', hw'⟩ := h₃
    refine ⟨w', ?_⟩
    rw [sAwayι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw', Scheme.hom_inv_apply]
    rfl

include hq in
/-- (Plumbing) If, over `D(g)`, all of `S 0 B C` lies in the chart `W p q`, and the chart ring
`sChartRing` localized at `g` is `R[s]/(f)` over `R = (K[x]/(p - 1))_g`, then over `D(g)` the
projection `S 0 B C → ℙ²` is `Spec R[s]/(f) → Spec R`. -/
theorem localModel_of_chart'
    (hcont : sToA 0 B C ⁻¹ᵁ (chartAwayι p hp g).opensRange ≤ sToProd 0 B C ⁻¹ᵁ W 0 B p q)
    (f : Polynomial (Localization.Away g))
    (e : Localization.Away (sChartMap 0 B C p q g) ≃+* AdjoinRoot f)
    (he : e.toRingHom.comp (Localization.awayMap (sChartMap 0 B C p q) g) =
      algebraMap (Localization.Away g) (AdjoinRoot f)) :
    ∃ E : Arrow.mk (sToA 0 B C ∣_ (chartAwayι p hp g).opensRange) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.Away g) (AdjoinRoot f)))),
      E.hom.right ≫ chartAwayι p hp g = (chartAwayι p hp g).opensRange.ι := by
  let Rr := IsOpenImmersion.isoOfRangeEq (chartAwayι p hp g).opensRange.ι (chartAwayι p hp g)
    (by rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange])
  let L' := IsOpenImmersion.isoOfRangeEq (sToA 0 B C ⁻¹ᵁ (chartAwayι p hp g).opensRange).ι
    (sAwayι B C p hp q hq g) (by rw [Scheme.Opens.range_ι, range_sAwayι B C p hp q hq g hcont])
  let E := Scheme.Spec.mapIso e.toCommRingCatIso.op
  refine ⟨Arrow.isoMk (L' ≪≫ E.symm) Rr ?_, IsOpenImmersion.isoOfRangeEq_hom_fac _ _
    (by rw [Scheme.Opens.range_ι, Scheme.Hom.coe_opensRange])⟩
  have hE : E.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away g) (AdjoinRoot f))) =
      Spec.map (CommRingCat.ofHom (R := Localization.Away g)
        (S := Localization.Away (sChartMap 0 B C p q g))
        (Localization.awayMap (sChartMap 0 B C p q) g)) := by
    rw [Iso.inv_comp_eq, ← he]
    exact Spec.map_comp (CommRingCat.ofHom (R := Localization.Away g)
      (S := Localization.Away (sChartMap 0 B C p q g))
        (Localization.awayMap (sChartMap 0 B C p q) g))
      (CommRingCat.ofHom (R := Localization.Away (sChartMap 0 B C p q g)) (S := AdjoinRoot f)
        e.toRingHom)
  rw [← cancel_mono (chartAwayι p hp g)]
  simp only [Iso.trans_hom, Iso.symm_hom, Arrow.mk_hom, Category.assoc]
  rw [reassoc_of% hE, ← sAwayι_sToA B C p hp q hq g, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, morphismRestrict_ι]

include hq in
/-- (Plumbing) If, over `D(g)`, all of `S 0 B C` lies in the chart `W p q`, and the chart ring
`sChartRing` localized at `g` is `R[s]/(f)` over `R = (K[x]/(p - 1))_g`, then over `D(g)` the
projection `S 0 B C → ℙ²` is `Spec R[s]/(f) → Spec R`. -/
theorem localModel_of_chart
    (hcont : sToA 0 B C ⁻¹ᵁ (chartAwayι p hp g).opensRange ≤ sToProd 0 B C ⁻¹ᵁ W 0 B p q)
    (f : Polynomial (Localization.Away g))
    (e : Localization.Away (sChartMap 0 B C p q g) ≃+* AdjoinRoot f)
    (he : e.toRingHom.comp (Localization.awayMap (sChartMap 0 B C p q) g) =
      algebraMap (Localization.Away g) (AdjoinRoot f)) :
    Nonempty (Arrow.mk (sToA 0 B C ∣_ (chartAwayι p hp g).opensRange) ≅
      Arrow.mk (Spec.map (CommRingCat.ofHom
        (algebraMap (Localization.Away g) (AdjoinRoot f))))) :=
  ⟨(localModel_of_chart' B C p hp q hq g hcont f e he).choose⟩

end LocalModelAssembly

/-! ### Choosing the chart

For a linear form `p`, let `c = (C(x, e j))_j` over `K[x]/(p - 1)`, so that `C(x, y) = c ⬝ y`. For
another linear form `q = ∑ a j y j` (`linOfVec a`), the lines `C(x, ·) = 0` and `q = 0` (in the
dual plane) meet at `v = a × c`. The element `chartUnit = B(v) * v l` controls the local model:
* if it is a unit, the chart ring is `R[s]/(monic quadratic)` (`exists_localModel_ring`): the
  solutions of `q(y) = 1` and `c ⬝ y = 0` are the line `y = (c × e l + s v) / v l`, and `B`
  becomes a quadratic in `s = y l` with leading coefficient `B(v) / (v l)²`;
* if `B(v)` is a unit, `S` does not meet `q(y) = 0` (`sToA_preimage_le_W`), because of the
  identity `y × v = q (c ⬝ y) - c (q ⬝ y)`;
* around every point there are `p`, `q`, `l` making `chartUnit` nonzero (`exists_chartUnit`). -/

/-- The linear form `∑ j, a j * x j`. -/
noncomputable def linOfVec (a : Fin (Module.finrank K M) → K) :
    MvPolynomial (Fin (Module.finrank K M)) K :=
  ∑ j, MvPolynomial.C (a j) * X j

omit [FiniteDimensional K M] in
theorem linOfVec_isHomogeneous (a : Fin (Module.finrank K M) → K) :
    (linOfVec (K := K) (M := M) a).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ ↦ by
    simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K j)

/-- The linear form `C(x, ·)`, as a vector over `K[x]/(p - 1)`. -/
noncomputable def cVec (p : MvPolynomial (Fin (Module.finrank K M)) K) :
    Fin (Module.finrank K M) → Q0(K, M).chartRing p :=
  fun j ↦ Ideal.Quotient.mk _ (C.linForm j)

/-- `v = a × c`, the meeting point of the lines `∑ a j y j = 0` and `C(x, ·) = 0`. -/
noncomputable def crossVec (hM : Module.finrank K M = 3)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (a : Fin (Module.finrank K M) → K) :
    Fin (Module.finrank K M) → Q0(K, M).chartRing p :=
  fun i ↦ crossProduct (fun b ↦ algebraMap K _ (a ((finCongr hM).symm b)))
    (fun b ↦ cVec C p ((finCongr hM).symm b)) (finCongr hM i)

/-- `B(v) * v l`. -/
noncomputable def chartUnit (hM : Module.finrank K M = 3)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (a : Fin (Module.finrank K M) → K)
    (l : Fin (Module.finrank K M)) : Q0(K, M).chartRing p :=
  MvPolynomial.aeval (crossVec C hM p a) B.eqn * crossVec C hM p a l

section ChartHelpers

variable (hM : Module.finrank K M = 3) (p : MvPolynomial (Fin (Module.finrank K M)) K)
  (a : Fin (Module.finrank K M) → K) (l : Fin (Module.finrank K M))

/-- `c × e l`, the particular solution direction. -/
noncomputable def wVec : Fin (Module.finrank K M) → Q0(K, M).chartRing p :=
  fun j ↦ crossProduct (fun b ↦ cVec C p ((finCongr hM).symm b)) (Pi.single (finCongr hM l) 1)
    (finCongr hM j)

omit [FiniteDimensional K M] in
/-- Sums over `Fin (finrank K M)` as sums over `Fin 3`. -/
theorem sum_finCongr {T : Type*} [AddCommMonoid T] (f : Fin (Module.finrank K M) → T) :
    ∑ j, f j = ∑ b : Fin 3, f ((finCongr hM).symm b) :=
  ((finCongr hM).symm.sum_comp f).symm

theorem sChartMap_algebraMap (q : MvPolynomial (Fin (Module.finrank K M)) K) (k : K) :
    sChartMap 0 B C p q (algebraMap K _ k) = algebraMap K _ k := by
  rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap]
  change Ideal.Quotient.mk _ (rename Sum.inl (algebraMap K _ k)) = _
  rw [MvPolynomial.algebraMap_eq, rename_C]
  rfl

omit [FiniteDimensional K M] in
theorem mk_rename_inr_linOfVec
    (I : Ideal (MvPolynomial (Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M)) K)) :
    Ideal.Quotient.mk I (rename Sum.inr (linOfVec a)) =
      ∑ j, algebraMap K _ (a j) * Ideal.Quotient.mk I (X (Sum.inr j)) := by
  simp [linOfVec, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]

theorem mk_poly
    (I : Ideal (MvPolynomial (Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M)) K)) :
    Ideal.Quotient.mk I C.poly = ∑ j, Ideal.Quotient.mk I (rename Sum.inl (C.linForm j)) *
      Ideal.Quotient.mk I (X (Sum.inr j)) := by
  simp [LinearMap.BilinForm.poly]

end ChartHelpers

end Poncelet
