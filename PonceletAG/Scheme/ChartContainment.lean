module

public import PonceletAG.Scheme.ChartData

/-! # Chart containment

Over `D(g)` with `B(v) ∣ g`, all of `S 0 B C` lies in the chart `W p q` (`sToA_preimage_le_W`). -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

namespace Poncelet

attribute [local instance] MvPolynomial.gradedAlgebra

section Containment

/-! ### Containment

On the chart `y l = 1` of `S 0 B C` over `W p (X l)`, the identity
`v = v l • y - q(y) • (c × e l)` shows that `B(v) ≡ (v l)² B(y) = 0` modulo `q(y)`
(`sChartMap_B_crossVec_mem`). So where `B(v)` is invertible, `q(y)` is too, and `S` lies in the
chart `W p q` (`sToA_preimage_le_W`). -/

open Matrix

variable (hM : Module.finrank K M = 3) (p : MvPolynomial (Fin (Module.finrank K M)) K)
  (a : Fin (Module.finrank K M) → K) (l : Fin (Module.finrank K M))

/-- The coordinate `y j` in the chart ring over `W p (X l)`. -/
noncomputable abbrev yCoordX (j : Fin (Module.finrank K M)) : sChartRing 0 B C p (X l) :=
  Ideal.Quotient.mk _ (X (Sum.inr j))

/-- The point identity in the chart ring over `y l = 1`:
`v j = v l * y j - q(y) * (c × e l) j`. -/
private theorem sChart_point (j : Fin (Module.finrank K M)) :
    sChartMap 0 B C p (X l) (crossVec C hM p a j) =
      sChartMap 0 B C p (X l) (crossVec C hM p a l) * yCoordX B C p l j -
        Ideal.Quotient.mk _ (rename Sum.inr (linOfVec a)) *
          sChartMap 0 B C p (X l) (wVec C hM p l j) := by
  set φ := sChartMap 0 B C p (X l)
  set e := finCongr hM
  let Y : Fin 3 → sChartRing 0 B C p (X l) := fun b ↦ yCoordX B C p l (e.symm b)
  let qS : Fin 3 → sChartRing 0 B C p (X l) := fun b ↦ algebraMap K _ (a (e.symm b))
  let cS : Fin 3 → sChartRing 0 B C p (X l) := fun b ↦ φ (cVec C p (e.symm b))
  have hY : Y (e l) = 1 := by
    have h₀ : Ideal.Quotient.mk (Ideal.span {rename Sum.inl Q0(K, M).eqn, rename Sum.inr B.eqn,
        rename Sum.inl p - 1, rename Sum.inr (X l) - 1, C.poly})
        (rename Sum.inr (X l) - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_sub, map_one, sub_eq_zero] at h₀
    change yCoordX B C p l ((finCongr hM).symm (finCongr hM l)) = 1
    rw [Equiv.symm_apply_apply, yCoordX, ← rename_X (R := K) Sum.inr l]
    exact h₀
  have hc : cS ⬝ᵥ Y = 0 := by
    have h₀ : Ideal.Quotient.mk (Ideal.span {rename Sum.inl Q0(K, M).eqn, rename Sum.inr B.eqn,
        rename Sum.inl p - 1, rename Sum.inr (X l) - 1, C.poly}) C.poly = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [← h₀, mk_poly, dotProduct, sum_finCongr hM]
    rfl
  have hq : qS ⬝ᵥ Y = Ideal.Quotient.mk _ (rename Sum.inr (linOfVec a)) := by
    rw [mk_rename_inr_linOfVec, dotProduct, sum_finCongr hM]
  have h := congrFun (cross_point_eq Y qS cS (e l) hY hc) (e j)
  have hv (i) : φ (crossVec C hM p a i) = (qS ⨯₃ cS) (e i) := by
    rw [crossVec, map_crossProduct]
    have h₁ : (φ ∘ fun b ↦ algebraMap K (Q0(K, M).chartRing p) (a (e.symm b))) = qS :=
      funext fun b ↦ by simp [qS, φ, sChartMap_algebraMap]
    rw [h₁]
    rfl
  have hw (i) : φ (wVec C hM p l i) = (cS ⨯₃ Pi.single (e l) 1) (e i) := by
    rw [wVec, map_crossProduct, map_comp_single]
    rfl
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hq] at h
  rw [hv, hv, hw]
  simpa [Y, e] using h

private theorem mk_rename_inr_eqn_eq_zero (q : MvPolynomial (Fin (Module.finrank K M)) K) :
    Ideal.Quotient.mk (Ideal.span {rename Sum.inl Q0(K, M).eqn, rename Sum.inr B.eqn,
      rename Sum.inl p - 1, rename Sum.inr q - 1, C.poly}) (rename Sum.inr B.eqn) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- In the chart ring over `y l = 1`, `B(v)` is a multiple of `q(y)`. -/
theorem sChartMap_B_crossVec_mem :
    sChartMap 0 B C p (X l) (aeval (crossVec C hM p a) B.eqn) ∈
      Ideal.span {Ideal.Quotient.mk _ (rename Sum.inr (linOfVec a))} := by
  refine MvPolynomial.map_aeval_mem_span (sChartMap 0 B C p (X l)) (sChartMap_algebraMap B C p _)
    B.eqn_isHomogeneous _ (yCoordX B C p l) (fun j ↦ sChartMap 0 B C p (X l) (wVec C hM p l j))
    _ _ (sChart_point B C hM p a l) ?_
  have hB : (Ideal.Quotient.mkₐ K _).comp (rename Sum.inr) = aeval (yCoordX B C p l) :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  rw [← hB]
  exact mk_rename_inr_eqn_eq_zero B C p _

/-- (Containment) Over `D(g)` with `B(v) ∣ g`, all of `S 0 B C` lies in the chart `W p q`. -/
theorem sToA_preimage_le_W (hM : Module.finrank K M = 3)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (a : Fin (Module.finrank K M) → K)
    (g : Q0(K, M).chartRing p) (hg : MvPolynomial.aeval (crossVec C hM p a) B.eqn ∣ g) :
    sToA 0 B C ⁻¹ᵁ (chartAwayι p hp g).opensRange ≤
      sToProd 0 B C ⁻¹ᵁ W 0 B p (linOfVec a) := by
  intro z hz
  obtain ⟨t, ht⟩ := hz
  rw [chartAwayι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at ht
  have hzp : sToA 0 B C z ∈ Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ p) := by
    rw [← ht]; exact Subtype.prop _
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [B.iSup_basicOpen_coord]; trivial : sToB 0 B C z ∈ _)
  have hlX := isHomogeneous_X K l
  have hzW : z ∈ sToProd 0 B C ⁻¹ᵁ W 0 B p (X l) := ⟨hzp, hl⟩
  let z₁ : (sToProd 0 B C ⁻¹ᵁ W 0 B p (X l)).toScheme := ⟨z, hzW⟩
  set w := (sChartIso 0 B C p hp (X l) hlX).hom z₁
  -- `φ g ∉ w`
  have hsq := congrArg (fun h ↦ h z₁) (sChartIso_hom_sChartMap 0 B C p hp (X l) hlX)
  have hle : sToProd 0 B C ⁻¹ᵁ W 0 B p (X l) ≤
      sToA 0 B C ⁻¹ᵁ Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ p) :=
    (sToProd 0 B C).preimage_mono inf_le_left
  have hres := congrArg (fun h ↦ h z₁) (Scheme.Hom.resLE_comp_ι (sToA 0 B C) hle)
  simp only [Scheme.Hom.comp_apply] at hsq hres
  have h₁ : (Q0(K, M).chartIsoSpec p hp).inv
      (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t) =
      (sToA 0 B C).resLE _ (sToProd 0 B C ⁻¹ᵁ W 0 B p (X l)) hle z₁ :=
    (Proj.basicOpen Q0(K, M).grading _).ι.isOpenEmbedding.injective (ht.trans hres.symm)
  have h₂ : Spec.map (CommRingCat.ofHom (sChartMap 0 B C p (X l))) w =
      Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t := by
    rw [hsq, ← h₁, Scheme.inv_hom_apply]
  have hgw : sChartMap 0 B C p (X l) g ∉ w.asIdeal := by
    have := (mem_range_Spec_away g _).mp ⟨t, h₂.symm⟩
    exact this
  -- `q(y) ∉ w`
  have hqw : Ideal.Quotient.mk _ (rename Sum.inr (linOfVec a)) ∉ w.asIdeal := by
    intro hq
    apply hgw
    obtain ⟨r, hr⟩ := hg
    rw [hr, map_mul]
    refine w.asIdeal.mul_mem_right _ ?_
    exact (Ideal.span_singleton_le_iff_mem _).mpr hq (sChartMap_B_crossVec_mem B C hM p a l)
  -- transfer to `B`
  have hsqB := congrArg (fun h ↦ h z₁) (sChartIso_hom_sChartMapB 0 B C p hp (X l) hlX)
  have hleB : sToProd 0 B C ⁻¹ᵁ W 0 B p (X l) ≤
      sToB 0 B C ⁻¹ᵁ Proj.basicOpen B.grading (Ideal.Quotient.mk _ (X l)) :=
    (sToProd 0 B C).preimage_mono inf_le_right
  have hresB := congrArg (fun h ↦ h z₁) (Scheme.Hom.resLE_comp_ι (sToB 0 B C) hleB)
  simp only [Scheme.Hom.comp_apply] at hsqB hresB
  set u := (sToB 0 B C).resLE _ (sToProd 0 B C ⁻¹ᵁ W 0 B p (X l)) hleB z₁
  have hqu : Ideal.Quotient.mk _ (linOfVec a) ∉ ((B.chartIsoSpec (X l) hlX).hom u).asIdeal := by
    rw [← hsqB]
    exact hqw
  have hzq := (B.mem_basicOpen_iff_chartIsoSpec (X l) hlX (linOfVec a)
    (linOfVec_isHomogeneous a) u).mpr hqu
  rw [hresB] at hzq
  exact ⟨hzp, hzq⟩

end Containment

end Poncelet
