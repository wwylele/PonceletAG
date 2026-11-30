module

public import PonceletAG.Scheme.ChartData

/-! # The ring model

If `chartUnit` is invertible, the chart ring of `S 0 B C` is `R[s]/(monic quadratic)`
(`exists_localModel_ring`). -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

namespace Poncelet

attribute [local instance] MvPolynomial.gradedAlgebra

section RingModelProof

open Matrix

section RingModel

variable (hM : Module.finrank K M = 3) (p : MvPolynomial (Fin (Module.finrank K M)) K)
  (a : Fin (Module.finrank K M) → K) (l : Fin (Module.finrank K M))

private theorem isUnit_chartUnit :
    IsUnit (algebraMap _ (Localization.Away (chartUnit B C hM p a l)) (chartUnit B C hM p a l)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem isUnit_crossVec_l : IsUnit (algebraMap _ (Localization.Away (chartUnit B C hM p a l))
    (crossVec C hM p a l)) := by
  have := isUnit_chartUnit B C hM p a l
  rw [chartUnit, map_mul] at this
  exact isUnit_of_mul_isUnit_right this

private theorem isUnit_B_crossVec : IsUnit
    (algebraMap _ (Localization.Away (chartUnit B C hM p a l))
    (aeval (crossVec C hM p a) B.eqn)) := by
  have := isUnit_chartUnit B C hM p a l
  rw [chartUnit, map_mul] at this
  exact isUnit_of_mul_isUnit_left this

/-- `1 / v l` in the localization. -/
noncomputable abbrev invVl : Localization.Away (chartUnit B C hM p a l) :=
  ↑(isUnit_crossVec_l B C hM p a l).unit⁻¹

/-- The line `y = (c × e l + s v) / v l`, as polynomials in `s`. -/
noncomputable def lineVec :
    Fin (Module.finrank K M) → Polynomial (Localization.Away (chartUnit B C hM p a l)) :=
  fun j ↦ Polynomial.C (algebraMap _ _ (wVec C hM p l j) * invVl B C hM p a l) +
    Polynomial.C (algebraMap _ _ (crossVec C hM p a j) * invVl B C hM p a l) * Polynomial.X

/-- `B` restricted to the line. -/
noncomputable def linePoly : Polynomial (Localization.Away (chartUnit B C hM p a l)) :=
  aeval (lineVec B C hM p a l) B.eqn

private theorem coeff_linePoly_two : (linePoly B C hM p a l).coeff 2 =
    algebraMap _ _ (aeval (crossVec C hM p a) B.eqn) * invVl B C hM p a l ^ 2 := by
  unfold linePoly lineVec
  rw [B.coeff_aeval_line_two]
  have h := B.eqn_isHomogeneous.eval₂_mul_const
    (algebraMap K (Localization.Away (chartUnit B C hM p a l)))
    (fun j ↦ algebraMap _ _ (crossVec C hM p a j)) (invVl B C hM p a l)
  rw [← aeval_def, ← aeval_def] at h
  rw [h]
  congr 1
  have := MvPolynomial.comp_aeval (R := K) (crossVec C hM p a)
    (IsScalarTower.toAlgHom K (Q0(K, M).chartRing p) (Localization.Away (chartUnit B C hM p a l)))
  exact (congr($this B.eqn)).symm

theorem isUnit_coeff_linePoly_two : IsUnit ((linePoly B C hM p a l).coeff 2) := by
  rw [coeff_linePoly_two]
  exact (isUnit_B_crossVec B C hM p a l).mul
    ((isUnit_crossVec_l B C hM p a l).unit⁻¹.isUnit.pow 2)

/-- The monic quadratic `B(line) / B(v) * (v l)²`. -/
noncomputable def lineQuadratic : Polynomial (Localization.Away (chartUnit B C hM p a l)) :=
  Polynomial.C (↑(isUnit_coeff_linePoly_two B C hM p a l).unit⁻¹ :
    Localization.Away (chartUnit B C hM p a l)) * linePoly B C hM p a l

private theorem natDegree_linePoly_le : (linePoly B C hM p a l).natDegree ≤ 2 := by
  unfold linePoly lineVec
  exact B.natDegree_aeval_line_le _ _

private theorem coeff_lineQuadratic_two : (lineQuadratic B C hM p a l).coeff 2 = 1 := by
  rw [lineQuadratic, Polynomial.coeff_C_mul, IsUnit.val_inv_mul]

theorem monic_lineQuadratic : (lineQuadratic B C hM p a l).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_linePoly_le B C hM p a l))
    (coeff_lineQuadratic_two B C hM p a l)

theorem natDegree_lineQuadratic [Nontrivial (Localization.Away (chartUnit B C hM p a l))] :
    (lineQuadratic B C hM p a l).natDegree = 2 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_linePoly_le B C hM p a l))
    (by rw [coeff_lineQuadratic_two]; exact one_ne_zero)

private theorem sum_a_wVec : ∑ j, algebraMap K (Q0(K, M).chartRing p) (a j) * wVec C hM p l j =
    crossVec C hM p a l := by
  rw [sum_finCongr hM]
  simp only [wVec, crossVec, Equiv.apply_symm_apply]
  change (fun b ↦ algebraMap K _ (a ((finCongr hM).symm b))) ⬝ᵥ _ = _
  rw [triple_product_permutation, triple_product_permutation]
  simp

private theorem sum_a_crossVec : ∑ j, algebraMap K (Q0(K, M).chartRing p)
    (a j) * crossVec C hM p a j =
    0 := by
  rw [sum_finCongr hM]
  simp only [crossVec, Equiv.apply_symm_apply]
  exact dot_self_cross _ _

theorem sum_c_wVec : ∑ j, cVec C p j * wVec C hM p l j = 0 := by
  rw [sum_finCongr hM]
  simp only [wVec, Equiv.apply_symm_apply]
  exact dot_self_cross _ _

theorem sum_c_crossVec : ∑ j, cVec C p j * crossVec C hM p a j = 0 := by
  rw [sum_finCongr hM]
  simp only [crossVec, Equiv.apply_symm_apply]
  exact dot_cross_self _ _

private theorem wVec_l : wVec C hM p l l = 0 := by
  have := dot_cross_self (fun b ↦ cVec C p ((finCongr hM).symm b))
    (Pi.single (finCongr hM l) (1 : Q0(K, M).chartRing p))
  simpa [wVec] using this

omit [FiniteDimensional K M] in
private theorem sum_C_mul_line {T : Type*} [CommRing T] (x α β : Fin (Module.finrank K M) → T) :
    ∑ j, Polynomial.C (x j) * (Polynomial.C (α j) + Polynomial.C (β j) * Polynomial.X) =
      Polynomial.C (∑ j, x j * α j) + Polynomial.C (∑ j, x j * β j) * Polynomial.X := by
  simp only [mul_add, Finset.sum_add_distrib, map_sum, map_mul, Finset.sum_mul, mul_assoc]

private theorem linePoly_eq : linePoly B C hM p a l =
    Polynomial.C ((linePoly B C hM p a l).coeff 2) * lineQuadratic B C hM p a l := by
  rw [lineQuadratic, ← mul_assoc, ← Polynomial.C_mul, IsUnit.mul_val_inv, Polynomial.C_1, one_mul]

private theorem aeval_lineVec_linOfVec :
    aeval (lineVec B C hM p a l) (linOfVec a) = 1 := by
  have h := sum_C_mul_line (fun j ↦ algebraMap K (Localization.Away (chartUnit B C hM p a l)) (a j))
    (fun j ↦ algebraMap _ _ (wVec C hM p l j) * invVl B C hM p a l)
    (fun j ↦ algebraMap _ _ (crossVec C hM p a j) * invVl B C hM p a l)
  simp only [linOfVec, map_sum, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_apply]
  refine h.trans ?_
  have e₁ : ∑ j, algebraMap K (Localization.Away (chartUnit B C hM p a l)) (a j) *
      (algebraMap _ _ (wVec C hM p l j) * invVl B C hM p a l) = 1 := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, IsScalarTower.algebraMap_apply K
      (Q0(K, M).chartRing p) (Localization.Away (chartUnit B C hM p a l)), ← map_mul,
      ← algebraMap_away_sum,
      sum_a_wVec]
    exact IsUnit.mul_val_inv _
  have e₂ : ∑ j, algebraMap K (Localization.Away (chartUnit B C hM p a l)) (a j) *
      (algebraMap _ _ (crossVec C hM p a j) * invVl B C hM p a l) = 0 := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, IsScalarTower.algebraMap_apply K
      (Q0(K, M).chartRing p) (Localization.Away (chartUnit B C hM p a l)), ← map_mul,
      ← algebraMap_away_sum,
      sum_a_crossVec, map_zero, zero_mul]
  rw [e₁, e₂]
  simp

private theorem sum_cVec_lineVec :
    ∑ j, Polynomial.C (algebraMap _ (Localization.Away (chartUnit B C hM p a l)) (cVec C p j)) *
      lineVec B C hM p a l j = 0 := by
  refine (sum_C_mul_line _ _ _).trans ?_
  have e₁ : ∑ j, algebraMap _ (Localization.Away (chartUnit B C hM p a l)) (cVec C p j) *
      (algebraMap _ _ (wVec C hM p l j) * invVl B C hM p a l) = 0 := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← map_mul,
      ← algebraMap_away_sum,
      sum_c_wVec, map_zero, zero_mul]
  have e₂ : ∑ j, algebraMap _ (Localization.Away (chartUnit B C hM p a l)) (cVec C p j) *
      (algebraMap _ _ (crossVec C hM p a j) * invVl B C hM p a l) = 0 := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, ← map_mul,
      ← algebraMap_away_sum,
      sum_c_crossVec, map_zero, zero_mul]
  rw [e₁, e₂]
  simp

/-- The images of the coordinates in `R'[s]/(f)`. -/
noncomputable def modelGen : Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M) →
    AdjoinRoot (lineQuadratic B C hM p a l) :=
  Sum.elim
    (fun i ↦ algebraMap _ _ (algebraMap (Q0(K, M).chartRing p)
      (Localization.Away (chartUnit B C hM p a l)) (Ideal.Quotient.mk _ (X i))))
    (fun j ↦ Polynomial.aeval (AdjoinRoot.root _) (lineVec B C hM p a l j))

private theorem aeval_modelGen_inl (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    aeval (modelGen B C hM p a l) (rename Sum.inl f) =
      algebraMap _ (AdjoinRoot (lineQuadratic B C hM p a l)) (algebraMap (Q0(K, M).chartRing p)
        (Localization.Away (chartUnit B C hM p a l)) (Ideal.Quotient.mk _ f)) := by
  rw [aeval_rename]
  have : aeval (modelGen B C hM p a l ∘ Sum.inl) =
      ((IsScalarTower.toAlgHom K (Localization.Away (chartUnit B C hM p a l))
        (AdjoinRoot (lineQuadratic B C hM p a l))).comp
        (IsScalarTower.toAlgHom K (Q0(K, M).chartRing p)
          (Localization.Away (chartUnit B C hM p a l)))).comp (Ideal.Quotient.mkₐ K _) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [modelGen]
  exact congr($this f)

private theorem aeval_modelGen_inr (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    aeval (modelGen B C hM p a l) (rename Sum.inr f) =
      Polynomial.aeval (AdjoinRoot.root _) (aeval (lineVec B C hM p a l) f) := by
  rw [aeval_rename]
  have := MvPolynomial.comp_aeval (R := K) (lineVec B C hM p a l)
    ((Polynomial.aeval (AdjoinRoot.root (lineQuadratic B C hM p a l))).restrictScalars K)
  exact (congr($this f)).symm

private theorem aeval_modelGen_poly : aeval (modelGen B C hM p a l) C.poly = 0 := by
  rw [LinearMap.BilinForm.poly, map_sum]
  have : ∀ j, aeval (modelGen B C hM p a l) (rename Sum.inl (C.linForm j) * X (Sum.inr j)) =
      Polynomial.aeval (AdjoinRoot.root (lineQuadratic B C hM p a l))
        (Polynomial.C (algebraMap _ (Localization.Away (chartUnit B C hM p a l)) (cVec C p j)) *
          lineVec B C hM p a l j) := fun j ↦ by
    rw [map_mul, aeval_modelGen_inl, aeval_X, map_mul, Polynomial.aeval_C]
    rfl
  simp_rw [this, ← map_sum, sum_cVec_lineVec, map_zero]

/-- The forward map `sChartRing → R'[s]/(f)`. -/
noncomputable def sChartToModel :
    sChartRing 0 B C p (linOfVec a) →ₐ[K] AdjoinRoot (lineQuadratic B C hM p a l) :=
  Ideal.Quotient.liftₐ _ (aeval (modelGen B C hM p a l)) fun x hx ↦ by
    refine (Ideal.span_le (I := RingHom.ker (aeval (R := K) (modelGen B C hM p a l)))).mpr ?_ hx
    rintro y (hy | hy | hy | hy | hy) <;> rw [hy, SetLike.mem_coe, RingHom.mem_ker]
    · simp
    · change aeval (modelGen B C hM p a l) (rename Sum.inr B.eqn) = 0
      rw [aeval_modelGen_inr]
      change Polynomial.aeval _ (linePoly B C hM p a l) = 0
      rw [linePoly_eq, map_mul, AdjoinRoot.aeval_eq (lineQuadratic B C hM p a l),
        AdjoinRoot.mk_self, mul_zero]
    · change aeval (modelGen B C hM p a l) (rename Sum.inl p - 1) = 0
      rw [map_sub, map_one, aeval_modelGen_inl, Q0(K, M).chartRing_mk_p, map_one, map_one,
        sub_self]
    · change aeval (modelGen B C hM p a l) (rename Sum.inr (linOfVec a) - 1) = 0
      rw [map_sub, map_one, aeval_modelGen_inr, aeval_lineVec_linOfVec, map_one, sub_self]
    · exact aeval_modelGen_poly B C hM p a l

private theorem sChartToModel_sChartMap (x : Q0(K, M).chartRing p) :
    sChartToModel B C hM p a l (sChartMap 0 B C p (linOfVec a) x) =
      algebraMap _ _ (algebraMap _ (Localization.Away (chartUnit B C hM p a l)) x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact aeval_modelGen_inl B C hM p a l f

/-- The coordinate `y j` in the chart ring. -/
noncomputable abbrev yCoord (j : Fin (Module.finrank K M)) : sChartRing 0 B C p (linOfVec a) :=
  Ideal.Quotient.mk _ (X (Sum.inr j))

/-- The line identity in the chart ring: `v l * y j = y l * v j + (c × e l) j`. -/
private theorem sChart_line (j : Fin (Module.finrank K M)) :
    sChartMap 0 B C p (linOfVec a) (crossVec C hM p a l) * yCoord B C p a j =
      yCoord B C p a l * sChartMap 0 B C p (linOfVec a) (crossVec C hM p a j) +
        sChartMap 0 B C p (linOfVec a) (wVec C hM p l j) := by
  set φ := sChartMap 0 B C p (linOfVec a)
  set e := finCongr hM
  let Y : Fin 3 → sChartRing 0 B C p (linOfVec a) := fun b ↦ yCoord B C p a (e.symm b)
  let qS : Fin 3 → sChartRing 0 B C p (linOfVec a) := fun b ↦ algebraMap K _ (a (e.symm b))
  let cS : Fin 3 → sChartRing 0 B C p (linOfVec a) := fun b ↦ φ (cVec C p (e.symm b))
  have hq : qS ⬝ᵥ Y = 1 := by
    have h₀ : Ideal.Quotient.mk (Ideal.span {rename Sum.inl Q0(K, M).eqn, rename Sum.inr B.eqn,
        rename Sum.inl p - 1, rename Sum.inr (linOfVec a) - 1, C.poly})
        (rename Sum.inr (linOfVec a) - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_sub, map_one, sub_eq_zero] at h₀
    rw [← h₀, mk_rename_inr_linOfVec, dotProduct, sum_finCongr hM]
  have hc : cS ⬝ᵥ Y = 0 := by
    have h₀ : Ideal.Quotient.mk (Ideal.span {rename Sum.inl Q0(K, M).eqn, rename Sum.inr B.eqn,
        rename Sum.inl p - 1, rename Sum.inr (linOfVec a) - 1, C.poly}) C.poly = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [← h₀, mk_poly, dotProduct, sum_finCongr hM]
    rfl
  have h := congrFun (cross_line_eq Y qS cS (e l) hq hc) (e j)
  have hv (i) : φ (crossVec C hM p a i) = (qS ⨯₃ cS) (e i) := by
    rw [crossVec, map_crossProduct]
    have h₁ : (φ ∘ fun b ↦ algebraMap K (Q0(K, M).chartRing p) (a (e.symm b))) = qS :=
      funext fun b ↦ by simp [qS, φ, sChartMap_algebraMap]
    rw [h₁]
    rfl
  have hw (i) : φ (wVec C hM p l i) = (cS ⨯₃ Pi.single (e l) 1) (e i) := by
    rw [wVec, map_crossProduct, map_comp_single]
    rfl
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h
  rw [hv, hv, hw]
  simpa [Y, e] using h

/-- `R' → S_g`, the localized chart map. -/
noncomputable abbrev chartKappa : Localization.Away (chartUnit B C hM p a l) →+*
    Localization.Away (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l)) :=
  Localization.awayMap (sChartMap 0 B C p (linOfVec a)) (chartUnit B C hM p a l)

private theorem chartKappa_algebraMap (x : Q0(K, M).chartRing p) :
    chartKappa B C hM p a l (algebraMap _ _ x) =
      algebraMap _ _ (sChartMap 0 B C p (linOfVec a) x) :=
  IsLocalization.map_eq _ _

private theorem chartKappa_algebraMap_K (k : K) :
    chartKappa B C hM p a l (algebraMap K _ k) = algebraMap K _ k := by
  rw [IsScalarTower.algebraMap_apply K (Q0(K, M).chartRing p), chartKappa_algebraMap,
    sChartMap_algebraMap, ← IsScalarTower.algebraMap_apply]

private theorem chartKappa_invVl :
    chartKappa B C hM p a l (invVl B C hM p a l) *
      algebraMap _ _ (sChartMap 0 B C p (linOfVec a) (crossVec C hM p a l)) = 1 := by
  rw [← chartKappa_algebraMap, ← map_mul, IsUnit.val_inv_mul, map_one]

private theorem eval₂_lineVec (j : Fin (Module.finrank K M)) :
    (lineVec B C hM p a l j).eval₂ (chartKappa B C hM p a l)
      (algebraMap _ _ (yCoord B C p a l)) = algebraMap _ _ (yCoord B C p a j) := by
  have hline := congrArg (algebraMap (sChartRing 0 B C p (linOfVec a))
    (Localization.Away (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l))))
    (sChart_line B C hM p a l j)
  rw [algebraMap_away_mul, algebraMap_away_add, algebraMap_away_mul] at hline
  have hT := chartKappa_invVl B C hM p a l
  simp only [lineVec, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, map_mul, chartKappa_algebraMap]
  linear_combination (-chartKappa B C hM p a l (invVl B C hM p a l)) * hline +
    algebraMap _ _ (yCoord B C p a j) * hT

private theorem eval₂_linePoly :
    (linePoly B C hM p a l).eval₂ (chartKappa B C hM p a l)
      (algebraMap _ _ (yCoord B C p a l)) = 0 := by
  have h₁ : (Polynomial.eval₂RingHom (chartKappa B C hM p a l)
      (algebraMap _ _ (yCoord B C p a l))).comp
      (algebraMap K (Polynomial (Localization.Away (chartUnit B C hM p a l)))) =
      algebraMap K _ := RingHom.ext fun k ↦ by
    rw [RingHom.comp_apply, Polynomial.algebraMap_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, chartKappa_algebraMap_K]
  change Polynomial.eval₂RingHom _ _ (aeval (lineVec B C hM p a l) B.eqn) = 0
  rw [aeval_def, eval₂_comp_left, h₁]
  have h₂ : (⇑(Polynomial.eval₂RingHom (chartKappa B C hM p a l)
      (algebraMap _ _ (yCoord B C p a l))) ∘ lineVec B C hM p a l) =
      fun j ↦ algebraMap _ _ (yCoord B C p a j) := funext (eval₂_lineVec B C hM p a l)
  rw [h₂, ← aeval_def]
  have h₃ : aeval (fun j ↦ algebraMap (sChartRing 0 B C p (linOfVec a))
      (Localization.Away (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l)))
      (yCoord B C p a j)) B.eqn =
      algebraMap _ _ (Ideal.Quotient.mk _ (rename Sum.inr B.eqn) :
        sChartRing 0 B C p (linOfVec a)) := by
    let φ := (IsScalarTower.toAlgHom K (sChartRing 0 B C p (linOfVec a))
      (Localization.Away (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l)))).comp
      (Ideal.Quotient.mkₐ K _)
    rw [show (fun j ↦ algebraMap (sChartRing 0 B C p (linOfVec a))
      (Localization.Away (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l)))
      (yCoord B C p a j)) = (fun z ↦ φ (X z)) ∘ Sum.inr from rfl, ← aeval_rename]
    exact (congr($(MvPolynomial.aeval_unique φ) (rename Sum.inr B.eqn))).symm
  have hB0 : Ideal.Quotient.mk (Ideal.span {rename Sum.inl Q0(K, M).eqn, rename Sum.inr B.eqn,
      rename Sum.inl p - 1, rename Sum.inr (linOfVec a) - 1, C.poly}) (rename Sum.inr B.eqn) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [h₃, hB0, algebraMap_away_zero]

theorem eval₂_lineQuadratic :
    (lineQuadratic B C hM p a l).eval₂ (chartKappa B C hM p a l)
      (algebraMap _ _ (yCoord B C p a l)) = 0 := by
  rw [lineQuadratic, Polynomial.eval₂_mul, eval₂_linePoly, mul_zero]

/-- The backward map `R'[s]/(f) → S_g`, `s ↦ y l`. -/
noncomputable def modelToSChart : AdjoinRoot (lineQuadratic B C hM p a l) →+*
    Localization.Away (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l)) :=
  AdjoinRoot.lift (chartKappa B C hM p a l) (algebraMap _ _ (yCoord B C p a l))
    (eval₂_lineQuadratic B C hM p a l)

theorem isUnit_sChartToModel_g : IsUnit (sChartToModel B C hM p a l
    (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l))) := by
  rw [sChartToModel_sChartMap]
  exact (isUnit_chartUnit B C hM p a l).map _

/-- The forward map on the localization, `S_g → R'[s]/(f)`. -/
noncomputable def sAwayToModel :
    Localization.Away (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l)) →+*
      AdjoinRoot (lineQuadratic B C hM p a l) :=
  IsLocalization.Away.lift (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l))
    (g := (sChartToModel B C hM p a l).toRingHom) (isUnit_sChartToModel_g B C hM p a l)

private theorem sAwayToModel_algebraMap (x : sChartRing 0 B C p (linOfVec a)) :
    sAwayToModel B C hM p a l (algebraMap _ _ x) = sChartToModel B C hM p a l x :=
  IsLocalization.Away.lift_eq _ _ x

theorem sAwayToModel_comp_kappa :
    (sAwayToModel B C hM p a l).comp (chartKappa B C hM p a l) =
      algebraMap _ (AdjoinRoot (lineQuadratic B C hM p a l)) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (chartUnit B C hM p a l))
    (RingHom.ext fun x ↦ ?_)
  simp only [RingHom.comp_apply]
  rw [chartKappa_algebraMap, sAwayToModel_algebraMap, sChartToModel_sChartMap]

theorem sAwayToModel_modelToSChart :
    (sAwayToModel B C hM p a l).comp (modelToSChart B C hM p a l) = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · rw [RingHom.comp_assoc, modelToSChart, AdjoinRoot.lift_comp_of, sAwayToModel_comp_kappa]
    rfl
  · rw [RingHom.comp_apply, modelToSChart, AdjoinRoot.lift_root, sAwayToModel_algebraMap,
      RingHom.id_apply]
    change aeval (modelGen B C hM p a l) (X (Sum.inr l)) = _
    rw [aeval_X]
    change Polynomial.aeval _ (lineVec B C hM p a l l) = _
    simp only [lineVec, wVec_l, map_zero, zero_mul, Polynomial.aeval_X, IsUnit.mul_val_inv,
      map_one, one_mul, zero_add]

private theorem modelToSChart_aeval_root
    (P : Polynomial (Localization.Away (chartUnit B C hM p a l))) :
    modelToSChart B C hM p a l (Polynomial.aeval (AdjoinRoot.root _) P) =
      P.eval₂ (chartKappa B C hM p a l) (algebraMap _ _ (yCoord B C p a l)) := by
  rw [AdjoinRoot.aeval_eq, modelToSChart, AdjoinRoot.lift_mk]

theorem modelToSChart_sAwayToModel :
    (modelToSChart B C hM p a l).comp (sAwayToModel B C hM p a l) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext
    (Submonoid.powers (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l))) ?_
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun k ↦ ?_) (fun i ↦ ?_))
  · simp only [RingHom.comp_apply, sAwayToModel_algebraMap, RingHom.id_apply]
    change modelToSChart B C hM p a l (aeval (modelGen B C hM p a l) (MvPolynomial.C k)) = _
    rw [aeval_C, IsScalarTower.algebraMap_apply K (Localization.Away (chartUnit B C hM p a l)),
      modelToSChart, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, chartKappa_algebraMap_K,
      IsScalarTower.algebraMap_apply K (sChartRing 0 B C p (linOfVec a))]
    rfl
  · simp only [RingHom.comp_apply, sAwayToModel_algebraMap, RingHom.id_apply]
    change modelToSChart B C hM p a l (aeval (modelGen B C hM p a l) (X i)) = _
    rw [aeval_X]
    rcases i with i | j
    · change modelToSChart B C hM p a l (AdjoinRoot.of _ _) = _
      rw [modelToSChart, AdjoinRoot.lift_of, chartKappa_algebraMap]
      congr 1
      change Ideal.Quotient.mk _ (rename Sum.inl (X i)) = _
      rw [rename_X]
    · change modelToSChart B C hM p a l (Polynomial.aeval _ _) = _
      rw [modelToSChart_aeval_root, eval₂_lineVec]

private theorem exists_localModel_ring' [Nontrivial (Localization.Away (chartUnit B C hM p a l))] :
    ∃ (f : Polynomial (Localization.Away (chartUnit B C hM p a l))), f.Monic ∧
      f.natDegree = 2 ∧ ∃ e : Localization.Away
        (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l)) ≃+* AdjoinRoot f,
        e.toRingHom.comp (Localization.awayMap (sChartMap 0 B C p (linOfVec a))
          (chartUnit B C hM p a l)) = algebraMap _ (AdjoinRoot f) :=
  ⟨lineQuadratic B C hM p a l, monic_lineQuadratic B C hM p a l,
    natDegree_lineQuadratic B C hM p a l,
    RingEquiv.ofRingHom (sAwayToModel B C hM p a l) (modelToSChart B C hM p a l)
      (sAwayToModel_modelToSChart B C hM p a l) (modelToSChart_sAwayToModel B C hM p a l),
    sAwayToModel_comp_kappa B C hM p a l⟩

end RingModel

end RingModelProof

/-- (Ring model) If `chartUnit` is invertible, the chart ring is `R[s]/(monic quadratic)`. -/
theorem exists_localModel_ring (hM : Module.finrank K M = 3)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (a : Fin (Module.finrank K M) → K)
    (l : Fin (Module.finrank K M)) [Nontrivial (Localization.Away (chartUnit B C hM p a l))] :
    ∃ (f : Polynomial (Localization.Away (chartUnit B C hM p a l))), f.Monic ∧
      f.natDegree = 2 ∧ ∃ e : Localization.Away
        (sChartMap 0 B C p (linOfVec a) (chartUnit B C hM p a l)) ≃+* AdjoinRoot f,
        e.toRingHom.comp (Localization.awayMap (sChartMap 0 B C p (linOfVec a))
          (chartUnit B C hM p a l)) = algebraMap _ (AdjoinRoot f) :=
  exists_localModel_ring' B C hM p a l

end Poncelet
