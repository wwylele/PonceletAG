module

public import PonceletAG.Scheme.ChartData
import TauCeti.Algebra.MvPolynomial.Degrees

/-! # Choosing the chart

Around every point of `ℙ²` there is a chart with `chartUnit` nonzero (`exists_chartUnit`). -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

namespace Poncelet

attribute [local instance] MvPolynomial.gradedAlgebra

section ChoiceProof

open Matrix

theorem mem_chartAwayι_of (k : Fin (Module.finrank K M)) (g : Q0(K, M).chartRing (X k))
    (y' : (Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ (X k))).toScheme)
    (hg : g ∉ ((Q0(K, M).chartIsoSpec (X k) (isHomogeneous_X K k)).hom y').asIdeal) :
    (Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ (X k))).ι y' ∈
      (chartAwayι (X k) (isHomogeneous_X K k) g).opensRange := by
  obtain ⟨t, ht⟩ := (mem_range_Spec_away g _).mpr hg
  refine ⟨t, ?_⟩
  rw [chartAwayι, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ht, Scheme.hom_inv_apply]

section Point

variable (k : Fin (Module.finrank K M)) (P : PrimeSpectrum (Q0(K, M).chartRing (X k)))

/-- The coordinates of the point `P` in its residue field. -/
noncomputable abbrev xBar : Fin (Module.finrank K M) → P.asIdeal.ResidueField :=
  fun i ↦ algebraMap (Q0(K, M).chartRing (X k)) P.asIdeal.ResidueField (Ideal.Quotient.mk _ (X i))

private theorem algebraMap_mk_eq_aeval (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    algebraMap (Q0(K, M).chartRing (X k)) P.asIdeal.ResidueField (Ideal.Quotient.mk _ f) =
      aeval (xBar k P) f := by
  have : ((IsScalarTower.toAlgHom K (Q0(K, M).chartRing (X k)) P.asIdeal.ResidueField).comp
      (Ideal.Quotient.mkₐ K _)) = aeval (xBar k P) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [xBar]
  exact congr($this f)

private theorem xBar_ne_zero : xBar k P ≠ 0 := by
  intro h
  have := congrFun h k
  simp only [xBar, Pi.zero_apply, Q0(K, M).chartRing_mk_p, map_one] at this
  exact one_ne_zero this

private theorem cVec_bar (j : Fin (Module.finrank K M)) :
    algebraMap _ P.asIdeal.ResidueField (cVec C (X k) j) =
      (xBar k P ᵥ* (LinearMap.BilinForm.toMatrix (Module.finBasis K M) C).map
        (algebraMap K _)) j := by
  rw [cVec, algebraMap_mk_eq_aeval, LinearMap.BilinForm.linForm, vecMul, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, aeval_C, aeval_X, Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, mul_comm]

private theorem cVec_bar_ne_zero (hC : C.Nondegenerate) :
    (fun j ↦ algebraMap _ P.asIdeal.ResidueField (cVec C (X k) j)) ≠ 0 := by
  intro h
  have hdet : ((LinearMap.BilinForm.toMatrix (Module.finBasis K M) C).map
      (algebraMap K P.asIdeal.ResidueField)).det ≠ 0 := by
    rw [show ((LinearMap.BilinForm.toMatrix (Module.finBasis K M) C).map
      (algebraMap K P.asIdeal.ResidueField)).det = algebraMap K _
        (LinearMap.BilinForm.toMatrix (Module.finBasis K M) C).det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).mpr
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis K M)).mp hC)
  apply hdet
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  exact ⟨xBar k P, xBar_ne_zero k P, funext fun j ↦ (cVec_bar C k P j).symm.trans
    (congrFun h j)⟩

end Point

section CrossPoly

variable {κ : Type*} [Field κ] [Algebra K κ] (hM : Module.finrank K M = 3) (c : Fin 3 → κ)

/-- `a ↦ B(a × c)`, as a polynomial in `a`. -/
noncomputable def crossPoly : MvPolynomial (Fin 3) κ :=
  aeval (fun i ↦ ((fun b ↦ (X b : MvPolynomial (Fin 3) κ)) ⨯₃ (fun b ↦ MvPolynomial.C (c b)))
    (finCongr hM i)) B.eqn

private theorem eval_crossPoly (a : Fin 3 → κ) :
    eval a (crossPoly B hM c) = aeval (fun i ↦ (a ⨯₃ c) (finCongr hM i)) B.eqn := by
  rw [crossPoly, ← coe_aeval_eq_eval]
  have := MvPolynomial.comp_aeval (R := K) (fun i ↦ ((fun b ↦ (X b : MvPolynomial (Fin 3) κ)) ⨯₃
    (fun b ↦ MvPolynomial.C (c b))) (finCongr hM i)) ((aeval a).restrictScalars K)
  refine (congr($this B.eqn)).trans ?_
  refine congrArg (fun g ↦ aeval g B.eqn) (_root_.funext fun i ↦ ?_)
  change eval a _ = _
  rw [map_crossProduct (eval a)]
  have h₁ : (⇑(MvPolynomial.eval a) ∘ fun b ↦ (X b : MvPolynomial (Fin 3) κ)) = a :=
    _root_.funext fun b ↦ by simp
  have h₂ : (⇑(MvPolynomial.eval a) ∘ fun b ↦ MvPolynomial.C (c b)) = c :=
    _root_.funext fun b ↦ by simp
  rw [h₁, h₂]

private theorem totalDegree_crossPoly_le : (crossPoly B hM c).totalDegree ≤ 2 := by
  refine (MvPolynomial.totalDegree_aeval_le (D := 1) B.eqn fun i _ ↦ ?_).trans
    (by rw [mul_one]; exact B.eqn_isHomogeneous.totalDegree_le)
  refine IsHomogeneous.totalDegree_le (n := 1) ?_
  generalize finCongr hM i = b
  have hX := isHomogeneous_X (σ := Fin 3) κ
  have hC := isHomogeneous_C (σ := Fin 3) (R := κ)
  fin_cases b <;> simp only [cross_apply, Fin.isValue] <;>
    exact (by simpa using (hX _).mul (hC _) : IsHomogeneous (X _ * MvPolynomial.C _) 1).sub
      (by simpa using (hX _).mul (hC _))

end CrossPoly

/-- On a fixed chart `D₊(x k)`, every prime has `a`, `l` with `chartUnit` outside it. -/
theorem exists_chartUnit_of_prime (hM : Module.finrank K M = 3)
    [NeZero (2 : K)] (hB : B.Nondegenerate) (hC : C.Nondegenerate) (k : Fin (Module.finrank K M))
    (P : PrimeSpectrum (Q0(K, M).chartRing (X k))) :
    ∃ (a : Fin (Module.finrank K M) → K) (l : Fin (Module.finrank K M)),
      chartUnit B C hM (X k) a l ∉ P.asIdeal := by
  set φ := algebraMap (Q0(K, M).chartRing (X k)) P.asIdeal.ResidueField
  set e := finCongr hM
  let c3 : Fin 3 → P.asIdeal.ResidueField := fun b ↦ φ (cVec C (X k) (e.symm b))
  obtain ⟨y0, hy0c, hy0B⟩ := B.exists_aeval_eqn_ne_zero hM hB P.asIdeal.ResidueField
    (fun j ↦ φ (cVec C (X k) j))
  obtain ⟨m, hm⟩ : ∃ m, c3 m ≠ 0 := by
    by_contra! h
    apply cVec_bar_ne_zero C k P hC
    funext j
    change φ (cVec C (X k) j) = 0
    have := h (e j)
    simp only [c3, Equiv.symm_apply_apply] at this
    exact this
  let y3 : Fin 3 → P.asIdeal.ResidueField := fun b ↦ y0 (e.symm b)
  have hy3c : y3 ⬝ᵥ c3 = 0 := by
    rw [dotProduct, Equiv.sum_comp e.symm (fun j ↦ y0 j * φ (cVec C (X k) j))]
    rw [← hy0c]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let a0 := y3 ⨯₃ Pi.single m 1
  have hcross : a0 ⨯₃ c3 = -(c3 m) • y3 := by
    rw [cross_cross_eq_smul_sub_smul, hy3c, zero_smul, zero_sub, single_dotProduct, one_mul,
      neg_smul]
  have hP0 : eval a0 (crossPoly B hM c3) ≠ 0 := by
    rw [eval_crossPoly, hcross]
    have h := B.eqn_isHomogeneous.eval₂_mul_const (algebraMap K P.asIdeal.ResidueField) y0
      (-(c3 m))
    rw [← aeval_def, ← aeval_def] at h
    have h' : (fun i ↦ (-(c3 m) • y3) (e i)) = fun i ↦ y0 i * -(c3 m) :=
      _root_.funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, y3, e, Equiv.symm_apply_apply]; ring
    rw [h', h]
    exact mul_ne_zero hy0B (pow_ne_zero _ (neg_ne_zero.mpr hm))
  obtain ⟨a3, ha3⟩ := MvPolynomial.exists_eval_algebraMap_ne_zero (K := K) _
    (fun h ↦ hP0 (by rw [h, map_zero])) (totalDegree_crossPoly_le B hM c3)
  rw [eval_crossPoly] at ha3
  set v3 := (algebraMap K P.asIdeal.ResidueField ∘ a3) ⨯₃ c3
  obtain ⟨l3, hl3⟩ : ∃ l3, v3 l3 ≠ 0 := by
    by_contra! h
    apply ha3
    have : (fun i ↦ v3 (e i)) = 0 := _root_.funext fun i ↦ h _
    rw [this]
    simp [QuadraticForm.eqn]
  refine ⟨a3 ∘ e, e.symm l3, ?_⟩
  rw [← Ideal.algebraMap_residueField_eq_zero]
  have hv (i) : φ (crossVec C hM (X k) (a3 ∘ e) i) = v3 (e i) := by
    rw [crossVec, map_crossProduct]
    have h₁ : (⇑φ ∘ fun b ↦ algebraMap K (Q0(K, M).chartRing (X k)) ((a3 ∘ e) (e.symm b))) =
        algebraMap K _ ∘ a3 := _root_.funext fun b ↦ by
      simp [φ, ← IsScalarTower.algebraMap_apply]
    rw [h₁]
    rfl
  have hB' : φ (aeval (crossVec C hM (X k) (a3 ∘ e)) B.eqn) = aeval (fun i ↦ v3 (e i)) B.eqn := by
    have := MvPolynomial.comp_aeval (R := K) (crossVec C hM (X k) (a3 ∘ e))
      (IsScalarTower.toAlgHom K (Q0(K, M).chartRing (X k)) P.asIdeal.ResidueField)
    refine (congr($this B.eqn)).trans ?_
    exact congrArg (fun g ↦ aeval g B.eqn) (_root_.funext hv)
  rw [chartUnit, map_mul, hB', hv, Equiv.apply_symm_apply]
  exact mul_ne_zero ha3 hl3

/-- On a fixed chart `D₊(x k)`, every point has `a`, `l` with `chartUnit` nonzero there. -/
theorem exists_chartUnit_of_mem (hM : Module.finrank K M = 3)
    [NeZero (2 : K)] (hB : B.Nondegenerate) (hC : C.Nondegenerate) (k : Fin (Module.finrank K M))
    (y' : (Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ (X k))).toScheme) :
    ∃ (a : Fin (Module.finrank K M) → K) (l : Fin (Module.finrank K M)),
      chartUnit B C hM (X k) a l ∉
        ((Q0(K, M).chartIsoSpec (X k) (isHomogeneous_X K k)).hom y').asIdeal :=
  exists_chartUnit_of_prime B C hM hB hC k _

private theorem exists_chartUnit' (hM : Module.finrank K M = 3)
    [NeZero (2 : K)] (hB : B.Nondegenerate) (hC : C.Nondegenerate) (y : Q0(K, M).scheme) :
    ∃ (k : Fin (Module.finrank K M)) (a : Fin (Module.finrank K M) → K)
      (l : Fin (Module.finrank K M)),
      y ∈ (chartAwayι (X k) (isHomogeneous_X K k) (chartUnit B C hM (X k) a l)).opensRange := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [Q0(K, M).iSup_basicOpen_coord]; trivial :
      y ∈ ⨆ k, Proj.basicOpen Q0(K, M).grading (Q0(K, M).coord k))
  let y' : (Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ (X k))).toScheme := ⟨y, hk⟩
  obtain ⟨a, l, h⟩ := exists_chartUnit_of_mem B C hM hB hC k y'
  exact ⟨k, a, l, mem_chartAwayι_of k _ y' h⟩

end ChoiceProof

/-- (Choice) Around every point of `ℙ²` there is a chart `D₊(x k)` and `a`, `l` with
`chartUnit` nonzero. -/
theorem exists_chartUnit (hM : Module.finrank K M = 3)
    [NeZero (2 : K)] (hB : B.Nondegenerate) (hC : C.Nondegenerate) (y : Q0(K, M).scheme) :
    ∃ (k : Fin (Module.finrank K M)) (a : Fin (Module.finrank K M) → K)
      (l : Fin (Module.finrank K M)),
      y ∈ (chartAwayι (X k) (isHomogeneous_X K k) (chartUnit B C hM (X k) a l)).opensRange :=
  exists_chartUnit' B C hM hB hC y

end Poncelet
