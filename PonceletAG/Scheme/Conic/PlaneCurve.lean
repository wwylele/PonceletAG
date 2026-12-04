module

public import PonceletAG.Scheme.Conic.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Genus
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
public import PonceletAG.AlgebraicGeometry.DoubleCover
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension

/-! # A conic as a plane curve

For `finrank K M = 3`, the conic `Q.scheme = Proj K[x]/(Q)` is isomorphic over `Spec K` to TauCeti's
projective plane curve `Proj K[X₀, X₁, X₂]/(G)`, where `G` is the equation of `Q` with its
variables renamed along `Fin (finrank K M) ≃ Fin 3` (`QuadraticForm.planeCurveIso`). Through this
isomorphism the theory of smooth plane curves applies to nondegenerate conics: a nondegenerate conic
is integral, smooth, of dimension one and genus zero, and its stalks at closed points are discrete
valuation rings. -/

@[expose] public section

open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization TauCeti
  TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- A field isomorphism over `K` transports the property of being a function field. -/
private theorem TauCeti.IsFunctionField.of_algEquiv {F F' : Type u} [Field F] [Field F']
    [Algebra K F]
    [Algebra K F'] (hF : IsFunctionField K F) (e : F ≃ₐ[K] F') : IsFunctionField K F' := by
  have := hF.essFiniteType
  have : Algebra.EssFiniteType K F' := .of_surjective e.toAlgHom e.surjective
  rw [isFunctionField_iff_trdeg_eq_one, ← e.trdeg_eq]
  exact hF.trdeg_eq_one

/-- An isomorphism of integral schemes over `Spec K` induces a `K`-algebra isomorphism of
function fields, by pulling back rational functions. -/
noncomputable def AlgebraicGeometry.Scheme.Iso.functionFieldAlgEquiv {X Y : Scheme.{u}}
    [X.Over (Spec ↧K)] [Y.Over (Spec ↧K)] [IsIntegral X] [IsIntegral Y] (φ : X ≅ Y)
    [φ.hom.IsOver (Spec ↧K)] : Y.functionField ≃ₐ[K] X.functionField :=
  letI := Poncelet.functionFieldAlgebra φ.hom
  AlgEquiv.ofCommutes
    { toFun := φ.hom.functionFieldMap.hom
      invFun := φ.inv.functionFieldMap.hom
      left_inv a := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
          Poncelet.functionFieldMap_congr φ.inv_hom_id, Scheme.Hom.functionFieldMap_id]
        rfl
      right_inv a := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.functionFieldMap_comp,
          Poncelet.functionFieldMap_congr φ.hom_inv_id, Scheme.Hom.functionFieldMap_id]
        rfl
      map_mul' := map_mul _
      map_add' := map_add _ }
    fun c ↦ (IsScalarTower.algebraMap_apply K Y.functionField X.functionField c).symm

namespace QuadraticForm

variable (Q : QuadraticForm K M) (hM : Module.finrank K M = 3)

/-- A conic lies over `Spec K`. -/
noncomputable instance : Q.scheme.Over (Spec ↧K) := ⟨Q.toSpecK⟩

/-- The equation of the conic, as a ternary form. -/
noncomputable abbrev planeEqn : MvPolynomial (Fin 3) K := rename (finCongr hM) Q.eqn

theorem planeEqn_isHomogeneous : (Q.planeEqn hM).IsHomogeneous 2 :=
  Q.eqn_isHomogeneous.rename_isHomogeneous

/-- The homogeneous coordinate ring of the plane curve. -/
abbrev PlaneRing : Type u :=
  MvPolynomial (Fin 3) K ⧸ (projectivePlaneCurve.ideal (Q.planeEqn_isHomogeneous hM)).toIdeal

theorem map_ideal_eq :
    Q.ideal.map (rename (finCongr hM) : _ →ₐ[K] _).toRingHom =
      (projectivePlaneCurve.ideal (Q.planeEqn_isHomogeneous hM)).toIdeal := by
  rw [projectivePlaneCurve.toIdeal_ideal, ideal, Ideal.map_span, Set.image_singleton]
  rfl

theorem map_planeIdeal_eq :
    (projectivePlaneCurve.ideal (Q.planeEqn_isHomogeneous hM)).toIdeal.map
      (rename (finCongr hM).symm : _ →ₐ[K] _).toRingHom = Q.ideal := by
  rw [projectivePlaneCurve.toIdeal_ideal, ideal, Ideal.map_span, Set.image_singleton]
  congr 2
  change rename _ (rename _ Q.eqn) = _
  rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]

/-- Renaming variables `Fin (finrank K M) ≃ Fin 3`, on homogeneous coordinate rings. -/
noncomputable def toPlaneRing : Q.grading →+*ᵍ
    (projectivePlaneCurve.ideal (Q.planeEqn_isHomogeneous hM)).quotientGrading where
  __ := Ideal.quotientMap _ (rename (finCongr hM) : _ →ₐ[K] _).toRingHom
    (Ideal.map_le_iff_le_comap.mp (Q.map_ideal_eq hM).le)
  map_mem {i x} hx := by
    obtain ⟨y, hy, rfl⟩ := Q.mem_grading_iff.mp hx
    rw [HomogeneousIdeal.quotientGrading, TauCeti.GradedAlgebra.quotientPiece_def]
    exact ⟨rename (finCongr hM) y, (mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp hy).rename_isHomogeneous), rfl⟩

/-- Renaming variables `Fin 3 ≃ Fin (finrank K M)`, on homogeneous coordinate rings. -/
noncomputable def ofPlaneRing :
    (projectivePlaneCurve.ideal (Q.planeEqn_isHomogeneous hM)).quotientGrading →+*ᵍ
      Q.grading where
  __ := Ideal.quotientMap _ (rename (finCongr hM).symm : _ →ₐ[K] _).toRingHom
    (Ideal.map_le_iff_le_comap.mp (Q.map_planeIdeal_eq hM).le)
  map_mem {i x} hx := by
    rw [HomogeneousIdeal.quotientGrading, TauCeti.GradedAlgebra.quotientPiece_def] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact Q.mem_grading_iff.mpr ⟨rename (finCongr hM).symm y, (mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp hy).rename_isHomogeneous), rfl⟩

@[simp]
private theorem toPlaneRing_mk (p : MvPolynomial (Fin (Module.finrank K M)) K) :
    Q.toPlaneRing hM (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (rename (finCongr hM) p) :=
  rfl

@[simp]
private theorem ofPlaneRing_mk (p : MvPolynomial (Fin 3) K) :
    Q.ofPlaneRing hM (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (rename (finCongr hM).symm p) :=
  rfl

theorem ofPlaneRing_comp_toPlaneRing :
    (Q.ofPlaneRing hM).comp (Q.toPlaneRing hM) = GradedRingHom.id _ := by
  refine GradedRingHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply, toPlaneRing_mk, ofPlaneRing_mk, rename_rename,
    Equiv.symm_comp_self, rename_id_apply]
  rfl

theorem toPlaneRing_comp_ofPlaneRing :
    (Q.toPlaneRing hM).comp (Q.ofPlaneRing hM) = GradedRingHom.id _ := by
  refine GradedRingHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply, ofPlaneRing_mk, toPlaneRing_mk, rename_rename,
    Equiv.self_comp_symm, rename_id_apply]
  rfl

/-- A graded ring hom with a right inverse is surjective on the irrelevant ideals. -/
theorem irrelevant_le_map_of_comp_eq_id {A B : Type*} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {𝒜 : ℕ → Submodule K A} {ℬ : ℕ → Submodule K B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (h : f.comp g = GradedRingHom.id ℬ) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map,
    HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi x hx
  have hfg : f (g x) = x := by
    rw [← GradedRingHom.comp_apply, h, GradedRingHom.id_apply]
  rw [← hfg]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi (g.map_mem hx))

/-- **The conic is a plane curve**: `Proj K[x]/(Q) ≅ Proj K[X₀, X₁, X₂]/(G)`. -/
noncomputable def planeCurveIso :
    Q.scheme ≅ projectivePlaneCurve (Q.planeEqn_isHomogeneous hM) where
  hom := Proj.map (Q.ofPlaneRing hM)
    (irrelevant_le_map_of_comp_eq_id _ _ (Q.ofPlaneRing_comp_toPlaneRing hM))
  inv := Proj.map (Q.toPlaneRing hM)
    (irrelevant_le_map_of_comp_eq_id _ _ (Q.toPlaneRing_comp_ofPlaneRing hM))
  hom_inv_id := by
    rw [← Proj.map_comp]
    convert Proj.map_id (𝒜 := Q.grading) using 2
    exact Q.ofPlaneRing_comp_toPlaneRing hM
  inv_hom_id := by
    rw [← Proj.map_comp]
    convert Proj.map_id (𝒜 :=
      (projectivePlaneCurve.ideal (Q.planeEqn_isHomogeneous hM)).quotientGrading) using 2
    exact Q.toPlaneRing_comp_ofPlaneRing hM

private theorem ofPlaneRing_algebraMap (x : K) :
    Q.ofPlaneRing hM (algebraMap K (Q.PlaneRing hM) x) = algebraMap K Q.Ring x := by
  rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, ofPlaneRing_mk,
    MvPolynomial.algebraMap_eq, rename_C]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism lies over `Spec K`. -/
@[reassoc (attr := simp)]
theorem planeCurveIso_hom_over :
    (Q.planeCurveIso hM).hom ≫
      (projectivePlaneCurve (Q.planeEqn_isHomogeneous hM) ↘ Spec ↧K) =
        Q.scheme ↘ Spec ↧K := by
  change _ = Q.toSpecK
  refine (Proj.mapAffineOpenCover _ (irrelevant_le_map_of_comp_eq_id _ _
    (Q.ofPlaneRing_comp_toPlaneRing hM))).openCover.hom_ext _ _ fun s ↦ ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f, planeCurveIso,
    HomogeneousIdeal.over_proj_quotientGrading, Proj.toSpecCoeff_def]
  rw [Proj.awayι_comp_map_assoc _ _ _ _ s.2.property, Proj.awayι_toSpecZero_assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  exact congrArg HomogeneousLocalization.mk (NumDenSameDeg.ext _ rfl
    (Q.ofPlaneRing_algebraMap hM x) (map_one (Q.ofPlaneRing hM)))

section Smooth

variable {L : Type*} [Field L] [Algebra K L]

/-- The gradient of the equation of `Q` is the polar matrix: `∂Q/∂x k (y) = ∑ j, P k j * y j`. -/
theorem aeval_pderiv_eqn (y : Fin (Module.finrank K M) → L) (k : Fin (Module.finrank K M)) :
    aeval y (pderiv k Q.eqn) = ∑ j, algebraMap K L (Q.polarMatrix k j) * y j := by
  classical
  have h (i j : Fin (Module.finrank K M)) :
      aeval y (pderiv k (C (Q.quadCoeff i j) * X i * X j)) =
        (if i = k then algebraMap K L (Q.quadCoeff i j) * y j else 0) +
          (if j = k then algebraMap K L (Q.quadCoeff i j) * y i else 0) := by
    simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_C,
      aeval_X, mul_zero, add_zero, Pi.single_apply]
    split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]; ring
  simp only [eqn, map_sum, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, polarMatrix_eq, map_add, add_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For a nondegenerate `Q`, the gradient of its equation vanishes only at `0`. -/
theorem exists_aeval_pderiv_eqn_ne_zero [NeZero (2 : K)] (hQ : Q.Nondegenerate)
    (y : Fin (Module.finrank K M) → L) (hy : y ≠ 0) :
    ∃ k, aeval y (pderiv k Q.eqn) ≠ 0 := by
  classical
  by_contra! h
  have hdet : (Q.polarMatrix.map (algebraMap K L)).det ≠ 0 := by
    rw [show (Q.polarMatrix.map (algebraMap K L)).det = algebraMap K L Q.polarMatrix.det from
      (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).mpr
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis K M)).mp hQ.polarBilin)
  refine hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy, funext fun k ↦ ?_⟩)
  rw [Pi.zero_apply, ← h k, aeval_pderiv_eqn, Matrix.mulVec, dotProduct]
  rfl

/-- The plane equation of a nondegenerate conic is nonsingular. -/
private theorem exists_aeval_pderiv_planeEqn_ne_zero [NeZero (2 : K)] (hQ : Q.Nondegenerate)
    (b : Fin 3 → L) (hb : b ≠ 0) : ∃ j, aeval b (pderiv j (Q.planeEqn hM)) ≠ 0 := by
  obtain ⟨k, hk⟩ := Q.exists_aeval_pderiv_eqn_ne_zero hQ (b ∘ finCongr hM) (fun h ↦ hb (by
    funext j
    simpa using congrFun h ((finCongr hM).symm j)))
  refine ⟨finCongr hM k, ?_⟩
  rwa [planeEqn, pderiv_rename (finCongr hM).injective, aeval_rename]

/-- The reordered conic is nonsingular. -/
theorem exists_aeval_pderiv_rename_eqn_ne_zero [NeZero (2 : K)] (hQ : Q.Nondegenerate)
    (e : Fin (Module.finrank K M) ≃ Fin 3) (b : Fin 3 → L)
    (hb : b ≠ 0) : ∃ j, aeval b (pderiv j (rename e Q.eqn)) ≠ 0 := by
  obtain ⟨k, hk⟩ := Q.exists_aeval_pderiv_eqn_ne_zero hQ (b ∘ e) (fun h ↦ hb (by
    funext j
    simpa using congrFun h (e.symm j)))
  refine ⟨e k, ?_⟩
  rwa [pderiv_rename e.injective, aeval_rename]

end Smooth

section Irreducible

variable {σ : Type*}

omit [FiniteDimensional K M] in
/-- A homogeneous polynomial of degree two with a factor `p` of degree one and no constant term
has the other factor also without constant term. -/
private theorem isHomogeneous_of_mul_eq_aux {G p q : MvPolynomial σ K} (hG : G.IsHomogeneous 2)
    (hpq : G = p * q) (hp : p.IsHomogeneous 1) (hp0 : p ≠ 0) (hq : q.totalDegree ≤ 1) :
    q.IsHomogeneous 1 := by
  classical
  have hq' : q = homogeneousComponent 1 q + C (q.coeff 0) := by
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [← homogeneousComponent_zero, add_comm]
    rcases Nat.lt_or_ge q.totalDegree 1 with h | h
    · rw [show q.totalDegree = 0 by omega, homogeneousComponent_eq_zero _ _ (by omega)]
      simp
    · rw [show q.totalDegree = 1 by omega, Finset.sum_range_succ, Finset.sum_range_one]
      exact add_comm _ _
  have h1 := congrArg (homogeneousComponent 1) hpq
  rw [homogeneousComponent_of_mem (m := 1) (n := 2) hG, hq', mul_add, map_add,
    homogeneousComponent_of_mem (m := 1) (n := 2) (hp.mul (homogeneousComponent_isHomogeneous 1 q)),
    mul_comm p (C _), homogeneousComponent_C_mul,
    homogeneousComponent_of_mem (m := 1) (n := 1) hp] at h1
  simp only [Nat.reduceEqDiff, ite_false, ite_true, zero_add] at h1
  have hc : q.coeff 0 = 0 := by
    by_contra hc
    exact hp0 (by simpa [hc] using (mul_eq_zero.mp h1.symm).resolve_left (by simpa using hc))
  rw [hq', hc, map_zero, add_zero]
  exact homogeneousComponent_isHomogeneous 1 q

omit [FiniteDimensional K M] in
/-- The two factors of a homogeneous quadratic of total degree one each are linear forms. -/
private theorem isHomogeneous_of_mul_eq {G p q : MvPolynomial σ K} (hG : G.IsHomogeneous 2)
    (hpq : G = p * q) (hp : p.totalDegree = 1) (hq : q.totalDegree = 1) :
    p.IsHomogeneous 1 ∧ q.IsHomogeneous 1 := by
  classical
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have h0 : p.coeff 0 * q.coeff 0 = 0 := by
    have h := hG.coeff_eq_zero (d := 0) (by simp)
    rwa [hpq, ← constantCoeff_eq, map_mul, constantCoeff_eq, constantCoeff_eq] at h
  have hdecomp (r : MvPolynomial σ K) (hr : r.totalDegree = 1) (hr0 : r.coeff 0 = 0) :
      r.IsHomogeneous 1 := by
    have : r = homogeneousComponent 1 r := by
      conv_lhs => rw [← sum_homogeneousComponent r]
      rw [hr, Finset.sum_range_succ, Finset.sum_range_one, homogeneousComponent_zero, hr0,
        map_zero, zero_add]
    rw [this]
    exact homogeneousComponent_isHomogeneous 1 r
  rcases mul_eq_zero.mp h0 with h | h
  · have hph := hdecomp p hp h
    exact ⟨hph, isHomogeneous_of_mul_eq_aux hG hpq hph hp0 hq.le⟩
  · have hqh := hdecomp q hq h
    exact ⟨isHomogeneous_of_mul_eq_aux hG (hpq.trans (mul_comm p q)) hqh hq0 hp.le, hqh⟩

omit [FiniteDimensional K M] in
/-- A linear form is `∑ i, α i • X i`. -/
private theorem exists_eq_sum_smul_X [Fintype σ] {p : MvPolynomial σ K} (hp : p.IsHomogeneous 1) :
    ∃ α : σ → K, ∑ i, α i • X i = p := by
  have : p ∈ Submodule.span K (Set.range (X : σ → MvPolynomial σ K)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  exact (Submodule.mem_span_range_iff_exists_fun K).mp this

omit [FiniteDimensional K M] in
private theorem aeval_sum_smul_X [Fintype σ] (α b : σ → K) :
    aeval b (∑ i, α i • X i : MvPolynomial σ K) = ∑ i, α i * b i := by
  simp [Algebra.smul_def]

/-- **The plane equation of a nondegenerate conic is irreducible**: a factorization into two
linear forms would give a common zero `b ≠ 0`, where the gradient `p ∇q + q ∇p` vanishes. -/
private theorem irreducible_planeEqn [NeZero (2 : K)] (hQ : Q.Nondegenerate) : Irreducible
    (Q.planeEqn hM) := by
  classical
  have hG := Q.planeEqn_isHomogeneous hM
  have hsing := Q.exists_aeval_pderiv_planeEqn_ne_zero hM (L := K) hQ
  have hG0 : Q.planeEqn hM ≠ 0 := fun h ↦ by
    obtain ⟨j, hj⟩ := hsing (Pi.single 0 1) (by simp)
    simp [h] at hj
  have hdeg : (Q.planeEqn hM).totalDegree = 2 := hG.totalDegree hG0
  refine ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    rw [hc, totalDegree_C] at hdeg
    omega
  · by_contra hcon
    push Not at hcon
    have hp0 : p ≠ 0 := by rintro rfl; exact hG0 (by rw [hpq, zero_mul])
    have hq0 : q ≠ 0 := by rintro rfl; exact hG0 (by rw [hpq, mul_zero])
    have hpos (r : MvPolynomial (Fin 3) K) (hr0 : r ≠ 0) (hr : ¬IsUnit r) : 1 ≤ r.totalDegree := by
      by_contra h
      have h0 : r.totalDegree = 0 := by omega
      have hc := totalDegree_eq_zero_iff_eq_C.mp h0
      rw [hc] at hr hr0
      exact hr ((Ne.isUnit (by simpa using hr0)).map C)
    have hsum := totalDegree_mul_of_isDomain hp0 hq0
    rw [← hpq, hdeg] at hsum
    have := hpos p hp0 hcon.1
    have := hpos q hq0 hcon.2
    obtain ⟨hp, hq⟩ := isHomogeneous_of_mul_eq hG hpq (by omega) (by omega)
    obtain ⟨α, rfl⟩ := exists_eq_sum_smul_X hp
    obtain ⟨β, rfl⟩ := exists_eq_sum_smul_X hq
    obtain ⟨b, hb, hMb⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (Matrix.det_eq_zero_of_row_eq_zero (A := ![α, β, 0]) 2 (fun _ ↦ rfl))
    have hα : aeval b (∑ i, α i • X i : MvPolynomial (Fin 3) K) = 0 := by
      rw [aeval_sum_smul_X]
      simpa [Matrix.mulVec, dotProduct] using congrFun hMb 0
    have hβ : aeval b (∑ i, β i • X i : MvPolynomial (Fin 3) K) = 0 := by
      rw [aeval_sum_smul_X]
      simpa [Matrix.mulVec, dotProduct] using congrFun hMb 1
    obtain ⟨j, hj⟩ := hsing b hb
    apply hj
    rw [hpq, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hα, hβ]
    simp

end Irreducible

section Transport

variable [NeZero (2 : K)] (hQ : Q.Nondegenerate)

instance : (Q.planeCurveIso hM).hom.IsOver (Spec ↧K) := ⟨Q.planeCurveIso_hom_over hM⟩

include hQ in
theorem fact_irreducible_planeEqn : Fact (Irreducible (Q.planeEqn hM)) :=
  ⟨Q.irreducible_planeEqn hM hQ⟩

include hQ in
theorem planeEqn_smooth :
    ∀ b : Fin 3 → AlgebraicClosure K, b ≠ 0 → aeval b (Q.planeEqn hM) = 0 →
      ∃ j, aeval b (pderiv j (Q.planeEqn hM)) ≠ 0 :=
  fun b hb _ ↦ Q.exists_aeval_pderiv_planeEqn_ne_zero hM hQ b hb

include hM hQ in
/-- A nondegenerate conic is integral. -/
theorem isIntegral_scheme : IsIntegral Q.scheme := by
  have := Q.fact_irreducible_planeEqn hM hQ
  exact IsIntegral.of_isIso (Q.planeCurveIso hM).inv

include hM hQ in
/-- The function field of a nondegenerate conic is a function field of one variable. -/
theorem isFunctionField_functionField [IsIntegral Q.scheme] :
    IsFunctionField K Q.scheme.functionField := by
  have := Q.fact_irreducible_planeEqn hM hQ
  exact (projectivePlaneCurve.isFunctionField (Q.planeEqn_isHomogeneous hM)
    (Q.planeEqn_smooth hM hQ)).of_algEquiv (Scheme.Iso.functionFieldAlgEquiv (Q.planeCurveIso hM))

include hM hQ in
/-- A nondegenerate conic has dimension one. -/
theorem topologicalKrullDim_scheme : topologicalKrullDim Q.scheme = 1 := by
  have := Q.fact_irreducible_planeEqn hM hQ
  rw [(Q.planeCurveIso hM).hom.topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite]
  exact (projectivePlaneCurve.isCurveOver (Q.planeEqn_isHomogeneous hM)
    (Q.planeEqn_smooth hM hQ)).topologicalKrullDim_eq_one

include hM hQ in
/-- **A nondegenerate conic has genus zero.** -/
theorem genus_functionField [IsIntegral Q.scheme] : genus K Q.scheme.functionField = 0 := by
  have := Q.fact_irreducible_planeEqn hM hQ
  have h := projectivePlaneCurve.genus_functionField (Q.planeEqn_isHomogeneous hM)
    (Q.planeEqn_smooth hM hQ)
  let e := Scheme.Iso.functionFieldAlgEquiv (K := K) (Q.planeCurveIso hM)
  rw [← genus_eq_of_ringEquiv (RingEquiv.refl K) e.toRingEquiv (fun c ↦ e.commutes c)] at h
  simpa using h

include hM hQ in
/-- A nondegenerate conic is smooth over `K`: it is a nonsingular plane curve. -/
theorem smooth_scheme : Smooth (Q.scheme ↘ Spec ↧K) := by
  have := Q.fact_irreducible_planeEqn hM hQ
  have := projectivePlaneCurve.smoothOfRelativeDimension (Q.planeEqn_isHomogeneous hM)
    (Q.planeEqn_smooth hM hQ)
  have := SmoothOfRelativeDimension.smooth 1
    (projectivePlaneCurve (Q.planeEqn_isHomogeneous hM) ↘ Spec ↧K)
  rw [← Q.planeCurveIso_hom_over hM]
  infer_instance

include hM hQ in
/-- A nondegenerate conic is a curve over `K`. -/
theorem isCurveOver : Q.scheme.IsCurveOver K :=
  have := Q.isIntegral_scheme hM hQ
  have : IsProper (Q.scheme ↘ Spec ↧K) := (inferInstance : IsProper Q.toSpecK)
  ⟨Q.topologicalKrullDim_scheme hM hQ⟩

include hM hQ in
/-- The local rings of a nondegenerate conic at its codimension-one points are discrete valuation
rings. -/
theorem isDiscreteValuationRing_stalk_codimensionOnePoint [IsIntegral Q.scheme]
    (x : CodimensionOnePoint Q.scheme) :
    IsDiscreteValuationRing (Q.scheme.presheaf.stalk (x : Q.scheme)) := by
  have : Smooth (Q.scheme ↘ Spec ↧K) := Q.smooth_scheme hM hQ
  have : ∀ z : Q.scheme, IsRegularLocalRing (Q.scheme.presheaf.stalk z) :=
    isRegularLocalRing_stalk_of_smooth (Q.scheme ↘ Spec ↧K)
  infer_instance

include hM hQ in
/-- The stalks of a nondegenerate conic at its closed points are discrete valuation rings. -/
theorem isDiscreteValuationRing_stalk [IsIntegral Q.scheme] {y : Q.scheme} (hy : IsClosed {y}) :
    IsDiscreteValuationRing (Q.scheme.presheaf.stalk y) :=
  Q.isDiscreteValuationRing_stalk_codimensionOnePoint hM hQ
    ⟨y, Scheme.coheight_eq_one_of_isClosed (Q.topologicalKrullDim_scheme hM hQ) hy⟩

end Transport

end QuadraticForm
