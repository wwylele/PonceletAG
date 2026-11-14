module

public import PonceletAG.Branch
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
public import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-! # `K`-points of a conic

For a zero `x` of `Q` with `x k ≠ 0`, the `K`-point `Q.kPoint hx k hk : Spec K ⟶ Q.scheme` with
homogeneous coordinates `x` is read on the chart `D₊(x k)`: it is `Spec` of evaluation at `x`,
lifted to the homogeneous localization (`HomogeneousLocalization.Away.lift`). It does not depend on
the chart (`kPoint_eq`), two such points are equal exactly when their coordinates are proportional
(`kPoint_eq_kPoint_iff`), and every `K`-point of the conic is of this form (`exists_eq_kPoint`).
The proofs follow TauCeti's points of the projective Weierstrass model. -/

@[expose] public section

universe u

open MvPolynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace QuadraticForm

variable (Q : QuadraticForm K M) {x : Fin (Module.finrank K M) → K}

/-- Evaluation of the homogeneous coordinate ring at a zero `x` of `Q`. -/
noncomputable def evalRing (hx : aeval x Q.eqn = 0) : Q.Ring →+* K :=
  Ideal.Quotient.lift _ (eval x) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, show eval x Q.eqn = 0 by simpa [coe_aeval_eq_eval] using hx, mul_zero]

variable {Q}

theorem evalRing_mk (hx : aeval x Q.eqn = 0) (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    Q.evalRing hx (Ideal.Quotient.mk _ f) = eval x f :=
  Ideal.Quotient.lift_mk ..

theorem evalRing_algebraMap (hx : aeval x Q.eqn = 0) (a : K) :
    Q.evalRing hx (algebraMap K Q.Ring a) = a := by
  rw [show algebraMap K Q.Ring a = Ideal.Quotient.mk _ (MvPolynomial.C a) from rfl, evalRing_mk,
    eval_C]

/-- Rescaling the coordinates by `c` multiplies the value of a form of degree `n` by `cⁿ`. -/
theorem evalRing_smul (hx : aeval x Q.eqn = 0) (c : K) (hcx : aeval (c • x) Q.eqn = 0) (n : ℕ)
    (a : Q.Ring) (ha : a ∈ Q.grading n) : Q.evalRing hcx a = c ^ n * Q.evalRing hx a := by
  obtain ⟨p, hp, rfl⟩ := Q.mem_grading_iff.mp ha
  rw [evalRing_mk, evalRing_mk,
    MvPolynomial.eval_smul_of_isHomogeneous ((mem_homogeneousSubmodule _ _).mp hp)]

theorem isUnit_evalRing_coord (hx : aeval x Q.eqn = 0) {k : Fin (Module.finrank K M)}
    (hk : x k ≠ 0) : IsUnit (Q.evalRing hx (Q.coord k)) := by
  rw [evalRing_mk, eval_X]
  exact hk.isUnit

variable (Q) in
/-- The `K`-point of the conic with homogeneous coordinates `x`, read on the chart `D₊(x k)`. -/
noncomputable def kPoint (hx : aeval x Q.eqn = 0) (k : Fin (Module.finrank K M)) (hk : x k ≠ 0) :
    Spec (.of K) ⟶ Q.scheme :=
  Spec.map (CommRingCat.ofHom (Away.lift Q.grading (Q.evalRing hx) (isUnit_evalRing_coord hx hk)))
    ≫ Proj.awayι Q.grading (Q.coord k) (Q.X_mem_grading k) one_pos

/-- The point `kPoint` does not depend on the chart. -/
theorem kPoint_eq (hx : aeval x Q.eqn = 0) {k k' : Fin (Module.finrank K M)} (hk : x k ≠ 0)
    (hk' : x k' ≠ 0) : Q.kPoint hx k hk = Q.kPoint hx k' hk' :=
  Proj.SpecMap_awayLift_awayι_eq _ (Q.X_mem_grading k) one_pos (Q.X_mem_grading k') one_pos _ _

/-- `kPoint` is a `K`-point: a section of the structure morphism. -/
@[reassoc (attr := simp)]
theorem kPoint_toSpecK (hx : aeval x Q.eqn = 0) {k : Fin (Module.finrank K M)} (hk : x k ≠ 0) :
    Q.kPoint hx k hk ≫ Q.toSpecK = 𝟙 _ := by
  rw [kPoint, Category.assoc, toSpecK, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  change Away.lift Q.grading (Q.evalRing hx) _
    (algebraMap (Q.grading 0) _ (algebraMap K (Q.grading 0) a)) = a
  rw [Away.lift_algebraMap]
  exact evalRing_algebraMap hx a

/-- The point `kPoint` lies on the chart `D₊(x j)` exactly when `x j ≠ 0`. -/
theorem kPoint_mem_basicOpen_iff (hx : aeval x Q.eqn = 0) {k : Fin (Module.finrank K M)}
    (hk : x k ≠ 0) (p : Spec (.of K)) (j : Fin (Module.finrank K M)) :
    Q.kPoint hx k hk p ∈ Proj.basicOpen Q.grading (Q.coord j) ↔ x j ≠ 0 := by
  rw [← Scheme.Hom.mem_preimage, kPoint, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ _ one_pos (Q.X_mem_grading j) one_pos,
    SpecMap_preimage_basicOpen]
  refine (PrimeSpectrum.mem_basicOpen _ _).trans ?_
  have := p.isPrime
  have hp : p.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rw [hp, Ideal.mem_bot]
  simp [Away.isLocalizationElem, Away.lift_mk, evalRing_mk, hk]

/-- Two `K`-points of the conic are equal exactly when their coordinates are proportional. -/
theorem kPoint_eq_kPoint_iff {y : Fin (Module.finrank K M) → K} (hx : aeval x Q.eqn = 0)
    (hy : aeval y Q.eqn = 0) {k l : Fin (Module.finrank K M)} (hk : x k ≠ 0) (hl : y l ≠ 0) :
    Q.kPoint hx k hk = Q.kPoint hy l hl ↔ ∃ c : K, c ≠ 0 ∧ y = c • x := by
  constructor
  · intro h
    have hyk : y k ≠ 0 := by
      have := (kPoint_mem_basicOpen_iff hx hk (IsLocalRing.closedPoint K) k).mpr hk
      rw [h] at this
      exact (kPoint_mem_basicOpen_iff hy hl _ k).mp this
    rw [kPoint_eq hy hl hyk, kPoint, kPoint, Proj.SpecMap_awayLift_awayι_eq_iff] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, c.ne_zero, funext fun j ↦ ?_⟩
    simpa [evalRing_mk] using hc 1 (Q.coord j) (Q.X_mem_grading j)
  · rintro ⟨c, hc0, rfl⟩
    have hck : (c • x) k ≠ 0 := by simpa [hc0] using hk
    rw [kPoint_eq hy hl hck, kPoint, kPoint]
    congr 3
    exact (Away.lift_eq_of_forall_mem _ _ (Units.mk0 c hc0)
      (fun n a ha ↦ evalRing_smul hx c hy n a ha) (Q.X_mem_grading k) _ _).symm

/-- A ring homomorphism out of the chart `D₊(x k)` over `K` is evaluation at its values on the
fractions `x j / x k`, on the dehomogenized chart ring. -/
theorem comp_awayEquivChartRing_symm_mk (k : Fin (Module.finrank K M))
    {α : Away Q.grading (Q.coord k) →+* K}
    (hα : ∀ a : K, α (algebraMap (Q.grading 0) _ (algebraMap K (Q.grading 0) a)) = a) :
    (α.comp (Q.awayEquivChartRing (X k) (isHomogeneous_X K k)).symm.toRingHom).comp
        (Ideal.Quotient.mk _) =
      eval fun j ↦ α (Away.mk Q.grading (Q.X_mem_grading k) 1 (Q.coord j)
        (by rw [one_smul]; exact Q.X_mem_grading j)) := by
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun j ↦ ?_
  · rw [eval_C, RingHom.comp_apply, RingHom.comp_apply]
    have h := Q.awayEquivChartRing_algebraMap (X k) (isHomogeneous_X K k) a
    conv_rhs => rw [← hα a]
    congr 1
    rw [show Ideal.Quotient.mk (Ideal.span {Q.eqn, X k - 1}) (C a) =
      algebraMap K (Q.chartRing (X k)) a from rfl, ← h]
    exact (Q.awayEquivChartRing (X k) _).symm_apply_apply _
  · rw [eval_X, RingHom.comp_apply, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, Q.awayEquivChartRing_symm_mk _ _ (isHomogeneous_X K j)]

/-- **Every `K`-point of the conic has homogeneous coordinates.** -/
theorem exists_eq_kPoint (f : Spec (.of K) ⟶ Q.scheme) (hf : f ≫ Q.toSpecK = 𝟙 _) :
    ∃ (x : Fin (Module.finrank K M) → K) (hx : aeval x Q.eqn = 0)
      (k : Fin (Module.finrank K M)) (hk : x k ≠ 0), f = Q.kPoint hx k hk := by
  obtain ⟨k, hk⟩ : ∃ k, f (IsLocalRing.closedPoint K) ∈ Proj.basicOpen Q.grading (Q.coord k) :=
    TopologicalSpace.Opens.mem_iSup.mp (Q.iSup_basicOpen_coord ▸ trivial)
  have hrange : Set.range f ⊆
      Set.range (Proj.awayι Q.grading (Q.coord k) (Q.X_mem_grading k) one_pos) := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint K), ← Scheme.Hom.coe_opensRange,
      Proj.opensRange_awayι]
    exact hk
  obtain ⟨α, hα⟩ := Spec.map_surjective (IsOpenImmersion.lift _ f hrange)
  have hfac := IsOpenImmersion.lift_fac _ f hrange
  rw [← hα] at hfac
  -- `α` is a homomorphism over `K`
  have hK : ∀ a : K, α.hom (algebraMap (Q.grading 0) _ (algebraMap K (Q.grading 0) a)) = a := by
    have h := congrArg (· ≫ Q.toSpecK) hfac
    simp only [Category.assoc, toSpecK, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp] at h
    have h2 : Spec.map (CommRingCat.ofHom (algebraMap K (Q.grading 0)) ≫
        CommRingCat.ofHom (fromZeroRingHom Q.grading (Submonoid.powers (Q.coord k))) ≫ α) =
        Spec.map (𝟙 _) := by
      rw [h, Spec.map_id]
      exact hf
    intro a
    exact congr($(Spec.map_injective h2).hom a)
  set x : Fin (Module.finrank K M) → K := fun j ↦ α.hom (Away.mk Q.grading (Q.X_mem_grading k) 1
    (Q.coord j) (by rw [one_smul]; exact Q.X_mem_grading j))
  have key := comp_awayEquivChartRing_symm_mk k hK
  have hx : aeval x Q.eqn = 0 := by
    have : eval x Q.eqn = 0 := by
      rw [← key, RingHom.comp_apply,
        show (Ideal.Quotient.mk (Ideal.span {Q.eqn, X k - 1}) Q.eqn) = 0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)), map_zero]
    simpa [coe_aeval_eq_eval] using this
  have hxk : x k = 1 := by
    have h1 := RingHom.congr_fun key (X k)
    rw [eval_X, RingHom.comp_apply, Q.chartRing_mk_p, map_one] at h1
    exact h1.symm
  refine ⟨x, hx, k, by rw [hxk]; exact one_ne_zero, ?_⟩
  rw [← hfac, kPoint]
  congr 2
  apply CommRingCat.hom_ext
  rw [CommRingCat.hom_ofHom]
  refine (RingHom.cancel_right
    (Q.awayEquivChartRing (X k) (isHomogeneous_X K k)).symm.surjective).mp
      (Ideal.Quotient.ringHom_ext ?_)
  refine key.trans (Eq.trans ?_ (comp_awayEquivChartRing_symm_mk k (α := Away.lift _ _ _)
    (fun a ↦ by rw [Away.lift_algebraMap]; exact evalRing_algebraMap hx a)).symm)
  congr 1
  funext j
  rw [Away.lift_mk, evalRing_mk, eval_X, pow_one, Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec,
    evalRing_mk, eval_X, hxk, mul_one]

/-- On the chart `D₊(x k) ≅ Spec K[x]/(Q, x k - 1)`, `kPoint` is `Spec` of evaluation at
`x / x k`. -/
theorem chartEval_kPoint (hx : aeval x Q.eqn = 0) {k : Fin (Module.finrank K M)} (hk : x k ≠ 0) :
    Spec.map (CommRingCat.ofHom (Q.chartEval k x hk hx)) ≫
        (Q.chartIsoSpec (X k) (isHomogeneous_X K k)).inv ≫
          (Proj.basicOpen Q.grading (Ideal.Quotient.mk _ (X k))).ι =
      Q.kPoint hx k hk := by
  rw [chartIsoSpec_inv, Category.assoc, Proj.basicOpenIsoSpec_inv_ι, ← Category.assoc,
    ← Spec.map_comp, kPoint]
  congr 2
  apply CommRingCat.hom_ext
  rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom]
  have hc : (Away.lift Q.grading (Q.evalRing hx) (isUnit_evalRing_coord hx hk)).comp
      (Q.awayEquivChartRing (X k) (isHomogeneous_X K k)).symm.toRingHom =
        Q.chartEval k x hk hx := by
    refine Ideal.Quotient.ringHom_ext ?_
    rw [comp_awayEquivChartRing_symm_mk k
      (fun a ↦ by rw [Away.lift_algebraMap]; exact evalRing_algebraMap hx a)]
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun j ↦ ?_
    · rw [eval_C, RingHom.comp_apply, chartEval_mk, eval_C]
    · rw [eval_X, RingHom.comp_apply, chartEval_mk, eval_X, Away.lift_mk, evalRing_mk, eval_X,
        pow_one, Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec, evalRing_mk, eval_X,
        Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_mul_cancel₀ _ hk]
  rw [← hc, RingHom.comp_assoc]
  ext z
  simp

/-- Two `K`-points of the conic taking the same value are equal. -/
theorem kPoint_eq_of_apply_eq {y : Fin (Module.finrank K M) → K} (hx : aeval x Q.eqn = 0)
    (hy : aeval y Q.eqn = 0) {k l : Fin (Module.finrank K M)} (hk : x k ≠ 0) (hl : y l ≠ 0)
    (p q : Spec (.of K)) (h : Q.kPoint hx k hk p = Q.kPoint hy l hl q) :
    Q.kPoint hx k hk = Q.kPoint hy l hl := by
  have e := (TauCeti.AlgebraicGeometry.comp_eq_comp_iff_of_section (kPoint_toSpecK hx hk)
    (kPoint_toSpecK hy hl) (𝟙 _) p).mpr (by
      rw [Subsingleton.elim q p] at h
      simpa using h)
  simpa using e

/-! ### Points with projective coordinates -/

variable (K) in
/-- The homogeneous coordinates of a vector in the basis `Module.finBasis K M`. -/
noncomputable abbrev coords (v : M) : Fin (Module.finrank K M) → K :=
  (Module.finBasis K M).equivFun v

theorem toBilin'_coords (B : LinearMap.BilinForm K M) (v w : M) :
    Matrix.toBilin' (LinearMap.BilinForm.toMatrix (Module.finBasis K M) B) (coords K v)
      (coords K w) = B v w := by
  conv_rhs => rw [← Matrix.toBilin_toMatrix (Module.finBasis K M) B]
  rw [Matrix.toBilin_apply, Matrix.toBilin'_apply]
  simp [Module.Basis.equivFun_apply]

/-- The equation of the conic evaluated at the coordinates of `v` is `Q v`. -/
theorem aeval_coords_eqn [NeZero (2 : K)] (v : M) : aeval (coords K v) Q.eqn = Q v := by
  have h := Q.toBilin'_polarMatrix_self (L := K) (coords K v)
  have hmap : Q.polarMatrix.map (algebraMap K K) = Q.polarMatrix := by ext; simp
  rw [hmap, toBilin'_coords,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self] at h
  rw [nsmul_eq_mul, Nat.cast_ofNat] at h
  exact mul_right_injective₀ (NeZero.ne (2 : K)) h.symm

theorem exists_coords_ne_zero {v : M} (hv : v ≠ 0) : ∃ k, coords K v k ≠ 0 := by
  by_contra! h
  exact hv ((Module.finBasis K M).equivFun.injective
    (show (Module.finBasis K M).equivFun v = (Module.finBasis K M).equivFun 0 by
      rw [map_zero]; exact funext h))

omit [FiniteDimensional K M] in
theorem pass_iff_rep (X : ℙ K M) : Q.pass X ↔ Q X.rep = 0 := by
  conv_lhs => rw [← Projectivization.mk_rep X]
  exact Iff.rfl

variable [NeZero (2 : K)]

variable (Q) in
/-- The `K`-point of the conic at a projective point `X` on it. -/
noncomputable def pPoint (X : ℙ K M) (hX : Q.pass X) : Spec (.of K) ⟶ Q.scheme :=
  Q.kPoint (((Q.aeval_coords_eqn _).trans ((Q.pass_iff_rep X).mp hX)))
    (exists_coords_ne_zero X.rep_ne_zero).choose (exists_coords_ne_zero X.rep_ne_zero).choose_spec

theorem pPoint_eq_kPoint {v : M} (hv : v ≠ 0) (hX : Q.pass (.mk K v hv))
    {k : Fin (Module.finrank K M)} (hk : coords K v k ≠ 0) :
    Q.pPoint (.mk K v hv) hX = Q.kPoint ((Q.aeval_coords_eqn v).trans hX) k hk := by
  rw [pPoint, kPoint_eq_kPoint_iff]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ (Projectivization.rep_ne_zero _) hv).mp
    (Projectivization.mk_rep (Projectivization.mk K v hv))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact Projectivization.rep_ne_zero _ hc.symm
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
  rw [← hc]
  simp only [coords, map_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul]

@[reassoc (attr := simp)]
theorem pPoint_toSpecK (X : ℙ K M) (hX : Q.pass X) : Q.pPoint X hX ≫ Q.toSpecK = 𝟙 _ :=
  kPoint_toSpecK _ _

/-- Two points of the conic with the same value are the same projective point. -/
theorem eq_of_pPoint_apply_eq {X Y : ℙ K M} (hX : Q.pass X) (hY : Q.pass Y) (p q : Spec (.of K))
    (h : Q.pPoint X hX p = Q.pPoint Y hY q) : X = Y := by
  have e := kPoint_eq_of_apply_eq _ _ _ _ p q h
  rw [kPoint_eq_kPoint_iff] at e
  obtain ⟨c, hc0, hc⟩ := e
  rw [← Projectivization.mk_rep X, ← Projectivization.mk_rep Y, eq_comm,
    Projectivization.mk_eq_mk_iff']
  exact ⟨c, (Module.finBasis K M).equivFun.injective (by rw [map_smul]; exact hc.symm)⟩

/-- **Every `K`-point of the conic is a projective point on it.** -/
theorem exists_eq_pPoint (f : Spec (.of K) ⟶ Q.scheme) (hf : f ≫ Q.toSpecK = 𝟙 _) :
    ∃ (X : ℙ K M) (hX : Q.pass X), f = Q.pPoint X hX := by
  obtain ⟨x, hx, k, hk, rfl⟩ := exists_eq_kPoint f hf
  set v := (Module.finBasis K M).equivFun.symm x
  have hcv : coords K v = x := (Module.finBasis K M).equivFun.apply_symm_apply x
  have hv : v ≠ 0 := fun h ↦ hk (by rw [← hcv, h]; simp)
  have hX : Q.pass (.mk K v hv) := by
    change Q v = 0
    rw [← Q.aeval_coords_eqn, hcv, hx]
  refine ⟨_, hX, ?_⟩
  rw [pPoint_eq_kPoint hv hX (k := k) (by rw [hcv]; exact hk), kPoint_eq_kPoint_iff]
  exact ⟨1, one_ne_zero, by rw [one_smul, hcv]⟩

end QuadraticForm
