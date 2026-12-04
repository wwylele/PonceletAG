module

public import PonceletAG.Scheme.SquareRoot
public import PonceletAG.Scheme.Conic.PlaneCurve
public import PonceletAG.FunctionField.LineAtInfinity
public import PonceletAG.AlgebraicGeometry.RamificationChart
public import PonceletAG.AlgebraicGeometry.PlaceChart
public import PonceletAG.AlgebraicGeometry.DivisorPullback

/-! # The ramification divisor of `S → A`

On a chart `D(ḡ)` of `A`, the ring `T` of `S` over it is free over the ring `R` of `A` with basis
`1, y`, where `y = sqrtDualA` is a square root of `-w² D` for a unit `w`
(`Poncelet.chart_linearIndependent`, `exists_eq_add_mul_sqrtDualA`). So the ramification ideal of
`S → A` is generated there by `y` (`Poncelet.ramificationIdealSheaf_ideal_chartS`).

Fix a chart `k₀` and a square root `z` of `-D/x_{k₀}²` in `K(S)`. On the chart `k` around a
point, `y = ± z w (x_{k₀}/x_k)`, so the divisor of the ramification ideal is
`div z + f^* E`, where `E` is the line `x_{k₀} = 0` on `A`. Its degree is
`0 + [K(S) : K(A)] · 2 = 4` (`Poncelet.finrank_ramification_sToA`): the double cover `S → A` is
branched over the four points of `A ∩ {D = 0}`, counted with multiplicity. -/

@[expose] public section

universe u

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

namespace Poncelet

/-- Rational functions of a chart are injective in the chart ring. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.toFunctionField_injective {R : CommRingCat.{u}}
    {X : Scheme.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j] [IsIntegral X] [Nonempty (Spec R)] :
    Function.Injective j.toFunctionField :=
  (X.germToFunctionField_injective (j ''ᵁ ⊤)).comp (chartSection_bijective j).1

section Chart

variable (hM : Module.finrank K M = 3) (k : Fin (Module.finrank K M))
  (a : Fin (Module.finrank K M) → K) (l : Fin (Module.finrank K M))

/-- The function on the chart `D₊(x k)` of `A` cut out by a chart unit. -/
noncomputable abbrev chartUnitA : A.chartRing (X k) :=
  chartQuot A (X k) (chartUnit B C hM (X k) a l)

/-- The chart `D(ḡ)` of `A`. -/
noncomputable abbrev chartA : Spec ↧(Localization.Away (chartUnitA A B C hM k a l)) ⟶ A.scheme :=
  chartAwayιA A (X k) (isHomogeneous_X K k) (chartUnitA A B C hM k a l)

/-- The chart of `S` over `D(ḡ)`. -/
noncomputable abbrev chartS :
    Spec ↧(Localization.Away (sChartMap A B C (X k) (linOfVec a) (chartUnitA A B C hM k a l))) ⟶
      S A B C :=
  sAwayιA A B C (X k) (isHomogeneous_X K k) (linOfVec a) (linOfVec_isHomogeneous a)
    (chartUnitA A B C hM k a l)

/-- The ring map from the chart of `A` to the chart of `S`. -/
noncomputable abbrev chartMap :
    Localization.Away (chartUnitA A B C hM k a l) →+*
      Localization.Away (sChartMap A B C (X k) (linOfVec a) (chartUnitA A B C hM k a l)) :=
  Localization.awayMap (sChartMap A B C (X k) (linOfVec a)) (chartUnitA A B C hM k a l)

theorem chartS_sToA :
    chartS A B C hM k a l ≫ sToA A B C =
      Spec.map (CommRingCat.ofHom (chartMap A B C hM k a l)) ≫ chartA A B C hM k a l :=
  sAwayιA_sToA A B C (X k) _ (linOfVec a) _ _

theorem range_chartS :
    Set.range (chartS A B C hM k a l) =
      (sToA A B C ⁻¹ᵁ (chartA A B C hM k a l).opensRange : Set (S A B C)) :=
  range_sAwayιA A B C (X k) _ (linOfVec a) _ _ (sToA_preimage_le_W_A A B C hM (X k) _ a _
    (Dvd.intro _ (map_mul (chartQuot A (X k)) _ _).symm))

theorem chart_isUnit_two [NeZero (2 : K)] : IsUnit (2 : Localization.Away
    (sChartMap A B C (X k) (linOfVec a) (chartUnitA A B C hM k a l))) := by
  have := (NeZero.ne (2 : K)).isUnit.map (algebraMap K (Localization.Away
    (sChartMap A B C (X k) (linOfVec a) (chartUnitA A B C hM k a l))))
  rwa [map_ofNat] at this

variable [Surjective (sToA A B C)]
  [Nonempty (Spec ↧(Localization.Away (chartUnitA A B C hM k a l)))]

instance nonempty_chartS :
    Nonempty (Spec ↧(Localization.Away
      (sChartMap A B C (X k) (linOfVec a) (chartUnitA A B C hM k a l)))) := by
  obtain ⟨t⟩ := ‹Nonempty (Spec ↧(Localization.Away (chartUnitA A B C hM k a l)))›
  obtain ⟨s, hs⟩ := (sToA A B C).surjective (chartA A B C hM k a l t)
  have hs' : s ∈ (Set.range (chartS A B C hM k a l)) := by
    rw [range_chartS]; exact ⟨t, hs.symm⟩
  obtain ⟨w, -⟩ := hs'
  exact ⟨w⟩

omit [Surjective (sToA A B C)] in
include A in
theorem nontrivial_chartUnit : Nontrivial (Localization.Away (chartUnit B C hM (X k) a l)) := by
  have : Nontrivial (Localization.Away (chartUnitA A B C hM k a l)) := by
    obtain ⟨t⟩ := ‹Nonempty (Spec ↧(Localization.Away (chartUnitA A B C hM k a l)))›
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨t⟩
  exact (Localization.awayMap (chartQuot A (X k)).toRingHom _).domain_nontrivial

/-- Pulling back the functions of the chart of `A` along `S → A`. -/
theorem functionFieldMap_chartA [IsIntegral A.scheme] [IsIntegral (S A B C)]
    (r : Localization.Away (chartUnitA A B C hM k a l)) :
    (sToA A B C).functionFieldMap ((chartA A B C hM k a l).toFunctionField r) =
      (chartS A B C hM k a l).toFunctionField (chartMap A B C hM k a l r) :=
  Scheme.Hom.functionFieldMap_toFunctionField _ _ (sToA A B C) _ (chartS_sToA A B C hM k a l) r

/-- **`1, y` are independent** over the chart ring of `A`: otherwise `y ∈ K(A)` and `K(S) = K(A)`,
whereas `S → A` has degree two. -/
theorem chart_linearIndependent [NeZero (2 : K)] [IsIntegral A.scheme] [IsIntegral (S A B C)]
    (hfr : letI := functionFieldAlgebra (sToA A B C)
      Module.finrank A.scheme.functionField (S A B C).functionField = 2)
    (r₀ r₁ : Localization.Away (chartUnitA A B C hM k a l))
    (h : chartMap A B C hM k a l r₀ + chartMap A B C hM k a l r₁ * sqrtDualA A B C hM (X k) a l =
      0) :
    r₀ = 0 ∧ r₁ = 0 := by
  have := nontrivial_chartUnit A B C hM k a l
  set ψS := (chartS A B C hM k a l).toFunctionField.hom
  set ψA := (chartA A B C hM k a l).toFunctionField.hom
  set Φ := (sToA A B C).functionFieldMap.hom
  have hinjS := (chartS A B C hM k a l).toFunctionField_injective
  have hinjA := (chartA A B C hM k a l).toFunctionField_injective
  have hcomp (r) : ψS (chartMap A B C hM k a l r) = Φ (ψA r) :=
    (functionFieldMap_chartA A B C hM k a l r).symm
  have h' := congrArg ψS h
  rw [map_add, map_mul, hcomp, hcomp, map_zero] at h'
  by_cases hr₁ : r₁ = 0
  · subst hr₁
    rw [map_zero, map_zero, zero_mul, add_zero] at h'
    exact ⟨hinjA ((map_eq_zero_iff Φ Φ.injective).mp h' |>.trans (map_zero _).symm), rfl⟩
  exfalso
  have hc : Φ (ψA r₁) ≠ 0 := (map_ne_zero_iff Φ Φ.injective).mpr
    (fun h0 ↦ hr₁ (hinjA (h0.trans (map_zero _).symm)))
  -- `y ∈ K(A)`, so every function on `S` comes from `A`.
  have hy : ψS (sqrtDualA A B C hM (X k) a l) = Φ (-(ψA r₀) / ψA r₁) := by
    rw [map_div₀, map_neg, eq_div_iff hc]; linear_combination h'
  have hsurj : Function.Surjective Φ := fun f ↦ by
    obtain ⟨u, v, hv, rfl⟩ := (chartS A B C hM k a l).exists_eq_toFunctionField_div f
    obtain ⟨u₀, u₁, rfl⟩ := exists_eq_add_mul_sqrtDualA A B C hM (X k) a l u
    obtain ⟨v₀, v₁, rfl⟩ := exists_eq_add_mul_sqrtDualA A B C hM (X k) a l v
    refine ⟨(ψA u₀ + ψA u₁ * (-(ψA r₀) / ψA r₁)) / (ψA v₀ + ψA v₁ * (-(ψA r₀) / ψA r₁)), ?_⟩
    change Φ _ = ψS _ / ψS _
    simp only [map_div₀, map_add, map_mul, ← hy, hcomp]
  let _ := functionFieldAlgebra (sToA A B C)
  let e : A.scheme.functionField ≃ₗ[A.scheme.functionField] (S A B C).functionField :=
    LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨Φ.injective, hsurj⟩
  have := e.finrank_eq
  rw [Module.finrank_self, hfr] at this
  omega

omit [Surjective (sToA A B C)] in
theorem chart_exists_add_mul (t : Localization.Away
      (sChartMap A B C (X k) (linOfVec a) (chartUnitA A B C hM k a l))) [NeZero (2 : K)] :
    ∃ r₀ r₁ : Localization.Away (chartUnitA A B C hM k a l),
      t = chartMap A B C hM k a l r₀ + chartMap A B C hM k a l r₁ * sqrtDualA A B C hM (X k) a l :=
  have := nontrivial_chartUnit A B C hM k a l
  exists_eq_add_mul_sqrtDualA A B C hM (X k) a l t

omit [Surjective (sToA A B C)] in
theorem chart_exists_sq :
    ∃ (w : Localization.Away (chartUnitA A B C hM k a l)), IsUnit w ∧
      sqrtDualA A B C hM (X k) a l ^ 2 = chartMap A B C hM k a l
        (-(w ^ 2 * algebraMap (A.chartRing (X k)) _
          (Ideal.Quotient.mk (Ideal.span {A.eqn, X k - 1}) (dualPoly B C hM)))) := by
  have := nontrivial_chartUnit A B C hM k a l
  obtain ⟨w, hw, h⟩ := exists_sq_eq_dualPoly_A A B C hM (X k) a l
  exact ⟨w, hw, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h⟩

/-- **The ramification ideal of `S → A` on a chart** is generated by the square root `y` of
`-w² D`. -/
theorem ramificationIdealSheaf_ideal_chartS [NeZero (2 : K)] [IsIntegral A.scheme]
    [IsIntegral (S A B C)] [(cokernel (cotangentMap K (sToA A B C))).IsFiniteType]
    (hfr : letI := functionFieldAlgebra (sToA A B C)
      Module.finrank A.scheme.functionField (S A B C).functionField = 2) :
    (ramificationIdealSheaf K (sToA A B C)).ideal ⟨chartS A B C hM k a l ''ᵁ ⊤, by
      rw [Scheme.Hom.image_top_eq_opensRange]; exact isAffineOpen_opensRange _⟩ =
      Ideal.span {chartSection (chartS A B C hM k a l) (sqrtDualA A B C hM (X k) a l)} :=
  ramificationIdealSheaf_ideal_chart (chartA A B C hM k a l) (chartS A B C hM k a l) (sToA A B C)
    (CommRingCat.ofHom (chartMap A B C hM k a l)) (chartS_sToA A B C hM k a l) K
    (chart_linearIndependent A B C hM k a l hfr) (fun t ↦ chart_exists_add_mul A B C hM k a l t)
    (chart_isUnit_two A B C hM k a l)
    ⟨_, (chart_exists_sq A B C hM k a l).choose_spec.2⟩

omit [Surjective (sToA A B C)] in
/-- Functions from the chart ring of `D₊(x k)` are chart functions of `A`. -/
theorem toFunctionField_chartA_algebraMap [IsIntegral A.scheme]
    [Nonempty (Spec ↧(A.chartRing (X k)))] (c : A.chartRing (X k)) :
    (chartA A B C hM k a l).toFunctionField (algebraMap _ _ c) = A.chartFunction k c := by
  have h := Scheme.Hom.functionFieldMap_toFunctionField (A.chartι (X k) (isHomogeneous_X K k))
    (chartA A B C hM k a l) (𝟙 A.scheme) (CommRingCat.ofHom (algebraMap _ _))
    (by rw [Category.comp_id]; rfl) c
  rw [Scheme.Hom.functionFieldMap_id] at h
  exact h.symm

end Chart

/-- **`D` does not vanish on `A`**: on a chart of `S → A`, `y² = -w² D` with `y ≠ 0`. -/
theorem chartFunction_dualPoly_ne_zero (hM : Module.finrank K M = 3) [NeZero (2 : K)]
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) [IsIntegral A.scheme] [IsIntegral (S A B C)]
    [Surjective (sToA A B C)]
    (hfr : letI := functionFieldAlgebra (sToA A B C)
      Module.finrank A.scheme.functionField (S A B C).functionField = 2)
    (k₀ : Fin (Module.finrank K M)) [Nonempty (Spec ↧(A.chartRing (X k₀)))] :
    A.chartFunction k₀ (Ideal.Quotient.mk _ (dualPoly B C hM)) ≠ 0 := by
  intro h0
  obtain ⟨t₀⟩ := ‹Nonempty (Spec ↧(A.chartRing (X k₀)))›
  obtain ⟨k, av, l, t, -⟩ :=
    exists_mem_chartAwayιA A B C hM hB hC (A.chartι (X k₀) (isHomogeneous_X K k₀) t₀)
  have : Nonempty (Spec ↧(Localization.Away (chartUnitA A B C hM k av l))) := ⟨t⟩
  have : Nontrivial (Localization.Away (chartUnitA A B C hM k av l)) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨t⟩
  have : Nonempty (Spec ↧(A.chartRing (X k))) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away
      (chartUnitA A B C hM k av l)))) t⟩
  obtain ⟨w, -, hy2⟩ := chart_exists_sq A B C hM k av l
  have h := congrArg (chartS A B C hM k av l).toFunctionField.hom hy2
  rw [map_pow, ← functionFieldMap_chartA, map_neg, map_mul, map_pow,
    toFunctionField_chartA_algebraMap, A.chartFunction_mk_eq_mul_pow k₀ k
      (dualPoly_isHomogeneous B C hM), h0, zero_mul, mul_zero, neg_zero, map_zero] at h
  have hy : sqrtDualA A B C hM (X k) av l = 0 :=
    (chartS A B C hM k av l).toFunctionField_injective
      ((pow_eq_zero_iff two_ne_zero).mp h |>.trans (map_zero _).symm)
  have := (chart_linearIndependent A B C hM k av l hfr 0 1
    (by rw [hy]; simp)).2
  exact one_ne_zero this


/-! ### The degree of the ramification divisor -/

section Degree

variable [IsAlgClosed K] (hM : Module.finrank K M = 3) [NeZero (2 : K)]
  (hA : A.Nondegenerate) (hB : B.Nondegenerate) (hC : C.Nondegenerate)
  [IsIntegral A.scheme] [(S A B C).IsCurveOver K] [IsNoetherian (S A B C)]
  [∀ x : CodimensionOnePoint (S A B C),
    IsDiscreteValuationRing ((S A B C).presheaf.stalk (x : S A B C))]
  [Surjective (sToA A B C)] [(cokernel (cotangentMap K (sToA A B C))).IsFiniteType]
  (hfr : letI := functionFieldAlgebra (sToA A B C)
    Module.finrank A.scheme.functionField (S A B C).functionField = 2)
  (hI : (ramificationIdealSheaf K (sToA A B C)).IsEffectiveCartier)

omit [IsAlgClosed K] in
include hB hC hfr in
/-- **The ramification divisor at a point.** Let `ζ ∈ K(S)` be a square root of `-D/x_{k₀}²` and
`E` the line `x_{k₀} = 0` on `A`. At every point `x` of `S`, the ramification divisor has
coefficient `ord_x ζ + e_x E_{f x}`. -/
theorem coeff_ramification_sToA (k₀ : Fin (Module.finrank K M))
    [Nonempty (Spec ↧(A.chartRing (X k₀)))] {ζ : (S A B C).functionField}
    (hζ : ζ ^ 2 = (sToA A B C).functionFieldMap
      (-A.chartFunction k₀ (Ideal.Quotient.mk _ (dualPoly B C hM)))) (hζ0 : ζ ≠ 0)
    (x : CodimensionOnePoint (S A B C)) :
    letI := functionFieldAlgebra (sToA A B C)
    haveI : FiniteDimensional A.scheme.functionField (S A B C).functionField :=
      Module.finite_of_finrank_eq_succ hfr
    WeilDivisor.coeff (Scheme.CartierDivisor.ofEffectiveCartier hI).toWeilDivisor x =
      ((S A B C).toPlace (k := K) (x : S A B C)).ord ζ +
        Place.ramificationIdx A.scheme.functionField ((S A B C).toPlace (k := K) (x : S A B C)) *
          ((-(((S A B C).toPlace (k := K) (x : S A B C)).restrict K A.scheme.functionField).ord
              (A.chartCoords hM k₀ 0) ⊔ 0) ⊔
            (-(((S A B C).toPlace (k := K) (x : S A B C)).restrict K A.scheme.functionField).ord
              (A.chartCoords hM k₀ 1) ⊔ 0)) := by
  let _ := functionFieldAlgebra (sToA A B C)
  have : FiniteDimensional A.scheme.functionField (S A B C).functionField :=
    Module.finite_of_finrank_eq_succ hfr
  set P := (S A B C).toPlace (k := K) (x : S A B C)
  set P' := P.restrict K A.scheme.functionField
  -- A chart around the image of `x`.
  obtain ⟨k, av, l, hza⟩ := exists_mem_chartAwayιA A B C hM hB hC (sToA A B C x)
  obtain ⟨t, ht⟩ := hza
  have : Nonempty (Spec ↧(Localization.Away (chartUnitA A B C hM k av l))) := ⟨t⟩
  have : Nontrivial (Localization.Away (chartUnitA A B C hM k av l)) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨t⟩
  have : Nonempty (Spec ↧(A.chartRing (X k))) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away
      (chartUnitA A B C hM k av l)))) t⟩
  have hxS : (x : S A B C) ∈ (chartS A B C hM k av l).opensRange := by
    change (x : S A B C) ∈ Set.range (chartS A B C hM k av l)
    rw [range_chartS]; exact ⟨t, ht⟩
  set ψS := (chartS A B C hM k av l).toFunctionField.hom
  set ψA := (chartA A B C hM k av l).toFunctionField.hom
  set Φ := (sToA A B C).functionFieldMap.hom
  have hcomp (r) : ψS (chartMap A B C hM k av l r) = Φ (ψA r) :=
    (functionFieldMap_chartA A B C hM k av l r).symm
  set y := sqrtDualA A B C hM (X k) av l
  -- The ramification divisor at `x` is the order of `y`.
  have hy0 : ψS y ≠ 0 := by
    intro h
    have hy : y = 0 :=
      (chartS A B C hM k av l).toFunctionField_injective (h.trans (map_zero _).symm)
    have := (chart_linearIndependent A B C hM k av l hfr 0 1
      (by rw [show sqrtDualA A B C hM (X k) av l = 0 from hy]; simp)).2
    exact one_ne_zero this
  have hW := coeff_toWeilDivisor_ofEffectiveCartier_chart (chartS A B C hM k av l) hI
    (ramificationIdealSheaf_ideal_chartS A B C hM k av l hfr) hy0 x
    (by rw [Scheme.Hom.image_top_eq_opensRange]; exact hxS)
  rw [hW, ← TauCeti.AlgebraicGeometry.CodimensionOnePoint.toPlace_ord (k := K)]
  -- `y = ± w r ζ` with `r = x_{k₀}/x_k`.
  obtain ⟨w, hw, hy2⟩ := chart_exists_sq A B C hM k av l
  set r := A.coordFunction k k₀
  have hD := A.chartFunction_mk_eq_mul_pow k₀ k (dualPoly_isHomogeneous B C hM)
  have hsq : ψS y ^ 2 = (Φ (ψA w) * Φ r * ζ) ^ 2 := by
    have h1 := congrArg ψS hy2
    rw [map_pow, hcomp, map_neg, map_mul, map_pow, map_neg, map_mul, map_pow,
      toFunctionField_chartA_algebraMap, hD] at h1
    rw [h1, mul_pow, mul_pow, hζ, map_neg, map_mul, map_pow]
    ring
  have hr0 : r ≠ 0 := by
    intro h
    have := A.coordFunction_eq_mul k₀ k k
    rw [A.coordFunction_self, show A.coordFunction k k₀ = 0 from h, zero_mul] at this
    exact one_ne_zero this
  have hwu : IsUnit (ψA w) := hw.map ψA
  have hΦw : Φ (ψA w) ≠ 0 := (hwu.map Φ).ne_zero
  have hΦr : Φ r ≠ 0 := (map_ne_zero_iff Φ Φ.injective).mpr hr0
  have hordy : P.ord (ψS y) = P.ord (Φ (ψA w)) + P.ord (Φ r) + P.ord ζ := by
    have key : P.ord (ψS y) = P.ord (Φ (ψA w) * Φ r * ζ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · rw [h]
      · rw [h, P.ord_neg]
    rw [key, P.ord_mul (mul_ne_zero hΦw hΦr) hζ0, P.ord_mul hΦw hΦr]
  -- `w` is a unit on the chart.
  have hw0 : P.ord (Φ (ψA w)) = 0 := by
    rw [← hcomp]
    exact (chartS A B C hM k av l).ord_toPlace_toFunctionField_eq_zero_of_isUnit (k := K) _ hxS
      (hw.map (chartMap A B C hM k av l))
  -- `ord_x (f^* r) = e_x · ord_{f x} r`, and `ord_{f x} r` is the multiplicity of `x_{k₀} = 0`.
  have hpull (c : A.scheme.functionField) : P.ord (Φ c) = Place.ramificationIdx _ P * P'.ord c :=
    Place.ord_algebraMap_restrict K A.scheme.functionField P c
  have hcoord (i : Fin (Module.finrank K M)) : 0 ≤ P'.ord (A.coordFunction k i) := by
    have h0 : 0 ≤ P.ord (Φ (A.coordFunction k i)) := by
      rw [show A.coordFunction k i = ψA (algebraMap _ _ (Ideal.Quotient.mk _ (X i))) from
        (toFunctionField_chartA_algebraMap A B C hM k av l _).symm, ← hcomp]
      exact (chartS A B C hM k av l).ord_toPlace_toFunctionField_nonneg (k := K) _ hxS _
    rw [hpull] at h0
    have he := Place.ramificationIdx_pos (F := A.scheme.functionField) P
    exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast he)).mp h0
  rw [hordy, hw0, hpull, A.ord_coordFunction_eq_poles hM P' k k₀ hcoord]
  ring

include hM hA hB hC hfr in
/-- **The ramification divisor of `S → A` has degree four**: it is `div ζ + f^* E`, of degree
`0 + 2 · 2`. -/
theorem relativeDegree_ramification_sToA :
    SchemeWeilDivisor.relativeDegree (S A B C ↘ Spec ↧K)
      (Scheme.CartierDivisor.ofEffectiveCartier hI).toWeilDivisor = 4 := by
  let _ := functionFieldAlgebra (sToA A B C)
  have : FiniteDimensional A.scheme.functionField (S A B C).functionField :=
    Module.finite_of_finrank_eq_succ hfr
  have hF := A.isFunctionField_functionField hM hA
  have hF' := Scheme.IsCurveOver.isFunctionField (k := K) (X := S A B C)
  obtain ⟨k₀, _, ζ, hζ⟩ := exists_sq_eq_neg_chartFunction_dualPoly A B C hM hB hC
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_neg, neg_eq_zero,
      map_eq_zero_iff _ (sToA A B C).functionFieldMap.hom.injective] at hζ
    exact chartFunction_dualPoly_ne_zero A B C hM hB hC hfr k₀ hζ
  set σ := chartPerm (K := K) (M := M) hM k₀
  obtain ⟨E, hE, hdegE⟩ := TauCeti.exists_degree_eq_two_of_isHomogeneous hF
    (G := rename σ A.eqn) A.eqn_isHomogeneous.rename_isHomogeneous
    (fun b hb _ ↦ A.exists_aeval_pderiv_rename_eqn_ne_zero hA σ b hb)
    (A.adjoin_chartCoords hM k₀) (by
      rw [show aeval ![A.chartCoords hM k₀ 0, A.chartCoords hM k₀ 1, 1] (rename σ A.eqn) =
        A.chartFunction k₀ (Ideal.Quotient.mk _ A.eqn) from A.aeval_chartCoords_rename hM k₀ A.eqn]
      have : Ideal.Quotient.mk (Ideal.span {A.eqn, X k₀ - 1}) A.eqn = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [this, map_zero])
  have hW : curveDivisorEquiv K (S A B C)
      (Scheme.CartierDivisor.ofEffectiveCartier hI).toWeilDivisor =
      Divisor.principal hF' (Units.mk0 ζ hζ0) + Divisor.conorm K (S A B C).functionField E := by
    refine AlgebraicGeometry.WeilDivisor.ext fun Q ↦ ?_
    obtain ⟨x, rfl⟩ := (curvePointEquiv K (S A B C)).surjective Q
    rw [coeff_curveDivisorEquiv, coeff_ramification_sToA A B C hM hB hC hfr hI k₀ hζ hζ0 x,
      AlgebraicGeometry.WeilDivisor.coeff_add, Divisor.coeff_principal, Divisor.coeff_conorm, hE,
      curvePointEquiv_apply, Units.val_mk0]
  have hcon := Divisor.finrank_mul_degree_conorm (k := K) (K : Type u) (S A B C).functionField hF E
  rw [Module.finrank_self, hfr, hdegE] at hcon
  rw [← degree_curveDivisorEquiv, hW, Divisor.degree_add, Divisor.degree_principal]
  push_cast at hcon
  linarith

end Degree

end Poncelet
