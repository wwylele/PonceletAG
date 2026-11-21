module

public import PonceletAG.Involution
public import PonceletAG.Branch
public import PonceletAG.Transversal
public import PonceletAG.Regular
public import PonceletAG.Closure
public import PonceletAG.Fibre
public import PonceletAG.Conic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible

/-! # Poncelet's closure theorem

Over an algebraically closed field, assume `A` and the point conic of `B` meet transversally
(`Poncelet.Transversal`); then `S` is regular at its closed points
(`Poncelet.isRegularLocalRing_stalk_of_isClosed`), hence integral with discrete valuation rings
there. The Poncelet map `T = flipA ∘ flipB` acts on the
closed points of `S`. If `Tⁿ` fixes one closed point, it fixes every closed point
(`Poncelet.iterate_eq_of_iterate_eq_flip`).

The proof is the divisor-class argument of `Poncelet.iterate_eq_of_iterate_eq`, with inputs:
* `S` is a proper integral curve with discrete valuation rings at its closed points;
* `S` has genus one, so distinct closed points are not linearly equivalent
  (`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.eq_of_linearlyEquivalent_ofPoint_of_genus_pos`);
* the divisors `x + flipB x` (the fibres of `S → A`) are all linearly equivalent, and likewise
  `x + flipA x` (the fibres of `S → B`). -/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Order

universe u

namespace Poncelet

/-! ### Curves over an algebraically closed field -/

section Curve

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

omit [IsAlgClosed K] [X.Over (Spec (.of K))] in
/-- A codimension-one point is closed when every point has coheight at most one. -/
theorem isClosed_singleton_of_coheight_le_one (hX : ∀ y : X, coheight y ≤ 1)
    (x : CodimensionOnePoint X) : IsClosed {(x : X)} := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hs : (x : X) ⤳ z := specializes_iff_mem_closure.mpr hz
  by_contra hne
  have hlt : z < (x : X) := ⟨hs, fun h' ↦ hne (Set.mem_singleton_iff.mpr
    (hs.antisymm (h' : z ⤳ (x : X))).symm.eq)⟩
  have h := coheight_add_one_le hlt
  rw [x.property] at h
  have := (hX z)
  have : (1 : ℕ∞) + 1 ≤ 1 := h.trans this
  norm_num at this

omit [IsAlgClosed K] in
/-- The residue field of `Spec K` at its point is `K`. -/
noncomputable def residueFieldSpecEquiv (p : Spec (.of K)) :
    K ≃+* (Spec (.of K)).residueField p :=
  have := p.isPrime
  (RingEquiv.ofBijective (algebraMap K p.asIdeal.ResidueField) (by
    have hmax : p.asIdeal.IsMaximal := p.isPrime.isMaximal'
    refine ⟨(algebraMap K _).injective, fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (Ideal.bijective_algebraMap_quotient_residueField p.asIdeal).2 y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨b, (IsScalarTower.algebraMap_apply K (K ⧸ p.asIdeal) _ b).symm⟩)).trans
    (Scheme.Spec.residueFieldIso (.of K) p).commRingCatIsoToRingEquiv.symm

/-- Over an algebraically closed field, closed points of a curve have residue degree one. -/
theorem residueDegree_eq_one [IsProper (X ↘ Spec (.of K))] (hX : ∀ y : X, coheight y ≤ 1)
    (x : CodimensionOnePoint X) : (X ↘ Spec (.of K)).residueDegree x = 1 := by
  set f := X ↘ Spec (.of K)
  have hne := f.residueDegree_ne_zero_of_isClosed (isClosed_singleton_of_coheight_le_one hX x)
  rw [Scheme.Hom.residueDegree_ne_zero_iff] at hne
  rw [Scheme.Hom.residueDegree_eq_one_iff]
  have : IsAlgClosed ((Spec (.of K)).residueField (f x)) :=
    IsAlgClosed.of_ringEquiv K _ (residueFieldSpecEquiv (f x))
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite ((Spec (.of K)).residueField (f x)) (X.residueField x) := hne
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- On a proper integral curve of genus one over an algebraically closed field, with discrete
valuation rings at its closed points, distinct closed points are not linearly equivalent. -/
theorem eq_of_linearlyEquivalent_of_genus_eq_one [IsIntegral X] [IsNoetherian X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [IsProper (X ↘ Spec (.of K))] (hdim : topologicalKrullDim X = 1)
    (hg : Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 1)
    (x y : CodimensionOnePoint X)
    (h : WeilDivisor.ofPoint x - WeilDivisor.ofPoint y ∈
      (WeilDivisor.OrderSystem.ofScheme X).principalSubgroup) : x = y := by
  have hfact : Fact (∀ y : X, coheight y ≤ 1) :=
    ⟨fun y ↦ by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans hdim.le⟩
  have := finiteDimensional_cohomology_one_trivial_of_isProper K hdim
  exact SchemeWeilDivisor.eq_of_linearlyEquivalent_ofPoint_of_genus_pos K
    (TauCeti.isIntegrallyClosedIn_of_isAlgClosed (k := K))
    (by rw [Scheme.genus_def, hg]; exact one_pos)
    (residueDegree_eq_one hfact.out x)
    ((WeilDivisor.OrderSystem.ofScheme X).linearlyEquivalent_iff.mpr h)

end Curve

end Poncelet

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

namespace Poncelet

variable [NeZero (2 : K)] (hM : Module.finrank K M = 3) (hA : A.polarBilin.Nondegenerate)
  (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate)

/-- `flipB` as an automorphism of `S`. -/
noncomputable def flipBIso : S A B C ≅ S A B C :=
  ⟨flipB A B C hM hB hC, flipB A B C hM hB hC, flipB_flipB .., flipB_flipB ..⟩

/-- `flipA` as an automorphism of `S`. -/
noncomputable def flipAIso : S A B C ≅ S A B C :=
  ⟨flipA A B C hM hA hC, flipA A B C hM hA hC, flipA_flipA .., flipA_flipA ..⟩

/-- `flipB` on the closed points of `S`. -/
noncomputable abbrev σB : CodimensionOnePoint (S A B C) → CodimensionOnePoint (S A B C) :=
  Scheme.Iso.codimensionOnePoint (flipBIso A B C hM hB hC)

/-- `flipA` on the closed points of `S`. -/
noncomputable abbrev σA : CodimensionOnePoint (S A B C) → CodimensionOnePoint (S A B C) :=
  Scheme.Iso.codimensionOnePoint (flipAIso A B C hM hA hC)

/-! ### Geometric inputs -/

instance isProper_S : IsProper (S A B C ↘ Spec (.of K)) := by
  change IsProper (sToA A B C ≫ A.toSpecK)
  infer_instance

instance isNoetherian_S : IsNoetherian (S A B C) := by
  have : LocallyOfFiniteType (S A B C ↘ Spec (.of K)) := by
    change LocallyOfFiniteType (sToA A B C ≫ A.toSpecK)
    infer_instance
  have : IsLocallyNoetherian (S A B C) :=
    LocallyOfFiniteType.isLocallyNoetherian (S A B C ↘ Spec (.of K))
  have : CompactSpace (S A B C) :=
    (quasiCompact_iff_compactSpace (S A B C ↘ Spec (.of K))).mp inferInstance
  exact {}

variable (hT : Transversal A B C)

instance : (sToB A B C).IsOver (Spec (.of K)) :=
  ⟨show sToProd A B C ≫ Limits.pullback.snd _ _ ≫ B.toSpecK =
      sToProd A B C ≫ Limits.pullback.fst _ _ ≫ A.toSpecK by
    rw [Limits.pullback.condition]⟩

omit [NeZero (2 : K)] in
include hM in
/-- A nondegenerate conic is integral. -/
theorem isIntegral_conic (Q : QuadraticForm K M) (hQ : Q.polarBilin.Nondegenerate) :
    IsIntegral Q.scheme :=
  Q.isIntegral_scheme hM hQ

omit [NeZero (2 : K)] in
include hM in
/-- A nondegenerate conic over an algebraically closed field has genus zero. -/
theorem genus_functionField_conic [IsAlgClosed K] (Q : QuadraticForm K M)
    (hQ : Q.polarBilin.Nondegenerate) [IsIntegral Q.scheme] :
    TauCeti.genus K Q.scheme.functionField = 0 :=
  Q.genus_functionField hM hQ

omit [NeZero (2 : K)] in
include hM in
/-- A nondegenerate conic is smooth over `K`: it is a nonsingular plane curve. -/
theorem smooth_conic (Q : QuadraticForm K M) (hQ : Q.polarBilin.Nondegenerate) :
    Smooth (Q.scheme ↘ Spec (.of K)) := by
  have := Q.fact_irreducible_planeEqn hM hQ
  have := projectivePlaneCurve.smoothOfRelativeDimension (Q.planeEqn_isHomogeneous hM)
    (Q.planeEqn_smooth hM hQ)
  have := SmoothOfRelativeDimension.smooth 1
    (projectivePlaneCurve (Q.planeEqn_isHomogeneous hM) ↘ Spec (.of K))
  rw [← Q.planeCurveIso_hom_over hM]
  infer_instance

omit [NeZero (2 : K)] in
include hM in
theorem isFunctionField_conic (Q : QuadraticForm K M) (hQ : Q.polarBilin.Nondegenerate)
    [IsIntegral Q.scheme] : TauCeti.IsFunctionField K Q.scheme.functionField :=
  Q.isFunctionField_functionField hM hQ

omit [NeZero (2 : K)] in
/-- A finite flat morphism of finite presentation from a nonempty scheme onto a connected scheme
is surjective: its image is open and closed. -/
theorem surjective_of_isFinite_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [Nonempty X] [ConnectedSpace Y] : Surjective f := by
  have hcl : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hop : IsOpen (Set.range f) := f.isOpenMap.isOpen_range
  exact ⟨Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hcl, hop⟩ (Set.range_nonempty f))⟩

omit [NeZero (2 : K)] in
theorem isLocallyNoetherian_conic (Q : QuadraticForm K M) : IsLocallyNoetherian Q.scheme := by
  have : LocallyOfFiniteType (Q.scheme ↘ Spec (.of K)) := by
    change LocallyOfFiniteType Q.toSpecK
    infer_instance
  exact LocallyOfFiniteType.isLocallyNoetherian (Q.scheme ↘ Spec (.of K))

include hM hB hC in
theorem isDominant_sToA [IsIntegral (S A B C)] [IsIntegral A.scheme] : IsDominant (sToA A B C) := by
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have := isLocallyNoetherian_conic A
  have : LocallyOfFinitePresentation (sToA A B C) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have := surjective_of_isFinite_of_flat (sToA A B C)
  infer_instance

/-- `flipB` is not the identity. -/
theorem flipB_ne_id [IsIntegral (S A B C)] : flipB A B C hM hB hC ≠ 𝟙 _ :=
  _root_.flipB_ne_id A B C hM hB hC

omit [NeZero (2 : K)] in
/-- A finite flat finitely presented morphism to a connected scheme, one of whose fibres has at
most one point, has connected source: the images of two complementary clopen sets would both be
everything, so that fibre would meet both. -/
theorem connectedSpace_of_subsingleton_fibre {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [ConnectedSpace Y] [Nonempty X] (y : Y)
    (hy : ∀ x₁ x₂ : X, f x₁ = y → f x₂ = y → x₁ = x₂) : ConnectedSpace X := by
  rw [connectedSpace_iff_clopen]
  refine ⟨‹_›, fun U hU ↦ ?_⟩
  by_contra h
  push Not at h
  have himg (s : Set X) (hs : IsClopen s) (hne : s.Nonempty) : f '' s = Set.univ :=
    IsClopen.eq_univ ⟨f.isClosedMap _ hs.1, f.isOpenMap _ hs.2⟩ (hne.image _)
  obtain ⟨x₁, hx₁, h₁⟩ : y ∈ f '' U := by
    rw [himg U hU h.1]; trivial
  obtain ⟨x₂, hx₂, h₂⟩ : y ∈ f '' Uᶜ := by
    rw [himg Uᶜ hU.compl (Set.nonempty_compl.mpr h.2)]; trivial
  exact hx₂ (hy x₁ x₂ h₁ h₂ ▸ hx₁)

include hM hB hC in
/-- Over an algebraically closed field, some fibre of `S → A` has a single point: over a point of
`A` on the conic `C`-dual to `B`, the two tangents to `B` coincide (`Branch.lean`). -/
theorem exists_subsingleton_fibre_sToA [IsAlgClosed K] :
    ∃ a : A.scheme, ∀ z₁ z₂ : S A B C, sToA A B C z₁ = a → sToA A B C z₂ = a → z₁ = z₂ :=
  _root_.exists_subsingleton_fibre_sToA A B C hM hB hC

include hM hA hB hC hT in
/-- `S` is integral: its stalks are domains, since `S` is regular at its closed points
(`isRegularLocalRing_stalk_of_isClosed`), and it is connected because some fibre of `S → A` is a
single point. -/
theorem isIntegral_S [IsAlgClosed K] : IsIntegral (S A B C) := by
  have := isIntegral_conic hM A hA
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have := isLocallyNoetherian_conic A
  have : LocallyOfFinitePresentation (sToA A B C) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : Surjective (sToA A B C) := (sToA A B C).one_le_finrank_iff_surjective.mp fun y ↦ by
    rw [finrank_sToA A B C hM hB hC]; norm_num
  have : Nonempty (S A B C) :=
    ⟨((sToA A B C).surjective (Classical.arbitrary A.scheme)).choose⟩
  obtain ⟨a, ha⟩ := exists_subsingleton_fibre_sToA A B C hM hB hC
  have := connectedSpace_of_subsingleton_fibre (sToA A B C) a ha
  have hdom (z : S A B C) : IsDomain ((S A B C).presheaf.stalk z) := by
    obtain ⟨w, hw, hwc⟩ := IsClosed.exists_closed_singleton (isClosed_closure (s := {z}))
      ⟨z, subset_closure rfl⟩
    have hzw : z ⤳ w := specializes_iff_mem_closure.mpr hw
    have := isRegularLocalRing_stalk_of_isClosed A B C hM hA hB hC hT w hwc
    let := ((S A B C).presheaf.stalkSpecializes hzw).hom.toAlgebra
    have := TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hzw
    exact IsLocalization.isDomain_of_le_nonZeroDivisors (R := (S A B C).presheaf.stalk w)
      (M := ((IsLocalRing.maximalIdeal ((S A B C).presheaf.stalk z)).comap
        ((S A B C).presheaf.stalkSpecializes hzw).hom).primeCompl) _
      (Ideal.primeCompl_le_nonZeroDivisors _)
  have := TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk (S A B C) hdom
  have : ∀ z : S A B C, _root_.IsReduced ((S A B C).presheaf.stalk z) := fun z ↦ by
    have := hdom z; infer_instance
  have : IsReduced (S A B C) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced (S A B C)

include hM hA hC in
theorem isDominant_sToB [IsIntegral (S A B C)] [IsIntegral B.scheme] : IsDominant (sToB A B C) := by
  have := isFinite_sToB A B C hM hA hC
  have := flat_sToB A B C hM hA hC
  have := isLocallyNoetherian_conic B
  have : LocallyOfFinitePresentation (sToB A B C) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have := surjective_of_isFinite_of_flat (sToB A B C)
  infer_instance

include hM hA hB hC in
theorem topologicalKrullDim_S [IsIntegral (S A B C)] : topologicalKrullDim (S A B C) = 1 := by
  have := isIntegral_conic hM A hA
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have := isLocallyNoetherian_conic A
  have : LocallyOfFinitePresentation (sToA A B C) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have := surjective_of_isFinite_of_flat (sToA A B C)
  rw [(sToA A B C).topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite]
  exact A.topologicalKrullDim_scheme hM hA

include hM hA hB hC hT in
/-- The closed points of `S` have discrete valuation rings as stalks: `S` is regular there. -/
theorem isDiscreteValuationRing_stalk [IsAlgClosed K] [IsIntegral (S A B C)]
    (y : CodimensionOnePoint (S A B C)) :
    IsDiscreteValuationRing ((S A B C).presheaf.stalk (y : S A B C)) := by
  have hdim : ∀ z : S A B C, coheight z ≤ 1 := fun z ↦ by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim z).trans
      (topologicalKrullDim_S A B C hM hA hB hC).le
  have := isRegularLocalRing_stalk_of_isClosed A B C hM hA hB hC hT y
    (isClosed_singleton_of_coheight_le_one hdim y)
  infer_instance

/-- `flipA` is not the identity. -/
theorem flipA_ne_id [IsIntegral (S A B C)] : flipA A B C hM hA hC ≠ 𝟙 _ :=
  _root_.flipA_ne_id A B C hM hA hC

omit [NeZero (2 : K)] in
theorem isSeparated_S : (S A B C).IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from (S A B C ↘ Spec (.of K))]; infer_instance⟩

omit [NeZero (2 : K)] in
theorem valuativeCriterion_S : ValuativeCriterion.Existence (S A B C ↘ Spec (.of K)) :=
  (UniversallyClosed.eq_valuativeCriterion ▸
    (inferInstance : UniversallyClosed (S A B C ↘ Spec (.of K)))).1

include hM hA hB hC hT in
/-- **Regularity of `S` makes the dual conic transversal to `A`**: on every chart `D₊(x k)` of `A`,
`D/x_k²` is a nonzero rational function, and at every place of `K(A)` the divisor of `D` on `A`
(the order of `D/x_k²` plus twice the line at infinity) has coefficient at most one. -/
theorem dualPoly_transversal [IsAlgClosed K] [IsIntegral A.scheme] (k : Fin (Module.finrank K M))
    [Nonempty (Spec (.of (A.chartRing (MvPolynomial.X k))))] :
    A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM)) ≠ 0 ∧
      ∀ P : TauCeti.Place K A.scheme.functionField,
        P.ord (A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM))) +
          2 * ((-P.ord (A.chartCoords hM k 0) ⊔ 0) ⊔ (-P.ord (A.chartCoords hM k 1) ⊔ 0)) ≤ 1 := by
  have := isIntegral_S A B C hM hA hB hC hT
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have : Surjective (sToA A B C) := (sToA A B C).one_le_finrank_iff_surjective.mp fun y ↦ by
    rw [finrank_sToA A B C hM hB hC]; norm_num
  -- `A` is a smooth proper curve.
  have : Smooth (A.scheme ↘ Spec (.of K)) := smooth_conic hM A hA
  have : ∀ z : A.scheme, IsRegularLocalRing (A.scheme.presheaf.stalk z) :=
    isRegularLocalRing_stalk_of_smooth (A.scheme ↘ Spec (.of K))
  have hDVRA : ∀ x : CodimensionOnePoint A.scheme,
      IsDiscreteValuationRing (A.scheme.presheaf.stalk (x : A.scheme)) := fun x ↦ inferInstance
  have hdimA := A.topologicalKrullDim_scheme hM hA
  have hcohA (x : A.scheme) : coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans hdimA.le
  have hexA : ValuativeCriterion.Existence (A.scheme ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed A.toSpecK)).1
  have hdimS := topologicalKrullDim_S A B C hM hA hB hC
  have hfin := finrank_functionField (sToA A B C) (finrank_sToA A B C hM hB hC)
  -- At every place, transversality in the chart of the centre transfers to the chart `k`.
  have key (P : TauCeti.Place K A.scheme.functionField) :
      A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM)) ≠ 0 ∧
      P.ord (A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM))) +
        2 * ((-P.ord (A.chartCoords hM k 0) ⊔ 0) ⊔ (-P.ord (A.chartCoords hM k 1) ⊔ 0)) ≤ 1 := by
    obtain ⟨a, rfl⟩ := CodimensionOnePoint.toPlace_surjective hexA hcohA P
    obtain ⟨k', _, hcoord, h0, h1⟩ := exists_chart_ord_dualPoly_le_one A B C hM hB hC hdimS.le
      hdimA.le (isDiscreteValuationRing_stalk A B C hM hA hB hC hT) hfin a a.property
    exact A.ord_add_two_mul_le_of_chart hM (dualPoly_isHomogeneous B C hM) _ k k' hcoord h0 h1
  obtain ⟨P⟩ := TauCeti.Place.nonempty (A.isFunctionField_functionField hM hA)
  exact ⟨(key P).1, fun P ↦ (key P).2⟩

include hM hA hB hC hT in
/-- `S` has genus one: `dim_K H¹(S, 𝒪_S) = 1`. -/
theorem genus_S [IsAlgClosed K] :
    Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (S A B C)).obj 1) = 1 := by
  have := isIntegral_S A B C hM hA hB hC hT
  have := isIntegral_conic hM A hA
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have : Surjective (sToA A B C) := (sToA A B C).one_le_finrank_iff_surjective.mp fun y ↦ by
    rw [finrank_sToA A B C hM hB hC]; norm_num
  have hg := genus_functionField_S A B C hM hA hB hC (finrank_sToA A B C hM hB hC)
    (fun k _ ↦ (dualPoly_transversal A B C hM hA hB hC hT k).1)
    (fun k _ P ↦ (dualPoly_transversal A B C hM hA hB hC hT k).2 P)
  have : (S A B C).IsCurveOver K := ⟨topologicalKrullDim_S A B C hM hA hB hC⟩
  have : ∀ y : CodimensionOnePoint (S A B C),
      IsDiscreteValuationRing ((S A B C).presheaf.stalk (y : S A B C)) :=
    isDiscreteValuationRing_stalk A B C hM hA hB hC hT
  have := isSeparated_S A B C
  have hgen := SchemeWeilDivisor.genus_eq_genus_functionField (k := K) (X := S A B C)
    (Scheme.IsCurveOver.valuativeCriterion_existence K _)
    (Scheme.IsCurveOver.coheight_le_one (k := K)) Scheme.IsCurveOver.isFunctionField
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  rw [Scheme.genus_def, hg] at hgen
  exact hgen

include hM hA hB hC hT in
/-- The fibres `x + flipB x` of `S → A` are all linearly equivalent. -/
theorem linearlyEquivalent_flipB [IsAlgClosed K] [IsIntegral (S A B C)]
    (x y : CodimensionOnePoint (S A B C)) :
    WeilDivisor.ofPoint x + WeilDivisor.ofPoint (σB A B C hM hB hC x) -
        (WeilDivisor.ofPoint y + WeilDivisor.ofPoint (σB A B C hM hB hC y)) ∈
      (WeilDivisor.OrderSystem.ofScheme (S A B C)).principalSubgroup := by
  have := isDiscreteValuationRing_stalk A B C hM hA hB hC hT
  have := isIntegral_conic hM A hA
  have := isDominant_sToA A B C hM hB hC
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have := isSeparated_S A B C
  have hdim : ∀ z : S A B C, coheight z ≤ 1 := fun z ↦ by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim z).trans
      (topologicalKrullDim_S A B C hM hA hB hC).le
  exact add_sub_add_mem_principalSubgroup (sToA A B C) (finrank_sToA A B C hM hB hC)
    (valuativeCriterion_S A B C) hdim (isFunctionField_conic hM A hA)
    (isFunctionField_functionField_of_forall_coheight_le_one_of_coheight_eq_one K hdim x.property)
    (genus_functionField_conic hM A hA) (flipBIso A B C hM hB hC) (flipB_sToA A B C hM hB hC)
    (flipB_ne_id A B C hM hB hC) x y

include hM hA hB hC hT in
/-- The fibres `x + flipA x` of `S → B` are all linearly equivalent. -/
theorem linearlyEquivalent_flipA [IsAlgClosed K] [IsIntegral (S A B C)]
    (x y : CodimensionOnePoint (S A B C)) :
    WeilDivisor.ofPoint x + WeilDivisor.ofPoint (σA A B C hM hA hC x) -
        (WeilDivisor.ofPoint y + WeilDivisor.ofPoint (σA A B C hM hA hC y)) ∈
      (WeilDivisor.OrderSystem.ofScheme (S A B C)).principalSubgroup := by
  have := isDiscreteValuationRing_stalk A B C hM hA hB hC hT
  have := isIntegral_conic hM B hB
  have := isDominant_sToB A B C hM hA hC
  have := isFinite_sToB A B C hM hA hC
  have := flat_sToB A B C hM hA hC
  have := isSeparated_S A B C
  have hdim : ∀ z : S A B C, coheight z ≤ 1 := fun z ↦ by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim z).trans
      (topologicalKrullDim_S A B C hM hA hB hC).le
  exact add_sub_add_mem_principalSubgroup (sToB A B C) (finrank_sToB A B C hM hA hC)
    (valuativeCriterion_S A B C) hdim (isFunctionField_conic hM B hB)
    (isFunctionField_functionField_of_forall_coheight_le_one_of_coheight_eq_one K hdim x.property)
    (genus_functionField_conic hM B hB) (flipAIso A B C hM hA hC) (flipA_sToB A B C hM hA hC)
    (flipA_ne_id A B C hM hA hC) x y

/-! ### The closure theorem -/

include hM hA hB hC hT in
/-- Distinct closed points of `S` are not linearly equivalent. -/
theorem eq_of_linearlyEquivalent [IsAlgClosed K] [IsIntegral (S A B C)]
    (x y : CodimensionOnePoint (S A B C))
    (h : WeilDivisor.ofPoint x - WeilDivisor.ofPoint y ∈
      (WeilDivisor.OrderSystem.ofScheme (S A B C)).principalSubgroup) : x = y := by
  have := isDiscreteValuationRing_stalk A B C hM hA hB hC hT
  exact eq_of_linearlyEquivalent_of_genus_eq_one (topologicalKrullDim_S A B C hM hA hB hC)
    (genus_S A B C hM hA hB hC hT) x y h

include hT in
/-- **Poncelet's closure theorem.** If the Poncelet map `flipA ∘ flipB` returns some closed point
of `S` to itself after `n` steps, it returns every closed point to itself after `n` steps. -/
theorem iterate_eq_of_iterate_eq_flip [IsAlgClosed K] (n : ℕ) (x₀ : CodimensionOnePoint (S A B C))
    (h₀ : (σA A B C hM hA hC ∘ σB A B C hM hB hC)^[n] x₀ = x₀)
    (y : CodimensionOnePoint (S A B C)) :
    (σA A B C hM hA hC ∘ σB A B C hM hB hC)^[n] y = y := by
  have := isIntegral_S A B C hM hA hB hC hT
  exact iterate_eq_of_iterate_eq _ WeilDivisor.ofPoint _ _
    (linearlyEquivalent_flipB A B C hM hA hB hC hT) (linearlyEquivalent_flipA A B C hM hA hB hC hT)
    (eq_of_linearlyEquivalent A B C hM hA hB hC hT) n x₀ h₀ y

end Poncelet
