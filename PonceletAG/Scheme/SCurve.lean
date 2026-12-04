module

public import PonceletAG.Scheme.ProjectionLocallyFree
public import PonceletAG.Scheme.FlipDef
public import PonceletAG.Scheme.Branch
public import PonceletAG.Scheme.Regular
public import PonceletAG.Algebra.Closure
public import PonceletAG.AlgebraicGeometry.DoubleCover
public import PonceletAG.Scheme.Conic.PlaneCurve
public import PonceletAG.Scheme.Ramification
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Curves.Degree.RiemannHurwitz
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Modules.Differentials.Canonical
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # `S` as a curve of genus one

The geometric inputs of Poncelet's closure theorem. Over an algebraically closed field, assume `A`
and the point conic of `B` meet transversally (`Poncelet.Transversal`). Then:
* `S` is a proper integral curve with discrete valuation rings at its closed points
  (`isIntegral_S`, `isDiscreteValuationRing_stalk`), being regular there
  (`Poncelet.isRegularLocalRing_stalk_of_isClosed`);
* `S` has genus one (`genus_S`), by Riemann–Hurwitz for the double cover `S → A` of the conic
  `A`, of genus zero, ramified along a divisor of degree four
  (`Poncelet.relativeDegree_ramification_sToA`); so distinct closed points are not linearly
  equivalent (`eq_of_linearlyEquivalent`);
* the divisors `x + flipB x` (the fibres of `S → A`) are all linearly equivalent, and likewise
  `x + flipA x` (the fibres of `S → B`) (`linearlyEquivalent_flipB`, `linearlyEquivalent_flipA`). -/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Order

universe u

namespace Poncelet

/-! ### Curves over an algebraically closed field -/

section Curve

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} [X.Over (Spec ↧K)]

omit [IsAlgClosed K] [X.Over (Spec ↧K)] in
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
noncomputable def residueFieldSpecEquiv (p : Spec ↧K) :
    K ≃+* (Spec ↧K).residueField p :=
  have := p.isPrime
  (RingEquiv.ofBijective (algebraMap K p.asIdeal.ResidueField) (by
    have hmax : p.asIdeal.IsMaximal := p.isPrime.isMaximal'
    refine ⟨(algebraMap K _).injective, fun y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (Ideal.bijective_algebraMap_quotient_residueField p.asIdeal).2 y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨b, (IsScalarTower.algebraMap_apply K (K ⧸ p.asIdeal) _ b).symm⟩)).trans
    (Scheme.Spec.residueFieldIso ↧K p).commRingCatIsoToRingEquiv.symm

/-- Over an algebraically closed field, closed points of a curve have residue degree one. -/
private theorem residueDegree_eq_one [IsProper (X ↘ Spec ↧K)] (hX : ∀ y : X, coheight y ≤ 1)
    (x : CodimensionOnePoint X) : (X ↘ Spec ↧K).residueDegree x = 1 := by
  set f := X ↘ Spec ↧K
  have hne := f.residueDegree_ne_zero_of_isClosed (isClosed_singleton_of_coheight_le_one hX x)
  rw [Scheme.Hom.residueDegree_ne_zero_iff] at hne
  rw [Scheme.Hom.residueDegree_eq_one_iff]
  have : IsAlgClosed ((Spec ↧K).residueField (f x)) :=
    IsAlgClosed.of_ringEquiv K _ (residueFieldSpecEquiv (f x))
  let _ := (f.residueFieldMap x).hom.toAlgebra
  have : Module.Finite ((Spec ↧K).residueField (f x)) (X.residueField x) := hne
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- On a proper integral curve of genus one over an algebraically closed field, with discrete
valuation rings at its closed points, distinct closed points are not linearly equivalent. -/
private theorem eq_of_linearlyEquivalent_of_genus_eq_one [IsIntegral X] [IsNoetherian X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [IsProper (X ↘ Spec ↧K)] (hdim : topologicalKrullDim X = 1)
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

variable (hM : Module.finrank K M = 3) [NeZero (2 : K)] (hA : A.Nondegenerate)
  (hB : B.Nondegenerate) (hC : C.Nondegenerate)

/-! ### Geometric inputs -/

instance isProper_S : IsProper (S A B C ↘ Spec ↧K) := by
  change IsProper (sToA A B C ≫ A.toSpecK)
  infer_instance

instance isNoetherian_S : IsNoetherian (S A B C) := by
  have : LocallyOfFiniteType (S A B C ↘ Spec ↧K) := by
    change LocallyOfFiniteType (sToA A B C ≫ A.toSpecK)
    infer_instance
  have : IsLocallyNoetherian (S A B C) :=
    LocallyOfFiniteType.isLocallyNoetherian (S A B C ↘ Spec ↧K)
  have : CompactSpace (S A B C) :=
    (quasiCompact_iff_compactSpace (S A B C ↘ Spec ↧K)).mp inferInstance
  exact {}

variable (hT : Transversal A B C)

instance : (sToB A B C).IsOver (Spec ↧K) :=
  ⟨show sToProd A B C ≫ Limits.pullback.snd _ _ ≫ B.toSpecK =
      sToProd A B C ≫ Limits.pullback.fst _ _ ≫ A.toSpecK by
    rw [Limits.pullback.condition]⟩

/-- A finite flat morphism of finite presentation from a nonempty scheme onto a connected scheme
is surjective: its image is open and closed. -/
private theorem surjective_of_isFinite_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] [Nonempty X] [ConnectedSpace Y] : Surjective f := by
  have hcl : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  have hop : IsOpen (Set.range f) := f.isOpenMap.isOpen_range
  exact ⟨Set.range_eq_univ.mp (IsClopen.eq_univ ⟨hcl, hop⟩ (Set.range_nonempty f))⟩

include hM hB hC in
theorem isDominant_sToA [IsIntegral (S A B C)] [IsIntegral A.scheme] : IsDominant (sToA A B C) := by
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have : LocallyOfFinitePresentation (sToA A B C) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have := surjective_of_isFinite_of_flat (sToA A B C)
  infer_instance

/-- A finite flat finitely presented morphism to a connected scheme, one of whose fibres has at
most one point, has connected source: the images of two complementary clopen sets would both be
everything, so that fibre would meet both. -/
private theorem connectedSpace_of_subsingleton_fibre {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    [Flat f] [LocallyOfFinitePresentation f] [ConnectedSpace Y] [Nonempty X] (y : Y)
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

include hM hA hB hC hT in
/-- `S` is integral: its stalks are domains, since `S` is regular at its closed points
(`isRegularLocalRing_stalk_of_isClosed`), and it is connected because some fibre of `S → A` is a
single point. -/
theorem isIntegral_S [IsAlgClosed K] : IsIntegral (S A B C) := by
  have := A.isIntegral_scheme hM hA
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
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
  have : LocallyOfFinitePresentation (sToB A B C) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have := surjective_of_isFinite_of_flat (sToB A B C)
  infer_instance

include hM hA hB hC in
theorem topologicalKrullDim_S [IsIntegral (S A B C)] : topologicalKrullDim (S A B C) = 1 := by
  have := A.isIntegral_scheme hM hA
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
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

instance isSeparated_S : (S A B C).IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from (S A B C ↘ Spec ↧K)]; infer_instance⟩

include hM hA hB hC hT in
/-- **`S` has genus one**: `dim_K H¹(S, 𝒪_S) = 1`. By Riemann–Hurwitz for the double cover
`S → A` of the conic `A` of genus zero, `2g - 2 = 2 · (2 · 0 - 2) + 4`, where `4` is the length
of the ramification divisor (`Poncelet.relativeDegree_ramification_sToA`). -/
private theorem genus_S [IsAlgClosed K] :
    Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (S A B C)).obj 1) = 1 := by
  have := isIntegral_S A B C hM hA hB hC hT
  have := A.isIntegral_scheme hM hA
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have hfr := finrank_sToA A B C hM hB hC
  have : Surjective (sToA A B C) := (sToA A B C).one_le_finrank_iff_surjective.mp fun y ↦ by
    rw [hfr]; norm_num
  have : (S A B C).IsCurveOver K := ⟨topologicalKrullDim_S A B C hM hA hB hC⟩
  have := A.isCurveOver hM hA
  have : ∀ y : CodimensionOnePoint (S A B C),
      IsDiscreteValuationRing ((S A B C).presheaf.stalk (y : S A B C)) :=
    isDiscreteValuationRing_stalk A B C hM hA hB hC hT
  have := A.isDiscreteValuationRing_stalk_codimensionOnePoint hM hA
  have := Scheme.IsCurveOver.isNoetherian K A.scheme
  have := isSeparated_of_isCurveOver K A.scheme
  -- Both curves are smooth, so their differentials are invertible of degree `2g - 2`.
  have := Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField K (S A B C)
  have := Scheme.IsCurveOver.smoothOfRelativeDimension_one_of_perfectField K A.scheme
  have := isInvertible_relativeDifferentials K (X := S A B C)
  have := isInvertible_relativeDifferentials K (X := A.scheme)
  have hkS : IsIntegrallyClosedIn K (S A B C).functionField :=
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hkA : IsIntegrallyClosedIn K A.scheme.functionField :=
    TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  have hΩS := eulerDegree_relativeDifferentials (k := K) (X := S A B C)
    Scheme.IsCurveOver.isFunctionField hkS (Scheme.IsCurveOver.coheight_le_one (k := K))
    (Scheme.IsCurveOver.valuativeCriterion_existence K _)
  have hΩA := eulerDegree_relativeDifferentials (k := K) (X := A.scheme)
    Scheme.IsCurveOver.isFunctionField hkA (Scheme.IsCurveOver.coheight_le_one (k := K))
    (Scheme.IsCurveOver.valuativeCriterion_existence K _)
  -- The conic has genus zero.
  have hgA : A.scheme.genus K = 0 := by
    have hgen := SchemeWeilDivisor.genus_eq_genus_functionField (k := K) (X := A.scheme)
      (Scheme.IsCurveOver.valuativeCriterion_existence K _)
      (Scheme.IsCurveOver.coheight_le_one (k := K)) Scheme.IsCurveOver.isFunctionField hkA
    rw [A.genus_functionField hM hA] at hgen
    exact_mod_cast hgen
  -- `K(S) / K(A)` is a separable quadratic extension, so `S → A` is generically unramified.
  let _ := functionFieldAlgebra (sToA A B C)
  have hfrK := finrank_functionField (sToA A B C) hfr
  have := isGalois_functionField (K := K) (sToA A B C) hfr (flipBIso A B C hM hB hC)
    (flipB_sToA A B C hM hB hC) (flipB_ne_id A B C hM hB hC)
  have hcot := cotangentMap_ne_zero_of_isDominant_of_isSeparable K (sToA A B C) inferInstance
  have := mono_cotangentMap_of_ne_zero K (sToA A B C) hcot
  have hI := isEffectiveCartier_ramificationIdealSheaf K (sToA A B C)
  -- Riemann–Hurwitz.
  have hRH := eulerDegree_relativeDifferentials_eq_finrank_mul_add_ramification K (sToA A B C) hcot
  have hdeg : Module.finrank (sToA A B C).functionFieldMap.hom.fieldRange
      (S A B C).functionField = 2 := by
    have h := (sToA A B C).finrank_eq_finrank_fieldRange_functionFieldMap (genericPoint A.scheme)
    rw [hfr] at h
    exact h.symm
  have hr := finrank_subscheme_eq_relativeDegree K (Scheme.IsCurveOver.coheight_le_one (k := K))
    hI default
  rw [relativeDegree_ramification_sToA A B C hM hA hB hC hfrK hI] at hr
  rw [hdeg, hr] at hRH
  have hΩS' : InvertibleSheaf.eulerDegree K
      (⟨(S A B C).relativeDifferentials K, inferInstance⟩ : InvertibleSheaf (S A B C)) =
      2 * (S A B C).genus K - 2 := hΩS
  have hΩA' : InvertibleSheaf.eulerDegree K
      (⟨A.scheme.relativeDifferentials K, inferInstance⟩ : InvertibleSheaf A.scheme) =
      2 * A.scheme.genus K - 2 := hΩA
  rw [hΩS', hΩA', hgA] at hRH
  rw [← Scheme.genus_def]
  push_cast at hRH
  omega

include hM hA hB hC hT in
/-- The fibres `x + flipB x` of `S → A` are all linearly equivalent. -/
theorem linearlyEquivalent_flipB [IsAlgClosed K] [IsIntegral (S A B C)]
    (x y : CodimensionOnePoint (S A B C)) :
    WeilDivisor.ofPoint x + WeilDivisor.ofPoint (σB A B C hM hB hC x) -
        (WeilDivisor.ofPoint y + WeilDivisor.ofPoint (σB A B C hM hB hC y)) ∈
      (WeilDivisor.OrderSystem.ofScheme (S A B C)).principalSubgroup := by
  have := isDiscreteValuationRing_stalk A B C hM hA hB hC hT
  have : (S A B C).IsCurveOver K := ⟨topologicalKrullDim_S A B C hM hA hB hC⟩
  have := A.isCurveOver hM hA
  have := A.isDiscreteValuationRing_stalk_codimensionOnePoint hM hA
  have := isDominant_sToA A B C hM hB hC
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  exact add_sub_add_mem_principalSubgroup (sToA A B C) (finrank_sToA A B C hM hB hC)
    (A.genus_functionField hM hA) (flipBIso A B C hM hB hC) (flipB_sToA A B C hM hB hC)
    (flipB_ne_id A B C hM hB hC) x y

include hM hA hB hC hT in
/-- The fibres `x + flipA x` of `S → B` are all linearly equivalent. -/
theorem linearlyEquivalent_flipA [IsAlgClosed K] [IsIntegral (S A B C)]
    (x y : CodimensionOnePoint (S A B C)) :
    WeilDivisor.ofPoint x + WeilDivisor.ofPoint (σA A B C hM hA hC x) -
        (WeilDivisor.ofPoint y + WeilDivisor.ofPoint (σA A B C hM hA hC y)) ∈
      (WeilDivisor.OrderSystem.ofScheme (S A B C)).principalSubgroup := by
  have := isDiscreteValuationRing_stalk A B C hM hA hB hC hT
  have : (S A B C).IsCurveOver K := ⟨topologicalKrullDim_S A B C hM hA hB hC⟩
  have := B.isCurveOver hM hB
  have := B.isDiscreteValuationRing_stalk_codimensionOnePoint hM hB
  have := isDominant_sToB A B C hM hA hC
  have := isFinite_sToB A B C hM hA hC
  have := flat_sToB A B C hM hA hC
  exact add_sub_add_mem_principalSubgroup (sToB A B C) (finrank_sToB A B C hM hA hC)
    (B.genus_functionField hM hB) (flipAIso A B C hM hA hC) (flipA_sToB A B C hM hA hC)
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

end Poncelet
