module

public import PonceletAG.Scheme.LocalModelA
public import PonceletAG.AlgebraicGeometry.FunctionFieldChart

/-! # The function field of `S` is `K(A)(√-D)`

Let `D_k ∈ K(A)` be the dual conic `D = c(x)ᵀ adj(P_B) c(x)` divided by `x k²`, the rational
function of `D` on the chart `D₊(x k)` of `A` (`chartFunction`). Then `-D_k` is a square in
`K(S)` (`exists_sq_eq_neg_chartFunction_dualPoly`): the square root `2 s + b` of the discriminant
on the local model of `S → A`, divided by a unit. -/

@[expose] public section

universe u

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

namespace QuadraticForm

variable (Q : QuadraticForm K M)

/-- The chart `D₊(p) ≅ Spec K[x]/(Q, p - 1)` as an open immersion into the conic. -/
noncomputable abbrev chartι (p : MvPolynomial (Fin (Module.finrank K M)) K)
    (hp : p.IsHomogeneous 1) : Spec (.of (Q.chartRing p)) ⟶ Q.scheme :=
  (Q.chartIsoSpec p hp).inv ≫ (Proj.basicOpen Q.grading (Ideal.Quotient.mk _ p)).ι

/-- The rational function on the conic of an element `f / x kᵈ` of the chart ring of `D₊(x k)`. -/
noncomputable def chartFunction [IsIntegral Q.scheme] (k : Fin (Module.finrank K M))
    [Nonempty (Spec (.of (Q.chartRing (X k))))] :
    Q.chartRing (X k) →+* Q.scheme.functionField :=
  (Q.chartι (X k) (isHomogeneous_X K k)).toFunctionField.hom

end QuadraticForm

/-- **`-D` is a square in `K(S)`.** -/
theorem exists_sq_eq_neg_chartFunction_dualPoly [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) [IsIntegral A.scheme]
    [IsIntegral (S A B C)] [Surjective (sToA A B C)] :
    ∃ (k : Fin (Module.finrank K M)) (_ : Nonempty (Spec (.of (A.chartRing (X k)))))
      (y : (S A B C).functionField),
      y ^ 2 = (sToA A B C).functionFieldMap
        (-A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM))) := by
  -- A chart `D(gA)` of `A` and the matching chart of `S`.
  set z := Classical.arbitrary A.scheme
  obtain ⟨k, a, l, hz⟩ := exists_mem_chartAwayιA A B C hM hB hC z
  set g := chartUnit B C hM (X k) a l
  set gA := chartQuot A (X k) g
  have hX := isHomogeneous_X K k
  have hq := linOfVec_isHomogeneous (K := K) (M := M) a
  have : Nonempty (Spec (.of (Localization.Away gA))) := by
    obtain ⟨t, -⟩ := hz; exact ⟨t⟩
  have hcont := sToA_preimage_le_W_A A B C hM (X k) hX a gA
    (Dvd.intro _ (map_mul (chartQuot A (X k)) _ _).symm)
  have : Nonempty (Spec (.of (Localization.Away (sChartMap A B C (X k) (linOfVec a) gA)))) := by
    obtain ⟨s, hs⟩ := (sToA A B C).surjective z
    have hs' : s ∈ sToA A B C ⁻¹ᵁ (chartAwayιA A (X k) hX gA).opensRange := by
      rw [Scheme.Hom.mem_preimage, hs]; exact hz
    have := (range_sAwayιA A B C (X k) hX (linOfVec a) hq gA hcont).symm ▸
      (show s ∈ (sToA A B C ⁻¹ᵁ (chartAwayιA A (X k) hX gA).opensRange : Set _) from hs')
    obtain ⟨t, -⟩ := this
    exact ⟨t⟩
  have : Nontrivial (Localization.Away gA) := by
    obtain ⟨t⟩ := ‹Nonempty (Spec (.of (Localization.Away gA)))›
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨t⟩
  have : Nontrivial (Localization.Away g) :=
    (Localization.awayMap (chartQuot A (X k)).toRingHom g).domain_nontrivial
  have : Nonempty (Spec (.of (A.chartRing (X k)))) := by
    obtain ⟨t⟩ := ‹Nonempty (Spec (.of (Localization.Away gA)))›
    exact ⟨Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away gA))) t⟩
  obtain ⟨w, hw, hyR⟩ := exists_sq_eq_dualPoly_A A B C hM (X k) a l
  set yR := sqrtDualA A B C hM (X k) a l
  set jA := chartAwayιA A (X k) hX gA
  set jS := sAwayιA A B C (X k) hX (linOfVec a) hq gA
  -- Transport along `S → A`.
  have hcompat (r : Localization.Away gA) :
      (sToA A B C).functionFieldMap (jA.toFunctionField r) =
        jS.toFunctionField (Localization.awayMap (sChartMap A B C (X k) (linOfVec a)) gA r) :=
    Scheme.Hom.functionFieldMap_toFunctionField jA jS (sToA A B C) _
      (sAwayιA_sToA A B C (X k) hX (linOfVec a) hq gA) r
  -- On the chart `D(gA)`, the function of `D` is that of the chart `D₊(x k)`.
  have hchart (x : A.chartRing (X k)) :
      jA.toFunctionField (algebraMap _ (Localization.Away gA) x) = A.chartFunction k x := by
    have h := Scheme.Hom.functionFieldMap_toFunctionField (A.chartι (X k) hX) jA (𝟙 A.scheme)
      (CommRingCat.ofHom (algebraMap _ (Localization.Away gA)))
      (by rw [Category.comp_id]; rfl) x
    rw [Scheme.Hom.functionFieldMap_id] at h
    exact h.symm
  -- The square root.
  set ψS := jS.toFunctionField.hom
  set ψA := jA.toFunctionField.hom
  set Φ := (sToA A B C).functionFieldMap.hom
  set DK := A.chartFunction k (Ideal.Quotient.mk (Ideal.span {A.eqn, X k - 1}) (dualPoly B C hM))
  have key : ψS yR ^ 2 + Φ (ψA w) ^ 2 * Φ DK = 0 := by
    have h := congrArg ψS hyR
    rw [RingHom.map_add, RingHom.map_pow, RingHom.map_zero] at h
    have h₁ : ψS (Localization.awayMap (sChartMap A B C (X k) (linOfVec a)) gA
        (w ^ 2 * algebraMap (A.chartRing (X k)) (Localization.Away gA)
          (Ideal.Quotient.mk (Ideal.span {A.eqn, X k - 1}) (dualPoly B C hM)))) =
        Φ (ψA w) ^ 2 * Φ DK := by
      rw [← RingHom.map_pow, ← RingHom.map_mul]
      refine (hcompat _).symm.trans (congrArg Φ ?_)
      rw [RingHom.map_mul, RingHom.map_pow]
      exact congrArg _ (hchart _)
    rw [h₁] at h
    exact h
  set c := Φ (ψA w)
  have hc : c ≠ 0 := ((hw.map ψA).map Φ).ne_zero
  refine ⟨k, inferInstance, ψS yR / c, ?_⟩
  change (ψS yR / c) ^ 2 = Φ (-DK)
  rw [RingHom.map_neg, div_pow, eq_neg_of_add_eq_zero_left key, neg_div,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
