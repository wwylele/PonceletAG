module

public import PonceletAG.Scheme.Conic.PlaneCurve
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import PonceletAG.AlgebraicGeometry.FunctionFieldChart
public import PonceletAG.AlgebraicGeometry.PlaceChart

/-! # The function field of a conic

The chart `D₊(x k) ≅ Spec K[x]/(Q, x k - 1)` of an integral conic gives rational functions
`chartFunction k : K[x]/(Q, x k - 1) → K(Q)`; the coordinate `x i / x k` is `coordFunction k i`,
and a polynomial `f` maps to `f` evaluated at the coordinates (`chartFunction_mk`). On overlaps
the chart functions differ by the transition function `x k / x k'`
(`chartFunction_transition`). For `finrank K M = 3`, the two affine coordinates `chartCoords`
of a chart generate `K(Q)` (`adjoin_chartCoords`), and the order of a quadratic `D / x_k²` at a
place, corrected by the poles of the coordinates, does not depend on the chart
(`ord_add_two_mul_le_of_chart`). -/

@[expose] public section

universe u

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits
open scoped IntermediateField

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace QuadraticForm

section Chart

variable (Q : QuadraticForm K M)

/-- The chart `D₊(p) ≅ Spec K[x]/(Q, p - 1)` as an open immersion into the conic. -/
noncomputable abbrev chartι (p : MvPolynomial (Fin (Module.finrank K M)) K)
    (hp : p.IsHomogeneous 1) : Spec ↧(Q.chartRing p) ⟶ Q.scheme :=
  (Q.chartIsoSpec p hp).inv ≫ (Proj.basicOpen Q.grading (Ideal.Quotient.mk _ p)).ι

/-- The rational function on the conic of an element `f / x kᵈ` of the chart ring of `D₊(x k)`. -/
noncomputable def chartFunction [IsIntegral Q.scheme] (k : Fin (Module.finrank K M))
    [Nonempty (Spec ↧(Q.chartRing (X k)))] :
    Q.chartRing (X k) →+* Q.scheme.functionField :=
  (Q.chartι (X k) (isHomogeneous_X K k)).toFunctionField.hom

end Chart

/-! ### Chart functions -/

section ChartFunction

variable (Q : QuadraticForm K M) [IsIntegral Q.scheme] (k : Fin (Module.finrank K M))
  [Nonempty (Spec ↧(Q.chartRing (X k)))]

/-- Rational functions of the chart are `K`-linear. -/
private theorem chartFunction_algebraMap (c : K) :
    Q.chartFunction k (algebraMap K _ c) = algebraMap K Q.scheme.functionField c := by
  have hj : Q.chartι (X k) (isHomogeneous_X K k) ≫ (Q.scheme ↘ Spec ↧K) =
      Spec.map (CommRingCat.ofHom (algebraMap K (Q.chartRing (X k)))) := by
    rw [Category.assoc]
    exact Q.chartIsoSpec_inv_ι_toSpecK (X k) _
  exact Scheme.Hom.toFunctionField_algebraMap _ hj c

/-- The coordinate `x i / x k` as a rational function on the conic. -/
noncomputable abbrev coordFunction (i : Fin (Module.finrank K M)) : Q.scheme.functionField :=
  Q.chartFunction k (Ideal.Quotient.mk _ (X i))

/-- The rational function of `f / x kᵈ` is `f` evaluated at the coordinates. -/
theorem chartFunction_mk (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    Q.chartFunction k (Ideal.Quotient.mk _ f) = aeval (Q.coordFunction k) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← Q.chartFunction_algebraMap k a]
    rfl
  | add p q hp hq =>
    rw [map_add, RingHom.map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, RingHom.map_mul, hp, map_mul, aeval_X]

theorem coordFunction_self : Q.coordFunction k k = 1 := by
  rw [coordFunction, Q.chartRing_mk_p, RingHom.map_one]

end ChartFunction

/-! ### Chart transitions -/

section Transition

variable (Q : QuadraticForm K M) [IsIntegral Q.scheme] (k : Fin (Module.finrank K M))
  [Nonempty (Spec ↧(Q.chartRing (X k)))]

instance : Nonempty (Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal (X k))) := by
  obtain ⟨t⟩ := ‹Nonempty (Spec ↧(Q.chartRing (X k)))›
  exact ⟨(Q.chartIsoSpec (X k) (isHomogeneous_X K k)).inv t⟩

/-- The rational function of `q / x k` is the germ of the section `q / x k` of `D₊(x k)`. -/
private theorem chartFunction_eq_germ (q : MvPolynomial (Fin (Module.finrank K M)) K)
    (hq : q.IsHomogeneous 1) : Q.chartFunction k (Ideal.Quotient.mk _ q) =
      Q.scheme.germToFunctionField (Proj.basicOpen Q.grading (Ideal.Quotient.mk _ (X k)))
        (Q.ratio q hq k) := by
  set j := Q.chartι (X k) (isHomogeneous_X K k)
  set U := Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal (X k))
  set e := Q.chartIsoSpec (X k) (isHomogeneous_X K k)
  have := j.isDominant_of_isOpenImmersion
  have : IsIntegral (Spec ↧(Q.chartRing (X k))) := isIntegral_of_isOpenImmersion j
  apply j.functionFieldMap.hom.injective
  have h1 := congr(($(j.toFunctionField_functionFieldMap)).hom (Ideal.Quotient.mk _ q))
  have h2 := congr(($(Scheme.Hom.germToFunctionField_functionFieldMap j U)).hom (Q.ratio q hq k))
  refine Eq.trans h1 (Eq.trans ?_ h2.symm)
  -- Both sides are germs of the same section of `Spec (K[x]/(Q, x k - 1))`.
  have hhom := Q.chartIsoSpec_hom_appTop (X k) (isHomogeneous_X K k) q hq
  have hinv : e.inv.appTop (U.topIso.inv (Q.ratio q hq k)) =
      (Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ q) := by
    rw [← hhom, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id]
    rfl
  have hι : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have hkey : j.app U (Q.ratio q hq k) =
      (Spec ↧(Q.chartRing (X k))).presheaf.map (homOfLE le_top : j ⁻¹ᵁ U ⟶ ⊤).op
        ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ q)) := by
    rw [Scheme.Hom.app_eq_appLE, ← Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ (j ⁻¹ᵁ U)
      (by simp) le_top, hι, CommRingCat.comp_apply, ← hinv]
    rfl
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hkey]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

/-- **Chart transition**: on `A`, `q / x k' = (x k / x k') (q / x k)`. -/
private theorem chartFunction_transition (k' : Fin (Module.finrank K M))
    [Nonempty (Spec ↧(Q.chartRing (X k')))] (q : MvPolynomial (Fin (Module.finrank K M)) K)
    (hq : q.IsHomogeneous 1) :
    Q.chartFunction k' (Ideal.Quotient.mk _ q) =
      Q.chartFunction k' (Ideal.Quotient.mk _ (X k)) *
        Q.chartFunction k (Ideal.Quotient.mk _ q) := by
  rw [Q.chartFunction_eq_germ k' q hq, Q.chartFunction_eq_germ k' (X k) (isHomogeneous_X K k),
    Q.chartFunction_eq_germ k q hq]
  set U' := Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal (X k'))
  set U := Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal (X k))
  set V := Proj.basicOpen Q.grading
    (Ideal.Quotient.mk Q.ideal (X k') * Ideal.Quotient.mk Q.ideal (X k))
  have hV : V = U' ⊓ U := Proj.basicOpen_mul _ _ _
  have h : V ≤ U' := hV ▸ inf_le_left
  have h' : V ≤ U := hV ▸ inf_le_right
  have : Nonempty V := by
    obtain ⟨x, hx₁, hx₂⟩ := nonempty_preirreducible_inter U'.isOpen U.isOpen
      (by obtain ⟨x⟩ := (inferInstance : Nonempty (Proj.basicOpen Q.grading
            (Ideal.Quotient.mk Q.ideal (X k')))); exact ⟨x.val, x.property⟩)
      (by obtain ⟨x⟩ := (inferInstance : Nonempty (Proj.basicOpen Q.grading
            (Ideal.Quotient.mk Q.ideal (X k)))); exact ⟨x.val, x.property⟩)
    exact ⟨⟨x, hV ▸ ⟨hx₁, hx₂⟩⟩⟩
  have hmul := Q.ratioBy_mul q hq (X k') (isHomogeneous_X K k') (X k) (isHomogeneous_X K k) h h'
  have hg (W : Q.scheme.Opens) (hW : V ≤ W) [Nonempty W] (t : Γ(Q.scheme, W)) :
      Q.scheme.germToFunctionField W t =
        Q.scheme.germToFunctionField V (Q.scheme.presheaf.map (homOfLE hW).op t) :=
    (TopCat.Presheaf.germ_res_apply Q.scheme.presheaf (homOfLE hW) _ _ t).symm
  rw [hg U' h, hg U' h, hg U h']
  change Q.scheme.germToFunctionField V _ =
    (Q.scheme.germToFunctionField V).hom _ * (Q.scheme.germToFunctionField V).hom _
  rw [← RingHom.map_mul]
  exact congrArg _ hmul

end Transition

end QuadraticForm

/-! ### Reordering the coordinates -/

namespace Poncelet

/-- The reordering of the coordinates putting `k` last. -/
noncomputable def chartPerm (hM : Module.finrank K M = 3) (k : Fin (Module.finrank K M)) :
    Fin (Module.finrank K M) ≃ Fin 3 :=
  (finCongr hM).trans (Equiv.swap (finCongr hM k) 2)

omit [FiniteDimensional K M] in
private theorem chartPerm_self (hM : Module.finrank K M = 3) (k : Fin (Module.finrank K M)) :
    chartPerm (K := K) (M := M) hM k k = 2 := by
  simp [chartPerm]

end Poncelet

namespace QuadraticForm

open Poncelet

section Coordinates

variable (Q : QuadraticForm K M) [IsIntegral Q.scheme] (hM : Module.finrank K M = 3)
  (k : Fin (Module.finrank K M)) [Nonempty (Spec ↧(Q.chartRing (X k)))]

/-- The affine coordinates `(x, y)` of the chart `D₊(x k)`, with `1` in the last place. -/
noncomputable abbrev chartCoords : Fin 3 → Q.scheme.functionField :=
  ![Q.coordFunction k ((chartPerm hM k).symm 0), Q.coordFunction k ((chartPerm hM k).symm 1), 1]

private theorem chartCoords_comp :
    Q.chartCoords hM k ∘ chartPerm hM k = Q.coordFunction k := by
  funext i
  simp only [Function.comp_apply, QuadraticForm.chartCoords]
  have h := (chartPerm hM k).symm_apply_apply i
  generalize hj : chartPerm hM k i = j at h
  fin_cases j
  · simp [← h]
  · simp [← h]
  · have : i = k := (chartPerm hM k).injective (by rw [hj, chartPerm_self]; rfl)
    subst this
    simp [Q.coordFunction_self]

/-- Evaluating a reordered polynomial at the affine coordinates gives its rational function. -/
theorem aeval_chartCoords_rename
    (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    aeval (Q.chartCoords hM k) (rename (chartPerm hM k) f) =
      Q.chartFunction k (Ideal.Quotient.mk _ f) := by
  rw [aeval_rename, Q.chartCoords_comp hM k, Q.chartFunction_mk]

/-- The two affine coordinates generate the function field. -/
theorem adjoin_chartCoords :
    K⟮Q.chartCoords hM k 0, Q.chartCoords hM k 1⟯ = ⊤ := by
  set L := K⟮Q.chartCoords hM k 0, Q.chartCoords hM k 1⟯
  set j := Q.chartι (X k) (isHomogeneous_X K k)
  -- Every chart function lies in `L`.
  have hcoord (i : Fin 3) : Q.chartCoords hM k i ∈ L := by
    fin_cases i
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact IntermediateField.subset_adjoin _ _ (by simp)
    · exact one_mem L
  have hchart (r : Q.chartRing (X k)) : Q.chartFunction k r ∈ L := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [Q.chartFunction_mk, ← Q.chartCoords_comp hM k]
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact L.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hcoord _)
  -- `K(A)` is the fraction field of the chart ring.
  rw [eq_top_iff]
  intro f _
  obtain ⟨a, b, -, rfl⟩ := j.exists_eq_toFunctionField_div f
  exact div_mem (hchart a) (hchart b)

end Coordinates

/-! ### Changing charts -/

open TauCeti


open TauCeti

/-- **The divisor of `D` on `A` does not depend on the chart.** If at a place `P` the coordinates
of a chart `k'` are integral and `D/x_{k'}²` has order at most one, then in any chart `k`,
`ord_P (D/x_k²) + 2 E_P ≤ 1`, where `E` is the line at infinity `x_k = 0`. -/
theorem ord_add_two_mul_le_of_chart {K : Type u} [Field K]
    {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (Q : QuadraticForm K M) [IsIntegral Q.scheme]
    (hM : Module.finrank K M = 3) {D : MvPolynomial (Fin (Module.finrank K M)) K}
    (hD : D.IsHomogeneous 2) (P : Place K Q.scheme.functionField)
    (k k' : Fin (Module.finrank K M)) [Nonempty (Spec ↧(Q.chartRing (X k)))]
    [Nonempty (Spec ↧(Q.chartRing (X k')))]
    (hcoord : ∀ i, 0 ≤ P.ord (Q.coordFunction k' i))
    (h0 : Q.chartFunction k' (Ideal.Quotient.mk _ D) ≠ 0)
    (h1 : P.ord (Q.chartFunction k' (Ideal.Quotient.mk _ D)) ≤ 1) :
    Q.chartFunction k (Ideal.Quotient.mk _ D) ≠ 0 ∧
      P.ord (Q.chartFunction k (Ideal.Quotient.mk _ D)) +
        2 * ((-P.ord (Q.chartCoords hM k 0) ⊔ 0) ⊔ (-P.ord (Q.chartCoords hM k 1) ⊔ 0)) ≤ 1 := by
  set r := Q.coordFunction k' k
  have htr (i : Fin (Module.finrank K M)) : Q.coordFunction k' i = r * Q.coordFunction k i :=
    Q.chartFunction_transition k k' (X i) (isHomogeneous_X K i)
  have hr0 : r ≠ 0 := by
    intro h
    have := htr k'
    rw [h, zero_mul, Q.coordFunction_self] at this
    exact one_ne_zero this
  have hrP : 0 ≤ P.ord r := hcoord k
  -- `D/x_{k'}² = r² D/x_k²`.
  have hDD : Q.chartFunction k' (Ideal.Quotient.mk _ D) =
      Q.chartFunction k (Ideal.Quotient.mk _ D) * r ^ 2 := by
    rw [Q.chartFunction_mk, Q.chartFunction_mk]
    have hv : Q.coordFunction k' = fun i ↦ Q.coordFunction k i * r := by
      funext i; rw [htr, mul_comm]
    rw [hv]
    have := hD.eval₂_mul_const (algebraMap K Q.scheme.functionField) (Q.coordFunction k) r
    rw [← aeval_def, ← aeval_def] at this
    exact this
  have hDk0 : Q.chartFunction k (Ideal.Quotient.mk _ D) ≠ 0 := by
    intro h; rw [hDD, h, zero_mul] at h0; exact h0 rfl
  refine ⟨hDk0, ?_⟩
  have hord : P.ord (Q.chartFunction k' (Ideal.Quotient.mk _ D)) =
      P.ord (Q.chartFunction k (Ideal.Quotient.mk _ D)) + 2 * P.ord r := by
    rw [hDD, P.ord_mul hDk0 (pow_ne_zero 2 hr0), P.ord_pow]; push_cast; ring
  -- Each pole of a coordinate of `k` is bounded by `ord r`.
  have hE (i : Fin (Module.finrank K M)) : -P.ord (Q.coordFunction k i) ⊔ 0 ≤ P.ord r := by
    by_cases hi : Q.coordFunction k i = 0
    · rw [hi, P.ord_zero]; simpa using hrP
    · have := hcoord i
      rw [htr, P.ord_mul hr0 hi] at this
      exact max_le (by omega) hrP
  have h₀ := hE ((chartPerm hM k).symm 0)
  have h₁ := hE ((chartPerm hM k).symm 1)
  change -P.ord (Q.coordFunction k _) ⊔ 0 ≤ _ at h₀ h₁
  have : (-P.ord (Q.chartCoords hM k 0) ⊔ 0) ⊔ (-P.ord (Q.chartCoords hM k 1) ⊔ 0) ≤ P.ord r :=
    max_le h₀ h₁
  omega

end QuadraticForm
