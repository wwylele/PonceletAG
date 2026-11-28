module

public import PonceletAG.Scheme.GenusS
public import PonceletAG.AlgebraicGeometry.PlaceChart
import PonceletAG.Algebra.QuadraticForm

/-! # The dual conic meets `A` transversally

Regularity of `S` makes the dual conic `D = 0` meet `A` transversally: on each chart, `D/x_k²` is a
nonzero rational function on `A` vanishing to order at most one at every place
(`dualPoly_transversal`).

## Chart transitions

The rational function of `q / x k` is the germ of the section `ratioBy q (x k)` of `D₊(x k)`
(`QuadraticForm.chartFunction_eq_germ`), so on overlaps the chart functions satisfy
`q / x k' = (x k / x k') (q / x k)` (`QuadraticForm.chartFunction_transition`). -/

@[expose] public section

universe u

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace QuadraticForm

variable (Q : QuadraticForm K M) [IsIntegral Q.scheme] (k : Fin (Module.finrank K M))
  [Nonempty (Spec (.of (Q.chartRing (X k))))]

instance : Nonempty (Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal (X k))) := by
  obtain ⟨t⟩ := ‹Nonempty (Spec (.of (Q.chartRing (X k))))›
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
  have : IsIntegral (Spec (.of (Q.chartRing (X k)))) := isIntegral_of_isOpenImmersion j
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
      (Spec (.of (Q.chartRing (X k)))).presheaf.map (homOfLE le_top : j ⁻¹ᵁ U ⟶ ⊤).op
        ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ q)) := by
    rw [Scheme.Hom.app_eq_appLE, ← Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ (j ⁻¹ᵁ U)
      (by simp) le_top, hι, CommRingCat.comp_apply, ← hinv]
    rfl
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hkey]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

/-- **Chart transition**: on `A`, `q / x k' = (x k / x k') (q / x k)`. -/
private theorem chartFunction_transition (k' : Fin (Module.finrank K M))
    [Nonempty (Spec (.of (Q.chartRing (X k'))))] (q : MvPolynomial (Fin (Module.finrank K M)) K)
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

end QuadraticForm

/-! ### The valuation-theoretic core -/

namespace TauCeti

/-- **A square root of a function with a double zero is not a local generator.** Let `Q` be a
place of `F'` over a place `P` of `F`, and let `y ∈ F' \ F` with `y² = d ∈ F`. Suppose that every
function integral at `Q` is a quotient `(a + b y) / (c + e y)` with `a, b, c, e` integral at `P`
and denominator a unit at `Q`. Then `d ≠ 0` and `d` vanishes to order at most one at `P`. -/
private theorem Place.ord_le_one_of_sq_eq {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] (P : Place K F) (Q : Place K F')
    (hPQ₀ : ∀ r : F, 0 ≤ P.ord r → 0 ≤ Q.ord (algebraMap F F' r))
    (hPQ₁ : ∀ r : F, r ≠ 0 → 0 < P.ord r → 0 < Q.ord (algebraMap F F' r))
    {y : F'} {d : F} (hy : y ^ 2 = algebraMap F F' d) (hind : y ∉ Set.range (algebraMap F F'))
    (hloc : ∀ f : F', 0 ≤ Q.ord f → ∃ a b c e : F, 0 ≤ P.ord a ∧ 0 ≤ P.ord b ∧ 0 ≤ P.ord c ∧
      0 ≤ P.ord e ∧ algebraMap F F' c + algebraMap F F' e * y ≠ 0 ∧
      Q.ord (algebraMap F F' c + algebraMap F F' e * y) = 0 ∧
      f * (algebraMap F F' c + algebraMap F F' e * y) =
        algebraMap F F' a + algebraMap F F' b * y) :
    d ≠ 0 ∧ P.ord d ≤ 1 := by
  have hy0 : y ≠ 0 := fun h ↦ hind ⟨0, by rw [h, map_zero]⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact hy0 (pow_eq_zero_iff two_ne_zero |>.mp hy)
  refine ⟨hd0, ?_⟩
  by_contra! h
  obtain ⟨π, hπ0, hπ⟩ := P.exists_ne_zero_ord_eq 1
  set ι := algebraMap F F'
  have hπ' : ι π ≠ 0 := (map_ne_zero _).mpr hπ0
  set t := y / ι π
  have hyt : y = ι π * t := by rw [mul_div_cancel₀ _ hπ']
  -- `t² = d / π²` is integral at `P`, so `t` is integral at `Q`.
  have ht : 0 ≤ Q.ord t := by
    change 0 ≤ Q.ord (y / ι π)
    have hd' : 0 ≤ P.ord (d / π ^ 2) := by
      rw [P.ord_div hd0 (pow_ne_zero 2 hπ0), P.ord_pow, hπ]; push_cast; omega
    have h2 := hPQ₀ _ hd'
    rw [map_div₀, map_pow, ← hy, ← div_pow, Q.ord_pow] at h2
    push_cast at h2
    omega
  obtain ⟨a, b, c, e, ha, hb, hc, he, hv0, hv, hab⟩ := hloc t ht
  -- Comparing coefficients in the basis `1, y` gives `c = π b`.
  have hcb : c = π * b := by
    by_contra hne
    have hne' : ι (c - π * b) ≠ 0 := (map_ne_zero _).mpr (sub_ne_zero.mpr hne)
    apply hind
    refine ⟨(π * a - e * d) / (c - π * b), ?_⟩
    rw [map_div₀, div_eq_iff hne']
    have : y * (ι c + ι e * y) = ι π * (ι a + ι b * y) := by
      rw [← hab, hyt]; ring
    rw [map_sub, map_mul, map_mul, map_sub, map_mul]
    linear_combination ι e * hy - this
  -- Then `c + e y = π (b + e t)` lies in the maximal ideal at `Q`.
  have hfac : ι c + ι e * y = ι π * (ι b + ι e * t) := by
    rw [hcb, hyt, map_mul]; ring
  have hint : 0 ≤ Q.ord (ι b + ι e * t) := by
    rw [← Place.mem_integers_iff_ord_nonneg] at ht ⊢
    exact add_mem ((Q.mem_integers_iff_ord_nonneg).mpr (hPQ₀ b hb))
      (mul_mem ((Q.mem_integers_iff_ord_nonneg).mpr (hPQ₀ e he)) ht)
  have hne : ι b + ι e * t ≠ 0 := fun h0 ↦ hv0 (by rw [hfac, h0, mul_zero])
  have hπQ := hPQ₁ π hπ0 (by rw [hπ]; exact one_pos)
  rw [hfac, Q.ord_mul hπ' hne] at hv
  omega

end TauCeti

/-! ### The local argument at a place of `K(A)` -/

namespace Poncelet

open TauCeti TauCeti.AlgebraicGeometry

/-- **The local transversality statement.** At the place of a closed point `a` of `A`, in a chart
`D₊(x k)` containing `a`, the coordinates are integral and `D/x_k²` is nonzero and vanishes to
order at most one. -/
theorem exists_chart_ord_dualPoly_le_one {K : Type u} [Field K]
    {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)
    (hM : Module.finrank K M = 3) (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate)
    [IsIntegral A.scheme] [IsIntegral (S A B C)] [Surjective (sToA A B C)]
    (hdimS : topologicalKrullDim (S A B C) ≤ 1) (hdimA : topologicalKrullDim A.scheme ≤ 1)
    (hDVRS : ∀ y : CodimensionOnePoint (S A B C),
      IsDiscreteValuationRing ((S A B C).presheaf.stalk (y : S A B C)))
    (hfin : letI := functionFieldAlgebra (sToA A B C)
      Module.finrank A.scheme.functionField (S A B C).functionField = 2)
    (a : A.scheme) (ha : Order.coheight a = 1)
    [IsDiscreteValuationRing (A.scheme.presheaf.stalk a)] :
    ∃ (k : Fin (Module.finrank K M)) (_ : Nonempty (Spec (.of (A.chartRing (X k))))),
      (∀ i, 0 ≤ (A.scheme.toPlace (k := K) a).ord (A.coordFunction k i)) ∧
      A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM)) ≠ 0 ∧
      (A.scheme.toPlace (k := K) a).ord
        (A.chartFunction k (Ideal.Quotient.mk _ (dualPoly B C hM))) ≤ 1 := by
  have := B.neZero_two_of_finrank_eq_three hM hB
  -- The chart `D(gA)` around `a`, and the matching chart of `S`.
  obtain ⟨k, av, l, hza⟩ := exists_mem_chartAwayιA A B C hM hB hC a
  set g := chartUnit B C hM (X k) av l
  set gA := chartQuot A (X k) g
  have hX := isHomogeneous_X K k
  have hq := linOfVec_isHomogeneous (K := K) (M := M) av
  set jA := chartAwayιA A (X k) hX gA
  set jS := sAwayιA A B C (X k) hX (linOfVec av) hq gA
  have : Nonempty (Spec (.of (Localization.Away gA))) := by
    obtain ⟨t, -⟩ := hza; exact ⟨t⟩
  have : Nontrivial (Localization.Away gA) := by
    obtain ⟨t⟩ := ‹Nonempty (Spec (.of (Localization.Away gA)))›
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨t⟩
  have : Nontrivial (Localization.Away g) := (chartQuotAway A B C hM (X k) av l).domain_nontrivial
  have : Nonempty (Spec (.of (A.chartRing (X k)))) := by
    obtain ⟨t⟩ := ‹Nonempty (Spec (.of (Localization.Away gA)))›
    exact ⟨Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away gA))) t⟩
  have hcont := sToA_preimage_le_W_A A B C hM (X k) hX av gA
    (Dvd.intro _ (map_mul (chartQuot A (X k)) _ _).symm)
  -- A point `s` of `S` over `a`, in the chart.
  obtain ⟨s, hs⟩ := (sToA A B C).surjective a
  have hsS : s ∈ jS.opensRange := by
    have : s ∈ (sToA A B C ⁻¹ᵁ jA.opensRange : Set (S A B C)) := by
      change sToA A B C s ∈ jA.opensRange; rw [hs]; exact hza
    rw [← range_sAwayιA A B C (X k) hX (linOfVec av) hq gA hcont] at this
    exact this
  have : Nonempty (Spec (.of (Localization.Away (sChartMap A B C (X k) (linOfVec av) gA)))) := by
    obtain ⟨t, -⟩ := hsS; exact ⟨t⟩
  have hsc : Order.coheight s = 1 := by
    rw [TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdimS]
    rintro rfl
    rw [(sToA A B C).genericPoint_eq_of_isDominant] at hs
    exact (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdimA).mp ha hs.symm
  have := hDVRS ⟨s, hsc⟩
  subst hs
  let _ := functionFieldAlgebra (sToA A B C)
  set P := A.scheme.toPlace (k := K) (sToA A B C s)
  set Q := (S A B C).toPlace (k := K) s
  set Φ := algebraMap A.scheme.functionField (S A B C).functionField
  have hΦ (r : A.scheme.functionField) : Φ r = (sToA A B C).functionFieldMap r := rfl
  -- The square root in `K(S)`.
  obtain ⟨w, hw, hyR⟩ := exists_sq_eq_dualPoly_A A B C hM (X k) av l
  set yR := sqrtDualA A B C hM (X k) av l
  set ψS := jS.toFunctionField.hom
  set ψA := jA.toFunctionField.hom
  have hcompat (r : Localization.Away gA) : Φ (ψA r) =
      ψS (Localization.awayMap (sChartMap A B C (X k) (linOfVec av)) gA r) :=
    Scheme.Hom.functionFieldMap_toFunctionField jA jS (sToA A B C) _
      (sAwayιA_sToA A B C (X k) hX (linOfVec av) hq gA) r
  have hchart (x : A.chartRing (X k)) :
      ψA (algebraMap _ (Localization.Away gA) x) = A.chartFunction k x := by
    have h := Scheme.Hom.functionFieldMap_toFunctionField (A.chartι (X k) hX) jA (𝟙 A.scheme)
      (CommRingCat.ofHom (algebraMap _ (Localization.Away gA)))
      (by rw [Category.comp_id]; rfl) x
    rw [Scheme.Hom.functionFieldMap_id] at h
    exact h.symm
  set DK := A.chartFunction k (Ideal.Quotient.mk (Ideal.span {A.eqn, X k - 1}) (dualPoly B C hM))
  set y := ψS yR
  have hy : y ^ 2 = Φ (-(ψA w ^ 2 * DK)) := by
    have h := congrArg ψS hyR
    rw [RingHom.map_add, RingHom.map_pow, RingHom.map_zero] at h
    have h₁ : ψS (Localization.awayMap (sChartMap A B C (X k) (linOfVec av)) gA
        (w ^ 2 * algebraMap (A.chartRing (X k)) (Localization.Away gA)
          (Ideal.Quotient.mk (Ideal.span {A.eqn, X k - 1}) (dualPoly B C hM)))) =
        Φ (ψA w ^ 2 * DK) := by
      rw [show DK = ψA (algebraMap _ (Localization.Away gA)
        (Ideal.Quotient.mk (Ideal.span {A.eqn, X k - 1}) (dualPoly B C hM))) from (hchart _).symm,
        ← RingHom.map_pow, ← RingHom.map_mul, hcompat]
    rw [h₁] at h
    rw [RingHom.map_neg]
    exact eq_neg_of_add_eq_zero_left h
  -- Chart functions of `A` are integral at `P`, and `w` is a unit there.
  have hint (r : Localization.Away gA) : 0 ≤ P.ord (ψA r) :=
    jA.ord_toPlace_toFunctionField_nonneg (sToA A B C s) hza r
  have hw0 : ψA w ≠ 0 := (hw.map ψA).ne_zero
  have hwP : P.ord (ψA w) = 0 := by
    obtain ⟨u, rfl⟩ := hw
    have h1 : ψA ↑u * ψA ↑u⁻¹ = 1 := by rw [← RingHom.map_mul, u.mul_inv, RingHom.map_one]
    have h2 := P.ord_mul (left_ne_zero_of_mul_eq_one h1) (right_ne_zero_of_mul_eq_one h1)
    rw [h1, P.ord_one] at h2
    have := hint ↑u; have := hint ↑u⁻¹
    omega
  -- Every function of the chart of `S` is `ψA r₀ + ψA r₁ y`.
  have hgen (z : Localization.Away (sChartMap A B C (X k) (linOfVec av) gA)) :
      ∃ r₀ r₁, ψS z = Φ (ψA r₀) + Φ (ψA r₁) * y := by
    obtain ⟨r₀, r₁, rfl⟩ := exists_eq_add_mul_sqrtDualA A B C hM (X k) av l z
    refine ⟨r₀, r₁, ?_⟩
    rw [RingHom.map_add, RingHom.map_mul]
    exact congrArg₂ (· + · * y) (hcompat r₀).symm (hcompat r₁).symm
  -- `y ∉ K(A)`: otherwise the chart ring of `S`, hence `K(S)`, would lie in `K(A)`.
  have hind : y ∉ Set.range Φ := by
    rintro ⟨z, hz⟩
    have hmem (r : Localization.Away (sChartMap A B C (X k) (linOfVec av) gA)) :
        ψS r ∈ Set.range Φ := by
      obtain ⟨r₀, r₁, hr⟩ := hgen r
      rw [hr, ← hz, ← RingHom.map_mul, ← RingHom.map_add]
      exact ⟨_, rfl⟩
    have hall (f : (S A B C).functionField) : f ∈ Set.range Φ := by
      obtain ⟨a, b, -, hf⟩ := jS.exists_eq_toFunctionField_div f
      obtain ⟨a', ha'⟩ := hmem a
      obtain ⟨b', hb'⟩ := hmem b
      exact ⟨a' / b', by rw [map_div₀, ha', hb', hf]⟩
    have htop : (⊤ : IntermediateField A.scheme.functionField (S A B C).functionField) = ⊥ :=
      eq_bot_iff.mpr fun f _ ↦ IntermediateField.mem_bot.mpr (hall f)
    have h1 := IntermediateField.finrank_top' (F := A.scheme.functionField)
      (E := (S A B C).functionField)
    rw [htop, IntermediateField.finrank_bot] at h1
    rw [← h1] at hfin
    exact absurd hfin (by norm_num)
  -- Functions integral at `Q` are quotients of chart functions.
  have hloc (f : (S A B C).functionField) (hf : 0 ≤ Q.ord f) : ∃ a b c e : A.scheme.functionField,
      0 ≤ P.ord a ∧ 0 ≤ P.ord b ∧ 0 ≤ P.ord c ∧ 0 ≤ P.ord e ∧ Φ c + Φ e * y ≠ 0 ∧
      Q.ord (Φ c + Φ e * y) = 0 ∧ f * (Φ c + Φ e * y) = Φ a + Φ b * y := by
    obtain ⟨w', v', hv0, hvQ, hfv⟩ := jS.exists_mul_toFunctionField_eq (k := K) s hsS f hf
    obtain ⟨c, e, hce⟩ := hgen v'
    obtain ⟨a₁, b₁, hab⟩ := hgen w'
    change ψS v' ≠ 0 at hv0
    change Q.ord (ψS v') = 0 at hvQ
    change f * ψS v' = ψS w' at hfv
    rw [hce] at hv0 hvQ hfv
    rw [hab] at hfv
    exact ⟨ψA a₁, ψA b₁, ψA c, ψA e, hint _, hint _, hint _, hint _, hv0, hvQ, hfv⟩
  have hPQ₀ (r : A.scheme.functionField) (hr : 0 ≤ P.ord r) : 0 ≤ Q.ord (Φ r) :=
    Scheme.ord_toPlace_functionFieldMap_nonneg (sToA A B C) s r hr
  have hPQ₁ (r : A.scheme.functionField) (hr0 : r ≠ 0) (hr : 0 < P.ord r) : 0 < Q.ord (Φ r) :=
    Scheme.ord_toPlace_functionFieldMap_pos (sToA A B C) s r hr0 hr
  obtain ⟨hd0, hd1⟩ := TauCeti.Place.ord_le_one_of_sq_eq P Q hPQ₀ hPQ₁ hy hind hloc
  have hDK0 : DK ≠ 0 := fun h ↦ hd0 (by rw [h, mul_zero, neg_zero])
  refine ⟨k, inferInstance, fun i ↦ ?_, hDK0, ?_⟩
  · rw [QuadraticForm.coordFunction, ← hchart]; exact hint _
  · rw [P.ord_neg, P.ord_mul (pow_ne_zero 2 hw0) hDK0, P.ord_pow, hwP] at hd1
    simpa using hd1

end Poncelet

/-! ### Changing charts -/

namespace QuadraticForm

open TauCeti

/-- **The divisor of `D` on `A` does not depend on the chart.** If at a place `P` the coordinates
of a chart `k'` are integral and `D/x_{k'}²` has order at most one, then in any chart `k`,
`ord_P (D/x_k²) + 2 E_P ≤ 1`, where `E` is the line at infinity `x_k = 0`. -/
theorem ord_add_two_mul_le_of_chart {K : Type u} [Field K]
    {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (Q : QuadraticForm K M) [IsIntegral Q.scheme]
    (hM : Module.finrank K M = 3) {D : MvPolynomial (Fin (Module.finrank K M)) K}
    (hD : D.IsHomogeneous 2) (P : Place K Q.scheme.functionField)
    (k k' : Fin (Module.finrank K M)) [Nonempty (Spec (.of (Q.chartRing (X k))))]
    [Nonempty (Spec (.of (Q.chartRing (X k'))))]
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
