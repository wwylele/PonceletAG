module

public import PonceletAG.AlgebraicGeometry.FunctionFieldChart
public import PonceletAG.AlgebraicGeometry.DoubleCover
public import TauCeti.AlgebraicGeometry.Scheme.Place.Proper

/-! # Places attached to points, seen through affine charts

For a point `x` with discrete valuation ring stalk on an integral scheme `X` over `k`, and its place
`X.toPlace x`:

* germs at `x` are integral, nonunits have positive order and units have order zero
  (`Scheme.ord_toPlace_algebraMap_nonneg`, `Scheme.ord_toPlace_algebraMap_pos`,
  `Scheme.ord_toPlace_algebraMap_eq_zero`);
* along a dominant morphism, the place of a point lies over the place of its image
  (`Scheme.ord_toPlace_functionFieldMap_nonneg`, `Scheme.ord_toPlace_functionFieldMap_pos`);
* for an open immersion `j : Spec R ⟶ X` through `x`, the rational functions of `R` are integral
  at `x`, and every rational function integral at `x` is a quotient `w / v` of functions of `R` with
  `v` a unit at `x` (`Scheme.Hom.ord_toPlace_toFunctionField_nonneg`,
  `Scheme.Hom.exists_mul_toFunctionField_eq`). -/

@[expose] public section

universe u

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec ↧k)]

section Stalk

variable (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]

private theorem Scheme.ord_toPlace_algebraMap_nonneg (g : X.presheaf.stalk x) :
    0 ≤ (X.toPlace (k := k) x).ord (algebraMap _ X.functionField g) :=
  (Place.mem_integers_iff_ord_nonneg _).mp (X.algebraMap_stalk_mem_toPlace_integers x g)

private theorem Scheme.ord_toPlace_algebraMap_pos (g : X.presheaf.stalk x) (hg : ¬ IsUnit g)
    (hg0 : algebraMap _ X.functionField g ≠ 0) :
    0 < (X.toPlace (k := k) x).ord (algebraMap _ X.functionField g) := by
  set e := X.stalkToPlaceIntegersAlgEquiv (k := k) x
  have hcoe := X.coe_stalkToPlaceIntegersAlgEquiv (k := k) x g
  rw [← hcoe] at hg0 ⊢
  rw [← Place.mem_maximalIdeal_iff_ord_pos _ hg0, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun h ↦ hg ((MulEquiv.isUnit_map e.toMulEquiv).mp h)

private theorem Scheme.ord_toPlace_algebraMap_eq_zero (g : X.presheaf.stalk x) (hg : IsUnit g)
    (hg0 : algebraMap _ X.functionField g ≠ 0) :
    (X.toPlace (k := k) x).ord (algebraMap _ X.functionField g) = 0 := by
  set e := X.stalkToPlaceIntegersAlgEquiv (k := k) x
  have hcoe := X.coe_stalkToPlaceIntegersAlgEquiv (k := k) x g
  rw [← hcoe] at hg0 ⊢
  exact (Place.isUnit_iff_ord_eq_zero _ hg0).mp (hg.map e)

end Stalk

section Dominant

variable {Y : Scheme.{u}} [IsIntegral Y] [Y.Over (Spec ↧k)] (f : Y ⟶ X) [IsDominant f]
  (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)]
  [IsDiscreteValuationRing (X.presheaf.stalk (f y))]

/-- Functions integral at `f y` pull back to functions integral at `y`. -/
theorem Scheme.ord_toPlace_functionFieldMap_nonneg (r : X.functionField)
    (hr : 0 ≤ (X.toPlace (k := k) (f y)).ord r) :
    0 ≤ (Y.toPlace (k := k) y).ord (f.functionFieldMap r) := by
  obtain ⟨g, rfl⟩ := (X.mem_toPlace_integers_iff_exists_stalk (k := k) (f y) r).mp
    ((Place.mem_integers_iff_ord_nonneg _).mpr hr)
  rw [← Poncelet.algebraMap_stalkMap f y g]
  exact Scheme.ord_toPlace_algebraMap_nonneg y _

/-- Functions vanishing at `f y` pull back to functions vanishing at `y`. -/
theorem Scheme.ord_toPlace_functionFieldMap_pos (r : X.functionField) (hr0 : r ≠ 0)
    (hr : 0 < (X.toPlace (k := k) (f y)).ord r) :
    0 < (Y.toPlace (k := k) y).ord (f.functionFieldMap r) := by
  obtain ⟨g, rfl⟩ := (X.mem_toPlace_integers_iff_exists_stalk (k := k) (f y) r).mp
    ((Place.mem_integers_iff_ord_nonneg _).mpr hr.le)
  have hg : ¬ IsUnit g := fun h ↦ by
    rw [Scheme.ord_toPlace_algebraMap_eq_zero (f y) g h hr0] at hr
    exact lt_irrefl _ hr
  rw [← Poncelet.algebraMap_stalkMap f y g]
  refine Scheme.ord_toPlace_algebraMap_pos y _ (fun h ↦ hg (isUnit_of_map_unit _ _ h)) ?_
  rw [Poncelet.algebraMap_stalkMap f y g]
  exact (map_ne_zero _).mpr hr0

end Dominant

section Chart

variable {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j] [Nonempty (Spec R)]
  (x : X) (hx : x ∈ j.opensRange) [IsDiscreteValuationRing (X.presheaf.stalk x)]

omit [IsDiscreteValuationRing (X.presheaf.stalk x)] in
include hx in
/-- The rational function of an element of `R` is a germ at `x`. -/
private theorem Scheme.Hom.exists_toFunctionField_eq_algebraMap (r : R) :
    ∃ g : X.presheaf.stalk x, j.toFunctionField r = algebraMap _ X.functionField g := by
  have hx' : x ∈ j ''ᵁ ⊤ := by rwa [Scheme.Hom.image_top_eq_opensRange]
  refine ⟨X.presheaf.germ (j ''ᵁ ⊤) x hx' ((j.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv r)), ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx']
  rfl

include hx in
/-- Rational functions of the chart are integral at `x`. -/
theorem Scheme.Hom.ord_toPlace_toFunctionField_nonneg (r : R) :
    0 ≤ (X.toPlace (k := k) x).ord (j.toFunctionField r) := by
  obtain ⟨g, hg⟩ := j.exists_toFunctionField_eq_algebraMap x hx r
  rw [hg]
  exact Scheme.ord_toPlace_algebraMap_nonneg x g

include hx in
/-- Units of the chart ring have order zero at `x`. -/
theorem Scheme.Hom.ord_toPlace_toFunctionField_eq_zero_of_isUnit {u : R} (hu : IsUnit u) :
    (X.toPlace (k := k) x).ord (j.toFunctionField u) = 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h0 := j.ord_toPlace_toFunctionField_nonneg (k := k) x hx u
  have h1 := j.ord_toPlace_toFunctionField_nonneg (k := k) x hx v
  have hu0 : j.toFunctionField u ≠ 0 := fun h ↦ by
    have := congrArg j.toFunctionField hv
    rw [map_mul, h, zero_mul, map_one] at this
    exact zero_ne_one this
  have hv0 : j.toFunctionField v ≠ 0 := fun h ↦ by
    have := congrArg j.toFunctionField hv
    rw [map_mul, h, mul_zero, map_one] at this
    exact zero_ne_one this
  have := congrArg (X.toPlace (k := k) x).ord (congrArg j.toFunctionField hv)
  rw [map_mul, map_one, (X.toPlace (k := k) x).ord_mul hu0 hv0,
    (X.toPlace (k := k) x).ord_one] at this
  omega

include hx in
/-- **A function integral at `x` is a quotient of chart functions** `w / v` with `v` a unit at
`x`: the stalk at `x` is a localization of the ring of the chart. -/
theorem Scheme.Hom.exists_mul_toFunctionField_eq (f : X.functionField)
    (hf : 0 ≤ (X.toPlace (k := k) x).ord f) :
    ∃ w v : R, j.toFunctionField v ≠ 0 ∧ (X.toPlace (k := k) x).ord (j.toFunctionField v) = 0 ∧
      f * j.toFunctionField v = j.toFunctionField w := by
  obtain ⟨g, rfl⟩ := (X.mem_toPlace_integers_iff_exists_stalk (k := k) x f).mp
    ((Place.mem_integers_iff_ord_nonneg _).mpr hf)
  have hx' : x ∈ j ''ᵁ ⊤ := by rwa [Scheme.Hom.image_top_eq_opensRange]
  have hU : IsAffineOpen (j ''ᵁ ⊤) := by
    rw [Scheme.Hom.image_top_eq_opensRange]; exact isAffineOpen_opensRange j
  set U := j ''ᵁ ⊤
  set xU : U := ⟨x, hx'⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf xU
  have := hU.isLocalization_stalk xU
  obtain ⟨⟨w', v'⟩, hg⟩ := IsLocalization.mk'_surjective (S := X.presheaf.stalk (xU : X))
    (hU.primeIdealOf xU).asIdeal.primeCompl g
  subst hg
  have hspec := IsLocalization.mk'_spec (X.presheaf.stalk (xU : X)) w' v'
  have hunit := IsLocalization.map_units (X.presheaf.stalk (xU : X)) v'
  -- Sections over the chart are functions on `Spec R`.
  have hsec (s : Γ(X, U)) : j.toFunctionField ((Scheme.ΓSpecIso R).hom ((j.appIso ⊤).hom s)) =
      algebraMap _ X.functionField (algebraMap Γ(X, U) (X.presheaf.stalk (xU : X)) s) := by
    change X.germToFunctionField U ((j.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv
      ((Scheme.ΓSpecIso R).hom ((j.appIso ⊤).hom s)))) = _
    rw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply,
      ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx']
    rfl
  have hne : algebraMap _ X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (xU : X)) v') ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := hunit
    have := congrArg (algebraMap _ X.functionField) u.mul_inv
    rw [map_mul, hu, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  refine ⟨(Scheme.ΓSpecIso R).hom ((j.appIso ⊤).hom w'),
    (Scheme.ΓSpecIso R).hom ((j.appIso ⊤).hom (v' : Γ(X, U))), ?_, ?_, ?_⟩
  · rw [hsec]; exact hne
  · rw [hsec]; exact Scheme.ord_toPlace_algebraMap_eq_zero x _ hunit hne
  · rw [hsec, hsec, ← map_mul, hspec]

end Chart

end AlgebraicGeometry
