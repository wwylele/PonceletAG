module

public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-! # Isomorphisms of schemes and codimension-one points

An isomorphism of schemes is an isomorphism of specialization orders (`Scheme.Iso.toOrderIso`), so
it maps codimension-one points to codimension-one points (`Scheme.Iso.codimensionOnePoint`). On an
integral scheme of dimension one, the closed points have coheight one
(`Scheme.coheight_eq_one_of_isClosed`). -/

universe u

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Order

@[expose] public section

namespace AlgebraicGeometry.Scheme

/-- An isomorphism of schemes is an isomorphism of specialization orders. -/
noncomputable def Iso.toOrderIso {X Y : Scheme.{u}} (e : X ≅ Y) : X ≃o Y where
  toFun := e.hom
  invFun := e.inv
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' {x y} := by
    change e.hom y ⤳ e.hom x ↔ y ⤳ x
    refine ⟨fun h ↦ ?_, fun h ↦ h.map e.hom.continuous⟩
    simpa using h.map e.inv.continuous

/-- An isomorphism of schemes maps codimension-one points to codimension-one points. -/
noncomputable def Iso.codimensionOnePoint {X Y : Scheme.{u}} (e : X ≅ Y) :
    CodimensionOnePoint X → CodimensionOnePoint Y :=
  fun x ↦ ⟨e.hom x.val, (coheight_orderIso (Iso.toOrderIso e) x.val).trans x.property⟩

/-- A closed point of an integral scheme of dimension one has coheight one. -/
theorem coheight_eq_one_of_isClosed {X : Scheme.{u}}
    [IsIntegral X] (hdim : topologicalKrullDim X = 1) {x : X}
    (hx : IsClosed {x}) : Order.coheight x = 1 := by
  rw [TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim.le]
  rintro rfl
  have hall (y : X) : y = genericPoint X := by
    have hy : y ∈ closure {genericPoint X} := by rw [genericPoint_closure]; trivial
    rwa [hx.closure_eq] at hy
  have : Subsingleton X := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology X
  rw [hdim] at h0
  exact absurd h0 (by norm_num)

end AlgebraicGeometry.Scheme

end
