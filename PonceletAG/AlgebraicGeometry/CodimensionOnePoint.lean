module

public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint

/-! # Isomorphisms of schemes and codimension-one points

An isomorphism of schemes is an isomorphism of specialization orders (`Scheme.Iso.toOrderIso`), so
it maps codimension-one points to codimension-one points (`Scheme.Iso.codimensionOnePoint`). -/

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

end AlgebraicGeometry.Scheme

end
