module

public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre

/-! # Finite fibres of a finite extension of function fields

In a finite extension `F' / F` of function fields over `k`, only finitely many places of `F'` lie
over a given place of `F` (`TauCeti.Place.finite_setOf_restrict_eq`). As an instance, this makes
the conorm `TauCeti.Divisor.conorm` of divisors available. -/

@[expose] public section

open TauCeti

namespace Poncelet

instance finite_restrict_eq {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F'] :
    ∀ P : Place k F, Finite {P' : Place k F' // P'.restrict k F = P} :=
  fun P ↦ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).to_subtype

end Poncelet
