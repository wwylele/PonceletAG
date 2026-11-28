module

public import PonceletAG.Scheme.FiniteFlat
public import PonceletAG.AlgebraicGeometry.LocallyFree

/-! # The projections of `S` are locally free of rank two

`S → A` is finite, flat and of rank 2 everywhere, hence locally free of rank 2
(`Scheme.Hom.isLocallyFreeRankTwo_of_finrank_eq_two`), and likewise `S → B`. These are the inputs
to the standard involutions `flipB` and `flipA` of `PonceletAG.Scheme.FlipDef`. -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits

namespace QuadraticForm

variable (Q : QuadraticForm K M)

/-- A conic is locally noetherian. -/
private theorem isLocallyNoetherian_scheme : IsLocallyNoetherian Q.scheme :=
  LocallyOfFiniteType.isLocallyNoetherian Q.toSpecK

/-- `2` is invertible on every open of a conic when it is invertible in `K`. -/
theorem isUnit_two [NeZero (2 : K)] (U : Q.scheme.Opens) : IsUnit (2 : Γ(Q.scheme, U)) := by
  have h := ((NeZero.ne (2 : K)).isUnit).map
    ((Scheme.ΓSpecIso (.of K)).inv ≫ Q.toSpecK.appLE ⊤ U le_top).hom
  rwa [map_ofNat] at h

end QuadraticForm

section FlipB

variable [NeZero (2 : K)] (hM : Module.finrank K M = 3) (hB : B.polarBilin.Nondegenerate)
  (hC : C.Nondegenerate)

include hM hB hC in
/-- `S → A` is locally free of rank 2. -/
theorem isLocallyFreeRankTwo_sToA : (sToA A B C).IsLocallyFreeRankTwo := by
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have := A.isLocallyNoetherian_scheme
  exact (sToA A B C).isLocallyFreeRankTwo_of_finrank_eq_two (finrank_sToA A B C hM hB hC)

end FlipB

section FlipA

variable [NeZero (2 : K)] (hM : Module.finrank K M = 3) (hA : A.polarBilin.Nondegenerate)
  (hC : C.Nondegenerate)

include hM hA hC in
/-- `S → B` is locally free of rank 2. -/
theorem isLocallyFreeRankTwo_sToB : (sToB A B C).IsLocallyFreeRankTwo := by
  have := isFinite_sToB A B C hM hA hC
  have := flat_sToB A B C hM hA hC
  have := B.isLocallyNoetherian_scheme
  exact (sToB A B C).isLocallyFreeRankTwo_of_finrank_eq_two (finrank_sToB A B C hM hA hC)

end FlipA
