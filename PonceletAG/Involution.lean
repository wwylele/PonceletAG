module

public import PonceletAG.Hom
public import PonceletAG.LocallyFree

/-! # The involutions `flipB` and `flipA`

`S → A` is finite, flat and of rank 2 everywhere, hence locally free of rank 2
(`Scheme.Hom.isLocallyFreeRankTwo_of_finrank_eq_two`), so it has a standard involution over `A`
(`Scheme.Hom.involution`): on a free chart it is `x ↦ Tr(x) - x`, which on a local model
`R[s]/(s² + b s + c)` is `s ↦ -b - s`, the other root. Geometrically,
`flipB (X, Y) = (X, Y')` where `Y'` is the other tangent to `B` through `X`.

Likewise `S → B` gives `flipA (X, Y) = (X', Y)`. Both are involutions, and, since `2` is
invertible, neither is the identity (`flipB_ne_id`, `flipA_ne_id`). -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits

namespace QuadraticForm

variable (Q : QuadraticForm K M)

/-- A conic is locally noetherian. -/
theorem isLocallyNoetherian_scheme : IsLocallyNoetherian Q.scheme :=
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

/-- The involution `(X, Y) ↦ (X, Y')` of `S` over `A`. -/
noncomputable def flipB : S A B C ⟶ S A B C :=
  have := isFinite_sToA A B C hM hB hC
  Scheme.Hom.involution (isLocallyFreeRankTwo_sToA A B C hM hB hC)

/-- `flipB` lies over `A`. -/
@[reassoc (attr := simp)]
theorem flipB_sToA : flipB A B C hM hB hC ≫ sToA A B C = sToA A B C := by
  have := isFinite_sToA A B C hM hB hC
  exact Scheme.Hom.involution_comp _

/-- `flipB` is an involution. -/
@[reassoc (attr := simp)]
theorem flipB_flipB : flipB A B C hM hB hC ≫ flipB A B C hM hB hC = 𝟙 _ := by
  have := isFinite_sToA A B C hM hB hC
  exact Scheme.Hom.involution_involution _

/-- `flipB` is not the identity. -/
theorem flipB_ne_id [Nonempty (S A B C)] : flipB A B C hM hB hC ≠ 𝟙 _ := by
  have := isFinite_sToA A B C hM hB hC
  exact Scheme.Hom.involution_ne_id _ _ A.isUnit_two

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

/-- The involution `(X, Y) ↦ (X', Y)` of `S` over `B`. -/
noncomputable def flipA : S A B C ⟶ S A B C :=
  have := isFinite_sToB A B C hM hA hC
  Scheme.Hom.involution (isLocallyFreeRankTwo_sToB A B C hM hA hC)

/-- `flipA` lies over `B`. -/
@[reassoc (attr := simp)]
theorem flipA_sToB : flipA A B C hM hA hC ≫ sToB A B C = sToB A B C := by
  have := isFinite_sToB A B C hM hA hC
  exact Scheme.Hom.involution_comp _

/-- `flipA` is an involution. -/
@[reassoc (attr := simp)]
theorem flipA_flipA : flipA A B C hM hA hC ≫ flipA A B C hM hA hC = 𝟙 _ := by
  have := isFinite_sToB A B C hM hA hC
  exact Scheme.Hom.involution_involution _

/-- `flipA` is not the identity. -/
theorem flipA_ne_id [Nonempty (S A B C)] : flipA A B C hM hA hC ≠ 𝟙 _ := by
  have := isFinite_sToB A B C hM hA hC
  exact Scheme.Hom.involution_ne_id _ _ B.isUnit_two

end FlipA
