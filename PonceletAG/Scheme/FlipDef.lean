module

public import PonceletAG.Scheme.SDef
public import PonceletAG.AlgebraicGeometry.CodimensionOnePoint
import PonceletAG.Scheme.ProjectionLocallyFree
import PonceletAG.Algebra.QuadraticForm

/-! # The involutions of `S`: definitions

`S → A` and `S → B` are finite flat of rank two, hence locally free of rank two, so each has a
standard involution: `flipB (X, Y) = (X, Y')` over `A`, where `Y'` is the other tangent to `B`
through `X`, and `flipA (X, Y) = (X', Y)` over `B`. Both are involutions and neither is the
identity. On the closed points of `S` they act as `σB` and `σA`; the Poncelet map is
`σA ∘ σB`.

The bodies of `flipA` and `flipB` rest on the finiteness and flatness of the projections, so they
are not exposed; they are used only through `flipB_sToA`, `flipB_flipB`, `flipB_ne_id` and their
`flipA` counterparts. -/

universe u

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Order

public section

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

section FlipB

variable (hM : Module.finrank K M = 3) (hB : B.polarBilin.Nondegenerate)
  (hC : C.Nondegenerate)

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
  have := B.neZero_two_of_finrank_eq_three hM hB
  have := isFinite_sToA A B C hM hB hC
  exact Scheme.Hom.involution_ne_id _ _ A.isUnit_two

end FlipB

section FlipA

variable (hM : Module.finrank K M = 3) (hA : A.polarBilin.Nondegenerate)
  (hC : C.Nondegenerate)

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
  have := A.neZero_two_of_finrank_eq_three hM hA
  have := isFinite_sToB A B C hM hA hC
  exact Scheme.Hom.involution_ne_id _ _ B.isUnit_two

end FlipA

end

@[expose] public section

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

namespace Poncelet

variable (hM : Module.finrank K M = 3) (hA : A.polarBilin.Nondegenerate)
  (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate)

/-- `flipB` as an automorphism of `S`. -/
noncomputable def flipBIso : S A B C ≅ S A B C :=
  ⟨flipB A B C hM hB hC, flipB A B C hM hB hC, flipB_flipB .., flipB_flipB ..⟩

/-- `flipA` as an automorphism of `S`. -/
noncomputable def flipAIso : S A B C ≅ S A B C :=
  ⟨flipA A B C hM hA hC, flipA A B C hM hA hC, flipA_flipA .., flipA_flipA ..⟩

/-- `flipB` on the closed points of `S`. -/
noncomputable abbrev σB : CodimensionOnePoint (S A B C) → CodimensionOnePoint (S A B C) :=
  Scheme.Iso.codimensionOnePoint (flipBIso A B C hM hB hC)

/-- `flipA` on the closed points of `S`. -/
noncomputable abbrev σA : CodimensionOnePoint (S A B C) → CodimensionOnePoint (S A B C) :=
  Scheme.Iso.codimensionOnePoint (flipAIso A B C hM hA hC)

end Poncelet

end
