module

public import PonceletAG.Hom
public import PonceletAG.SchemeInvolution

/-! # The involutions `flipB` and `flipA`

`S → A` is finite and locally free of rank 2, so it has a standard involution over `A`
(`Scheme.Hom.involution`): on the local models `R[s]/(s² + b s + c)` it is `s ↦ -b - s`, the
other root. Geometrically, `flipB (X, Y) = (X, Y')` where `Y'` is the other tangent to `B`
through `X`.

We construct it on `S 0 B C → ℙ²` (`flipBZero`), where the local models were built, and base
change it along `A ⊆ ℙ²` (`flipB`). The involution `flipA (X, Y) = (X', Y)` over `B` is `flipB` of
`S B A C.flip`, transported along the swap `S A B C ≅ S B A C.flip` (`flipA`). -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits

section Zero

variable [NeZero (2 : K)] (hM : Module.finrank K M = 3) (hB : B.polarBilin.Nondegenerate)
  (hC : C.Nondegenerate)

include hM hB hC in
/-- `S 0 B C → ℙ²` is locally free of rank 2. -/
theorem isLocallyFreeRankTwo_sToA_zero : (sToA 0 B C).IsLocallyFreeRankTwo := fun y ↦ by
  obtain ⟨U, hy, R, _, f, hf, hdeg, ⟨e⟩⟩ := sToA_zero_localModel B C hM hB hC y
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp
    ⟨(Arrow.rightFunc.mapIso e).hom ⟨y, hy⟩⟩
  have := AdjoinRoot.free_of_monic hf
  have := AdjoinRoot.finite_of_monic hf
  exact ⟨U.1, U.2, Scheme.Hom.isFreeRankTwoOver_of_arrowIso _
    ((AdjoinRoot.finrank_of_monic hf).trans hdeg) e, hy⟩

/-- The involution of `S 0 B C` over `ℙ²`. -/
noncomputable def flipBZero : S 0 B C ⟶ S 0 B C :=
  have := isFinite_sToA_zero B C hM hB hC
  Scheme.Hom.involution (isLocallyFreeRankTwo_sToA_zero B C hM hB hC)

@[reassoc (attr := simp)]
theorem flipBZero_sToA : flipBZero B C hM hB hC ≫ sToA 0 B C = sToA 0 B C := by
  have := isFinite_sToA_zero B C hM hB hC
  exact Scheme.Hom.involution_comp _

@[reassoc (attr := simp)]
theorem flipBZero_flipBZero : flipBZero B C hM hB hC ≫ flipBZero B C hM hB hC = 𝟙 _ := by
  have := isFinite_sToA_zero B C hM hB hC
  exact Scheme.Hom.involution_involution _

end Zero

section General

variable [NeZero (2 : K)] (hM : Module.finrank K M = 3) (hB : B.polarBilin.Nondegenerate)
  (hC : C.Nondegenerate)

/-- The involution `(X, Y) ↦ (X, Y')` of `S A B C` over `A`, the base change of `flipBZero`. -/
noncomputable def flipB : S A B C ⟶ S A B C :=
  (isPullback_sToA A B C).lift (sToFstZero A B C ≫ flipBZero B C hM hB hC) (sToA A B C) (by
    rw [Category.assoc, flipBZero_sToA, (isPullback_sToA A B C).w])

@[reassoc (attr := simp)]
theorem flipB_sToFstZero :
    flipB A B C hM hB hC ≫ sToFstZero A B C = sToFstZero A B C ≫ flipBZero B C hM hB hC :=
  IsPullback.lift_fst ..

/-- `flipB` lies over `A`. -/
@[reassoc (attr := simp)]
theorem flipB_sToA : flipB A B C hM hB hC ≫ sToA A B C = sToA A B C :=
  IsPullback.lift_snd ..

/-- `flipB` is an involution. -/
@[reassoc (attr := simp)]
theorem flipB_flipB : flipB A B C hM hB hC ≫ flipB A B C hM hB hC = 𝟙 _ := by
  refine (isPullback_sToA A B C).hom_ext ?_ ?_
  · simp
  · simp

end General

section FlipA

variable [NeZero (2 : K)] (hM : Module.finrank K M = 3) (hA : A.polarBilin.Nondegenerate)
  (hC : C.Nondegenerate)

/-- The involution `(X, Y) ↦ (X', Y)` of `S A B C` over `B`: `flipB` of `S B A C.flip`,
transported along the swap. -/
noncomputable def flipA : S A B C ⟶ S A B C :=
  (isPullback_sToB A B C).lift (sSwap A B C ≫ flipB B A C.flip hM hA hC.flip) (sToB A B C) (by
    rw [Category.assoc, flipB_sToA, (isPullback_sToB A B C).w])

@[reassoc (attr := simp)]
theorem flipA_sSwap :
    flipA A B C hM hA hC ≫ sSwap A B C = sSwap A B C ≫ flipB B A C.flip hM hA hC.flip :=
  IsPullback.lift_fst ..

/-- `flipA` lies over `B`. -/
@[reassoc (attr := simp)]
theorem flipA_sToB : flipA A B C hM hA hC ≫ sToB A B C = sToB A B C :=
  IsPullback.lift_snd ..

/-- `flipA` is an involution. -/
@[reassoc (attr := simp)]
theorem flipA_flipA : flipA A B C hM hA hC ≫ flipA A B C hM hA hC = 𝟙 _ := by
  refine (isPullback_sToB A B C).hom_ext ?_ ?_
  · simp
  · simp

end FlipA
