module

public import PonceletAG.Scheme.FlipDef
public import PonceletAG.Quadratic.TransversalDef
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import PonceletAG.Scheme.SCurve

/-! # Poncelet's closure theorem

Over an algebraically closed field, assume `A` and the point conic of `B` meet transversally
(`Poncelet.Transversal`). The Poncelet map `T = flipA ∘ flipB` acts on the closed points of `S`.
If `Tⁿ` fixes one closed point, it fixes every closed point
(`Poncelet.iterate_eq_of_iterate_eq_flip`).

The proof is the divisor-class argument of `Poncelet.iterate_eq_of_iterate_eq`, with the inputs
of `PonceletAG.Scheme.SCurve`: `S` is a proper integral curve of genus one with discrete
valuation rings at its closed points, and the fibres `x + flipB x` of `S → A` (and `x + flipA x`
of `S → B`) are all linearly equivalent. -/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

namespace Poncelet

variable [NeZero (2 : K)] (hM : Module.finrank K M = 3) (hA : A.polarBilin.Nondegenerate)
  (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) (hT : Transversal A B C)

include hT in
/-- **Poncelet's closure theorem.** If the Poncelet map `flipA ∘ flipB` returns some closed point
of `S` to itself after `n` steps, it returns every closed point to itself after `n` steps. -/
theorem iterate_eq_of_iterate_eq_flip [IsAlgClosed K] (n : ℕ) (x₀ : CodimensionOnePoint (S A B C))
    (h₀ : (σA A B C hM hA hC ∘ σB A B C hM hB hC)^[n] x₀ = x₀)
    (y : CodimensionOnePoint (S A B C)) :
    (σA A B C hM hA hC ∘ σB A B C hM hB hC)^[n] y = y := by
  have := isIntegral_S A B C hM hA hB hC hT
  exact iterate_eq_of_iterate_eq _ WeilDivisor.ofPoint _ _
    (linearlyEquivalent_flipB A B C hM hA hB hC hT) (linearlyEquivalent_flipA A B C hM hA hB hC hT)
    (eq_of_linearlyEquivalent A B C hM hA hB hC hT) n x₀ h₀ y

end Poncelet
