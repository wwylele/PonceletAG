module

public import PonceletAG.Quadratic.PairDef
public import PonceletAG.Quadratic.TransversalDef
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import PonceletAG.Quadratic.PairPoint
import PonceletAG.Scheme.Theorem

/-! # Poncelet's closure theorem on pairs of projective points

The set `s A B C` of pairs `(X, Y)` of projective points with `A X = 0`, `B Y = 0` and
`C X Y = 0` carries the involutions `flipBPair : (X, Y) ↦ (X, Y')` and
`flipAPair : (X, Y) ↦ (X', Y)`, which swap the two pairs with the same first (resp. second)
point. These are the involutions `σB` and `σA` of the scheme `S A B C` on its closed points
(`PonceletAG.Quadratic.PairPoint`), so the closure theorem `Poncelet.iterate_eq_of_iterate_eq_flip`
transfers to them (`iterate_eq_of_iterate_eq_flipPair`).

The theorem assumes characteristic `≠ 2`. There, `QuadraticMap.Nondegenerate` agrees with
nondegeneracy of the polar form, and the lemmas that work with the polar form convert to it with
`QuadraticMap.Nondegenerate.polarBilin`. In characteristic two a smooth conic is still
`Nondegenerate`, but its polar form is alternating and hence degenerate in dimension three, and the
proof does not apply. -/

public section

universe u

namespace Poncelet

/-- **Poncelet's closure theorem on pairs.** If `flipAPair ∘ flipBPair` returns some pair to
itself after `n` steps, it returns every pair to itself after `n` steps. -/
theorem iterate_eq_of_iterate_eq_flipPair {K : Type u} [Field K] [NeZero (2 : K)]
    {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)
    (hM : Module.finrank K M = 3) (hA : A.Nondegenerate)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) [IsAlgClosed K]
    (hT : Transversal A B C) (n : ℕ) (z₀ : s A B C)
    (h₀ : (flipAPair A B C ∘ flipBPair A B C)^[n] z₀ = z₀) (z : s A B C) :
    (flipAPair A B C ∘ flipBPair A B C)^[n] z = z := by
  have := isIntegral_S A B C hM hA hB hC hT
  have hdim := topologicalKrullDim_S A B C hM hA hB hC
  have hsemi : Function.Semiconj (sCodimPt A B C hdim) (flipAPair A B C ∘ flipBPair A B C)
      (σA A B C hM hA hC ∘ σB A B C hM hB hC) := fun z ↦ by
    simp only [Function.comp_apply]
    rw [sCodimPt_flipAPair A B C hM hA hB hC hT, sCodimPt_flipBPair A B C hM hA hB hC hT]
  have h1 : (σA A B C hM hA hC ∘ σB A B C hM hB hC)^[n] (sCodimPt A B C hdim z₀) =
      sCodimPt A B C hdim z₀ := by
    rw [← hsemi.iterate_right n, h₀]
  have h2 := iterate_eq_of_iterate_eq_flip A B C hM hA hB hC hT n _ h1 (sCodimPt A B C hdim z)
  rw [← hsemi.iterate_right n] at h2
  exact sCodimPt_injective A B C hdim h2

end Poncelet
