module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Transversality of a conic and a dual conic

For conics `A`, `B` and a bilinear form `C`, `Poncelet.Transversal A B C` is the hypothesis that
`A` and the dual conic of `B` meet transversally. -/

@[expose] public section

namespace Poncelet

/-- **`A` and the dual conic of `B` meet transversally.** There is no point `X` of `A` whose
tangent line `Y` (`α • polar A X = C(·, Y)`) is a line of `B` touching the dual conic of `B` at
`X` (`β • polar B Y = C(X, ·)`). -/
def Transversal {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M) : Prop :=
  ∀ X Y : M, X ≠ 0 → Y ≠ 0 → A X = 0 → B Y = 0 → ∀ α β : K,
    ¬ ((∀ v, α * QuadraticMap.polar A X v = C v Y) ∧
      (∀ w, β * QuadraticMap.polar B Y w = C X w))

end Poncelet
