module

public import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-! # Nondegenerate quadratic forms away from characteristic two

Away from characteristic two, a quadratic form is nondegenerate (`QuadraticMap.Nondegenerate`) iff
its polar form is (`QuadraticMap.nondegenerate_polar_iff`). The project states its hypotheses with
`QuadraticMap.Nondegenerate` and uses `QuadraticMap.Nondegenerate.polarBilin` where the proof needs
the polar form. -/

public section

namespace QuadraticMap.Nondegenerate

variable {K M : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup M] [Module K M]

/-- Away from characteristic two, a nondegenerate quadratic form has nondegenerate polar form. -/
theorem polarBilin {Q : QuadraticForm K M} (hQ : Q.Nondegenerate) : Q.polarBilin.Nondegenerate :=
  let _ := invertibleOfNonzero (two_ne_zero : (2 : K) ≠ 0)
  QuadraticMap.nondegenerate_polar_iff.mpr hQ

end QuadraticMap.Nondegenerate
