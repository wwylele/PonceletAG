module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-! # Quadratic forms in odd dimension

In characteristic two the polar form of a quadratic form is alternating (`polar Q x x = 2 • Q x`),
and a nondegenerate alternating form lives in even dimension. So a quadratic form on an
odd-dimensional space with nondegenerate polar form forces `2 ≠ 0`
(`QuadraticForm.two_ne_zero_of_odd_finrank`). -/

public section

namespace QuadraticForm

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- A quadratic form with nondegenerate polar form on an odd-dimensional space exists only away
from characteristic two. -/
theorem two_ne_zero_of_odd_finrank (Q : QuadraticForm K M) (hodd : Odd (Module.finrank K M))
    (hQ : Q.polarBilin.Nondegenerate) : (2 : K) ≠ 0 := by
  intro h2
  have halt : Q.polarBilin.IsAlt := fun x ↦ by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat,
      h2, zero_mul]
  exact Nat.not_even_iff_odd.mpr hodd (LinearMap.BilinForm.IsAlt.even_finrank halt hQ)

/-- `two_ne_zero_of_odd_finrank` as a `NeZero` instance, for `finrank K M = 3`. -/
theorem neZero_two_of_finrank_eq_three (Q : QuadraticForm K M) (hM : Module.finrank K M = 3)
    (hQ : Q.polarBilin.Nondegenerate) : NeZero (2 : K) :=
  ⟨Q.two_ne_zero_of_odd_finrank (by rw [hM]; decide) hQ⟩

end QuadraticForm
