module

public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Abel

/-! # The closure argument

The divisor-class form of the closure step. Let `ι : P → G` send points to divisors, and let `H` be
the subgroup of principal divisors. Suppose `σ` and `τ` are maps on points such that the divisor
classes `[x] + [σ x]` and `[x] + [τ x]` do not depend on `x` (the fibres of `S → A` and `S → B`),
and that distinct points have distinct classes (positive genus). Then `[τ (σ x)] - [x]` is a
constant class `D`. So if `(τ ∘ σ)ⁿ` fixes one point, then `n • D = 0`, and `(τ ∘ σ)ⁿ` fixes
every point (`iterate_eq_of_iterate_eq`). -/

@[expose] public section

namespace Poncelet

variable {P G : Type*} [AddCommGroup G] (H : AddSubgroup G) (ι : P → G) (σ τ : P → P)

/-- In `G ⧸ H`, if `[x] + [σ x]` is constant, then `[σ x] = c - [x]`. -/
private theorem mk_σ_eq (hσ : ∀ x y, ι x + ι (σ x) - (ι y + ι (σ y)) ∈ H) (x₀ x : P) :
    (QuotientAddGroup.mk (ι (σ x)) : G ⧸ H) =
      QuotientAddGroup.mk (ι x₀ + ι (σ x₀)) - QuotientAddGroup.mk (ι x) := by
  rw [eq_sub_iff_add_eq, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem, add_comm]
  exact hσ x x₀

/-- `[(τ ∘ σ)ⁿ x] = [x] + n • D` for a fixed class `D`. -/
private theorem mk_iterate (hσ : ∀ x y, ι x + ι (σ x) - (ι y + ι (σ y)) ∈ H)
    (hτ : ∀ x y, ι x + ι (τ x) - (ι y + ι (τ y)) ∈ H) (x₀ : P) (n : ℕ) (x : P) :
    (QuotientAddGroup.mk (ι ((τ ∘ σ)^[n] x)) : G ⧸ H) = QuotientAddGroup.mk (ι x) +
      n • (QuotientAddGroup.mk (ι x₀ + ι (τ x₀)) - QuotientAddGroup.mk (ι x₀ + ι (σ x₀))) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, Function.comp_apply, mk_σ_eq H ι τ hτ x₀,
      mk_σ_eq H ι σ hσ x₀, succ_nsmul]
    abel

/-- **The closure argument.** If `[x] + [σ x]` and `[x] + [τ x]` are constant classes and points
are separated by their classes, then whenever `(τ ∘ σ)ⁿ` fixes one point, it fixes every point. -/
theorem iterate_eq_of_iterate_eq (hσ : ∀ x y, ι x + ι (σ x) - (ι y + ι (σ y)) ∈ H)
    (hτ : ∀ x y, ι x + ι (τ x) - (ι y + ι (τ y)) ∈ H) (hsep : ∀ x y, ι x - ι y ∈ H → x = y)
    (n : ℕ) (x₀ : P) (h₀ : (τ ∘ σ)^[n] x₀ = x₀) (y : P) : (τ ∘ σ)^[n] y = y := by
  have hD := mk_iterate H ι σ τ hσ hτ x₀ n x₀
  rw [h₀, left_eq_add] at hD
  have hy := mk_iterate H ι σ τ hσ hτ x₀ n y
  rw [hD, add_zero, QuotientAddGroup.eq_iff_sub_mem] at hy
  exact hsep _ _ hy

end Poncelet
