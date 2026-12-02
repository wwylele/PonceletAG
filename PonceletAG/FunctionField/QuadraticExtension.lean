module

public import PonceletAG.FunctionField.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.Galois.Basic

/-! # The fibres of a quadratic extension of function fields

Over an algebraically closed field `k`, let `F' / F` be a quadratic Galois extension of function
fields, and let `σ` be the nontrivial automorphism. For a place `Q` of `F'`, the divisor `Q + σ Q`
is the conorm of the place below `Q` (`Poncelet.conorm_restrict_eq`): either `Q ≠ σ Q` are the two
places over it, unramified, or `Q = σ Q` is the only one, with ramification index two. -/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace Poncelet

private theorem WeilDivisor.coeff_ofPoint_eq_ite {X : Type*} [DecidableEq X] (x y : X) :
    (WeilDivisor.ofPoint x).coeff y = if y = x then 1 else 0 := by
  split_ifs with h
  · subst h; exact WeilDivisor.coeff_ofPoint_self y
  · exact WeilDivisor.coeff_ofPoint_of_ne h

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

section Quadratic

variable {F' : Type*} [Field F'] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
  [FiniteDimensional F F'] [IsGalois F F'] (h2 : Module.finrank F F' = 2)
  (σ : F' ≃ₐ[F] F') (hσ : σ ≠ 1)

include h2 hσ in
/-- The automorphisms of a quadratic Galois extension are `1` and `σ`. -/
theorem eq_one_or_eq_of_finrank_eq_two (τ : F' ≃ₐ[F] F') : τ = 1 ∨ τ = σ :=
  have : Algebra.IsQuadraticExtension F F' := { finrank_eq_two' := h2 }
  Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F F' hσ τ

include h2 hσ in
/-- **The conorm of the place below `Q` is `Q + σ Q`** in a quadratic Galois extension, over an
algebraically closed field of constants. -/
theorem conorm_restrict_eq [IsAlgClosed k] (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (Q : Place k F') :
    Divisor.conorm k F' (WeilDivisor.ofPoint (Q.restrict k F)) =
      WeilDivisor.ofPoint Q + WeilDivisor.ofPoint (σ • Q) := by
  classical
  have hrel : Place.relativeDegree k F Q = 1 := by
    have := Place.degree_eq_degree_restrict_mul_relativeDegree k F Q
    rwa [Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P := Q) hF',
      Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P := Q.restrict k F) hF, one_mul,
      eq_comm] at this
  have hfib := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (F := F) Q
  rw [hrel, mul_one, h2] at hfib
  have horbit : {Q' : Place k F' | Q'.restrict k F = Q.restrict k F} = {Q, σ • Q} := by
    rw [Place.setOf_restrict_eq_eq_orbit]
    ext Q'
    simp only [MulAction.mem_orbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      rcases eq_one_or_eq_of_finrank_eq_two h2 σ hσ τ with rfl | rfl
      · exact Or.inl (one_smul _ _)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨σ, rfl⟩
  rw [horbit] at hfib
  refine WeilDivisor.ext fun Q' ↦ ?_
  rw [Divisor.coeff_conorm]
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_eq_ite]
  by_cases hQ' : Q'.restrict k F = Q.restrict k F
  · have he := Place.ramificationIdx_eq_of_restrict_eq (F := F) hQ'
    have hmem : Q' ∈ ({Q, σ • Q} : Set (Place k F')) := horbit ▸ hQ'
    by_cases hfix : σ • Q = Q
    · rw [hfix, Set.pair_eq_singleton, Set.ncard_singleton, one_mul] at hfib
      rw [hfix] at hmem ⊢
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hmem
      subst hmem
      simp [hfib]
    · rw [Set.ncard_pair (Ne.symm hfix)] at hfib
      have he1 : Place.ramificationIdx F Q = 1 := by omega
      rcases hmem with rfl | rfl
      · simp [he1, Ne.symm hfix]
      · simp [he, he1, hfix]
  · have h1 : Q' ≠ Q := fun h ↦ hQ' (h ▸ rfl)
    have h2' : Q' ≠ σ • Q := fun h ↦ hQ' (h ▸ Place.restrict_smul σ Q)
    simp [hQ', h1, h2']

end Quadratic

end Poncelet
