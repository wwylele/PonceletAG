module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.DegreeZero
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree

/-! # The fibre relation for a quadratic extension of function fields

Over an algebraically closed field `k`, let `F' / F` be a quadratic Galois extension of function
fields with `F` of genus zero, and let `σ` be the nontrivial automorphism. For a place `Q` of `F'`,
the divisor `Q + σ Q` is the conorm of the place below `Q`: either `Q ≠ σ Q` are the two places
over it, unramified, or `Q = σ Q` is the only one, with ramification index two. Since any two
places of `F` are linearly equivalent in genus zero, all the divisors `Q + σ Q` are linearly
equivalent (`Poncelet.exists_principal_eq_add_smul_sub_add_smul`). -/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace Poncelet

theorem WeilDivisor.coeff_ofPoint_eq_ite {X : Type*} [DecidableEq X] (x y : X) :
    (WeilDivisor.ofPoint x).coeff y = if y = x then 1 else 0 := by
  split_ifs with h
  · subst h; exact WeilDivisor.coeff_ofPoint_self y
  · exact WeilDivisor.coeff_ofPoint_of_ne h

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **In genus zero, any two places of degree one are linearly equivalent.** By Riemann's
inequality the degree-zero divisor `P - Q` has `ℓ(P - Q) ≥ 1`, so it is principal. -/
theorem exists_principal_eq_ofPoint_sub_ofPoint_of_genus_eq_zero (hF : IsFunctionField k F)
    (hg : genus k F = 0) {P Q : Place k F} (hP : P.degree = 1) (hQ : Q.degree = 1) :
    ∃ z : Fˣ, Divisor.principal hF z = WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q := by
  have hdeg : Divisor.degree (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) = 0 := by
    rw [map_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint, hP, hQ, sub_self]
  refine (Divisor.one_le_dim_iff_exists_principal_eq_of_degree_eq_zero hF hdeg).mp ?_
  have := Divisor.degree_add_one_sub_genus_le_dim hF
    (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q)
  rw [hdeg, hg] at this
  have h1 : (1 : ℤ) ≤ Divisor.dim (WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) := by
    simpa using this
  exact_mod_cast h1

section Quadratic

variable {F' : Type*} [Field F'] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
  [FiniteDimensional F F'] [IsGalois F F'] (h2 : Module.finrank F F' = 2)
  (σ : F' ≃ₐ[F] F') (hσ : σ ≠ 1)

include h2 hσ in
/-- The automorphisms of a quadratic Galois extension are `1` and `σ`. -/
theorem eq_one_or_eq_of_finrank_eq_two (τ : F' ≃ₐ[F] F') : τ = 1 ∨ τ = σ := by
  classical
  by_contra h
  push Not at h
  have hcard : Fintype.card (F' ≃ₐ[F] F') = 2 := by
    rw [← h2, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have : ({1, σ, τ} : Finset (F' ≃ₐ[F] F')).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hσ.symm, h.1.symm]),
      Finset.card_pair (Ne.symm h.2)]
  have := Finset.card_le_univ ({1, σ, τ} : Finset (F' ≃ₐ[F] F'))
  omega

instance : ∀ P : Place k F, Finite {P' : Place k F' // P'.restrict k F = P} :=
  fun P ↦ (Place.finite_setOf_restrict_eq (k' := k) (F' := F') k F P).to_subtype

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

include h2 hσ in
/-- **The fibre relation.** In a quadratic Galois extension `F' / F` of function fields over an
algebraically closed field, with `F` of genus zero, the divisors `Q + σ Q` are all linearly
equivalent. -/
theorem exists_principal_eq_add_smul_sub_add_smul [IsAlgClosed k] (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') (hg : genus k F = 0) (Q₁ Q₂ : Place k F') :
    ∃ z : F'ˣ, Divisor.principal hF' z =
      WeilDivisor.ofPoint Q₁ + WeilDivisor.ofPoint (σ • Q₁) -
        (WeilDivisor.ofPoint Q₂ + WeilDivisor.ofPoint (σ • Q₂)) := by
  obtain ⟨z, hz⟩ := exists_principal_eq_ofPoint_sub_ofPoint_of_genus_eq_zero hF hg
    (Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P := Q₁.restrict k F) hF)
    (Place.degree_eq_one_of_isAlgClosed_of_isFunctionField (P := Q₂.restrict k F) hF)
  refine ⟨Units.map (algebraMap F F' : F →* F') z, ?_⟩
  rw [← Divisor.conorm_principal k F' hF hF', hz, map_sub, conorm_restrict_eq h2 σ hσ hF hF',
    conorm_restrict_eq h2 σ hσ hF hF']

end Quadratic

end Poncelet
