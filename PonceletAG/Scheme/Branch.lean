module

public import PonceletAG.Scheme.FiniteFlat
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion

/-! # A branch point of `S → A`

Over an algebraically closed field, some fibre of `S → A` has a single point
(`exists_subsingleton_fibre_sToA`).

* (Linear algebra) Two ternary quadratic forms, one nondegenerate, have a common nonzero zero
  (`Matrix.exists_common_zero`). Applied to `B` and to `A` composed with `y ↦ C⁻¹ (P_B y)`, this
  gives `x` on `A` and `Y` on `B` with `P_B Y = C x`, i.e. the line `C(x, ·) = 0` is the tangent
  to `B` at `Y`.
* (Double root) On the local model `R[s]/(f)` of `S 0 B C` around the image `y` of `x` in `ℙ²`,
  `f` is `B` restricted to the line `C(x, ·) = 0`. Since `Y` lies on this line and is in the
  radical of `B` restricted to it, the discriminant of `f` vanishes at `y`.
* (One prime) A monic quadratic whose discriminant lies in `𝔭` has a single prime over `𝔭`
  (`AdjoinRoot.eq_of_comap_eq_of_disc_mem`). -/

@[expose] public section

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Linear algebra -/

namespace Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

omit [DecidableEq ι] in
private theorem dotProduct_mulVec_add_smul (G : Matrix ι ι K) (p q : ι → K) (α β : K) :
    (α • p + β • q) ⬝ᵥ G *ᵥ (α • p + β • q) =
      α ^ 2 * (p ⬝ᵥ G *ᵥ p) + α * β * (p ⬝ᵥ G *ᵥ q + q ⬝ᵥ G *ᵥ p) +
        β ^ 2 * (q ⬝ᵥ G *ᵥ q) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- Over an algebraically closed field, a quadratic form vanishes at a nonzero point of every
pencil `α p + β q`. -/
private theorem exists_dotProduct_mulVec_eq_zero [IsAlgClosed K] (G : Matrix ι ι K) (p q : ι → K) :
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ (α • p + β • q) ⬝ᵥ G *ᵥ (α • p + β • q) = 0 := by
  by_cases ha : p ⬝ᵥ G *ᵥ p = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
  set a := p ⬝ᵥ G *ᵥ p
  set b := p ⬝ᵥ G *ᵥ q + q ⬝ᵥ G *ᵥ p
  set c := q ⬝ᵥ G *ᵥ q
  have hdeg : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).degree ≠ 0 := by
    rw [Polynomial.degree_quadratic ha]; decide
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨t, 1, Or.inr one_ne_zero, ?_⟩
  rw [dotProduct_mulVec_add_smul]
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at ht
  rw [← ht]
  ring

/-- **Two conics meet.** Over an algebraically closed field, two symmetric quadratic forms in
at least three variables, one of them nondegenerate, have a common nonzero zero. -/
private theorem exists_common_zero [IsAlgClosed K] (G₁ G₂ : Matrix ι ι K) (h₁ : IsUnit G₁.det)
    (hG₁ : G₁ᵀ = G₁) (hG₂ : G₂ᵀ = G₂) (hι : 3 ≤ Fintype.card ι) :
    ∃ u : ι → K, u ≠ 0 ∧ u ⬝ᵥ G₁ *ᵥ u = 0 ∧ u ⬝ᵥ G₂ *ᵥ u = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  -- An eigenvector `v` of `G₁⁻¹ G₂` is in the kernel of `G' = G₂ - λ G₁`.
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (G₁⁻¹ * G₂))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hTv : (G₁⁻¹ * G₂) *ᵥ v = μ • v := by
    rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul
  set G' := G₂ - μ • G₁
  have hG'v : G' *ᵥ v = 0 := by
    have : G₂ *ᵥ v = G₁ *ᵥ ((G₁⁻¹ * G₂) *ᵥ v) := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ h₁]
    rw [sub_mulVec, this, hTv, mulVec_smul, smul_mulVec, sub_self]
  have hG' : G'ᵀ = G' := by simp [G', transpose_sub, transpose_smul, hG₁, hG₂]
  -- A zero `w` of `G'` with `w j = 0`, where `v j ≠ 0`.
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
  obtain ⟨i₁, hi₁, i₂, hi₂, hi⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]; omega :
      1 < (Finset.univ.erase j).card)
  obtain ⟨α, β, hαβ, hw⟩ := exists_dotProduct_mulVec_eq_zero G' (Pi.single i₁ 1) (Pi.single i₂ 1)
  set w := α • (Pi.single i₁ 1 : ι → K) + β • Pi.single i₂ 1
  have hwj : w j = 0 := by
    simp [w, (Finset.ne_of_mem_erase hi₁).symm,
      (Finset.ne_of_mem_erase hi₂).symm]
  have hw0 : w ≠ 0 := by
    intro h
    rcases hαβ with h' | h'
    · apply h'; simpa [w, Pi.single_apply, hi, Ne.symm hi] using congrFun h i₁
    · apply h'; simpa [w, Pi.single_apply, hi, Ne.symm hi] using congrFun h i₂
  -- A zero `u` of `G₁` on the pencil spanned by `v` and `w`.
  obtain ⟨γ, δ, hγδ, hu⟩ := exists_dotProduct_mulVec_eq_zero G₁ v w
  refine ⟨γ • v + δ • w, fun h ↦ ?_, hu, ?_⟩
  · rcases hγδ with h' | h'
    · have := congrFun h j
      simp [hwj] at this
      tauto
    · have hγ : γ = 0 := by
        by_contra hγ
        have : γ * v j = 0 := by simpa [hwj] using congrFun h j
        exact hj ((mul_eq_zero.mp this).resolve_left hγ)
      rw [hγ, zero_smul, zero_add, smul_eq_zero] at h
      tauto
  · have hG₂ : G₂ = G' + μ • G₁ := by simp [G']
    have hvw : v ⬝ᵥ G' *ᵥ w = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hG', hG'v, zero_dotProduct]
    rw [hG₂, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hu, smul_zero, add_zero,
      dotProduct_mulVec_add_smul, hG'v, dotProduct_zero, hvw, hw]
    simp

end Matrix

/-! ### Cross products -/

open Matrix

namespace Poncelet

/-- Expansion of a vector in the frame `w, v, u` of `K³`. -/
private theorem cross_frame {T : Type*} [CommRing T] (Y w v u : Fin 3 → T) :
    ((w ⨯₃ v) ⬝ᵥ u) • Y =
      (Y ⬝ᵥ (v ⨯₃ u)) • w + (Y ⬝ᵥ (u ⨯₃ w)) • v + (Y ⬝ᵥ (w ⨯₃ v)) • u := by
  ext i
  fin_cases i <;>
  simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- For `w = c × e l` and `v = a × c`: `Z ⬝ (w × v) = -(v l) (Z ⬝ c)`. -/
theorem dotProduct_cross_line {T : Type*} [CommRing T] (Z a c : Fin 3 → T) (l : Fin 3) :
    Z ⬝ᵥ ((c ⨯₃ Pi.single l 1) ⨯₃ (a ⨯₃ c)) = -((a ⨯₃ c) l) * (Z ⬝ᵥ c) := by
  fin_cases l <;>
  simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-! ### One prime over a branch point -/

/-- In `R[s]/(f)` for a monic quadratic `f = s² + b s + c`, `(2 s + b)² = b² - 4 c`. -/
theorem _root_.AdjoinRoot.two_mul_root_add_sq {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) (hdeg : f.natDegree = 2) :
    (2 * AdjoinRoot.root f + algebraMap R _ (f.coeff 1)) ^ 2 =
      algebraMap R _ (f.coeff 1 ^ 2 - 4 * f.coeff 0) := by
  have hf' : f = Polynomial.X ^ 2 + Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 0) := by
    have := Polynomial.as_sum_range' f 3 (by omega)
    rw [this]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [show f.coeff 2 = 1 by rw [← hdeg]; exact hf.coeff_natDegree]
    simp [Polynomial.C_mul_X_pow_eq_monomial.symm]
    ring
  have hρ : AdjoinRoot.root f ^ 2 + algebraMap R _ (f.coeff 1) * AdjoinRoot.root f +
      algebraMap R _ (f.coeff 0) = 0 := by
    have : Polynomial.aeval (AdjoinRoot.root f) (Polynomial.X ^ 2 +
        Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0)) = 0 := by
      rw [← hf', AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [Polynomial.aeval_def, Polynomial.eval₂_add] using this
  rw [map_sub, map_mul, map_pow, map_ofNat (algebraMap R (AdjoinRoot f)) 4]
  linear_combination 4 * hρ

/-- Every element of `R[s]/(f)`, for `f` monic of degree two, is `c₀ + c₁ s`. -/
theorem _root_.AdjoinRoot.exists_eq_add_mul_root {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.Monic) (hdeg : f.natDegree = 2) (z : AdjoinRoot f) :
    ∃ c₀ c₁ : R, z = algebraMap R _ c₀ + algebraMap R _ c₁ * AdjoinRoot.root f := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  have hdeg' : (g %ₘ f).natDegree ≤ 1 := by
    have := Polynomial.natDegree_modByMonic_lt g hf
      (fun h1 ↦ by rw [h1, Polynomial.natDegree_one] at hdeg; omega)
    omega
  have hg := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg'
  refine ⟨(g %ₘ f).coeff 0, (g %ₘ f).coeff 1, ?_⟩
  have hmod : AdjoinRoot.mk f g = AdjoinRoot.mk f (g %ₘ f) := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨g /ₘ f, by rw [Polynomial.modByMonic_eq_sub_mul_div g f]; ring⟩
  rw [hmod]
  conv_lhs => rw [hg]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, ← AdjoinRoot.algebraMap_eq]
  ring

/-- If the discriminant of a monic quadratic `f` over `R` (with `2` invertible) lies in a prime
`𝔭`, then `R[s]/(f)` has a single prime over `𝔭`. -/
private theorem _root_.AdjoinRoot.eq_of_comap_eq_of_disc_mem {R : Type*} [CommRing R]
    (h2 : IsUnit (2 : R))
    {f : Polynomial R} (hf : f.Monic) (hdeg : f.natDegree = 2) {𝔭 : Ideal R}
    (hdisc : f.coeff 1 ^ 2 - 4 * f.coeff 0 ∈ 𝔭) (Q₁ Q₂ : Ideal (AdjoinRoot f)) [Q₁.IsPrime]
    [Q₂.IsPrime] (h₁ : Q₁.comap (algebraMap R _) = 𝔭) (h₂ : Q₂.comap (algebraMap R _) = 𝔭) :
    Q₁ = Q₂ := by
  -- `u = 2 s + b` has `u² = disc`, so it lies in every prime over `𝔭`.
  set u := 2 * AdjoinRoot.root f + algebraMap R _ (f.coeff 1)
  have hu := AdjoinRoot.two_mul_root_add_sq hf hdeg
  have hmem (Q : Ideal (AdjoinRoot f)) [Q.IsPrime] (hQ : Q.comap (algebraMap R _) = 𝔭) : u ∈ Q :=
    Ideal.IsPrime.mem_of_pow_mem ‹_› 2 (by rw [hu, ← Ideal.mem_comap, hQ]; exact hdisc)
  -- Every element is `r₀ + r₁ u`.
  have hrep (z : AdjoinRoot f) : ∃ r₀ r₁ : R, z = algebraMap R _ r₀ + algebraMap R _ r₁ * u := by
    obtain ⟨c₀, c₁, rfl⟩ := AdjoinRoot.exists_eq_add_mul_root hf hdeg z
    set h := (h2.unit⁻¹ : Rˣ)
    have hH : (2 : AdjoinRoot f) * algebraMap R _ h = 1 := by
      rw [← map_ofNat (algebraMap R (AdjoinRoot f)) 2, ← map_mul, h2.mul_val_inv, map_one]
    refine ⟨c₀ - c₁ * h * f.coeff 1, c₁ * h, ?_⟩
    simp only [u, map_sub, map_mul]
    linear_combination (-(algebraMap R _ c₁ * AdjoinRoot.root f)) * hH
  ext z
  obtain ⟨r₀, r₁, rfl⟩ := hrep z
  have key (Q : Ideal (AdjoinRoot f)) [Q.IsPrime] (hQ : Q.comap (algebraMap R _) = 𝔭) :
      algebraMap R _ r₀ + algebraMap R _ r₁ * u ∈ Q ↔ r₀ ∈ 𝔭 := by
    rw [← hQ, Ideal.mem_comap]
    have := Q.mul_mem_left (algebraMap R _ r₁) (hmem Q hQ)
    exact ⟨fun h ↦ by simpa using Q.sub_mem h this, fun h ↦ Q.add_mem h this⟩
  rw [key Q₁ h₁, key Q₂ h₂]

/-! ### The polar form in coordinates -/

end Poncelet

namespace QuadraticForm

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (Q : QuadraticForm K M) {T : Type*} [CommRing T] [Algebra K T]

/-- The polar form of `Q` in coordinates, over a `K`-algebra. -/
noncomputable def polarCoord (α β : Fin (Module.finrank K M) → T) : T :=
  ∑ i, ∑ j, algebraMap K T (Q.polarMatrix i j) * α i * β j

private theorem polarCoord_eq_sum_quadCoeff (α β : Fin (Module.finrank K M) → T) :
    Q.polarCoord α β = ∑ i, ∑ j, algebraMap K T (Q.quadCoeff i j) * (α i * β j + β i * α j) := by
  simp only [polarCoord, polarMatrix_eq, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem aeval_eqn_eq_sum (α : Fin (Module.finrank K M) → T) :
    aeval α Q.eqn = ∑ i, ∑ j, algebraMap K T (Q.quadCoeff i j) * α i * α j := by
  simp [eqn]

theorem polarCoord_self (α : Fin (Module.finrank K M) → T) :
    Q.polarCoord α α = 2 * aeval α Q.eqn := by
  rw [polarCoord_eq_sum_quadCoeff, aeval_eqn_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem polarCoord_comm (α β : Fin (Module.finrank K M) → T) :
    Q.polarCoord α β = Q.polarCoord β α := by
  rw [polarCoord_eq_sum_quadCoeff, polarCoord_eq_sum_quadCoeff]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem polarCoord_add_smul_left (α β γ : Fin (Module.finrank K M) → T) (σ τ : T) :
    Q.polarCoord (σ • α + τ • β) γ = σ * Q.polarCoord α γ + τ * Q.polarCoord β γ := by
  simp only [polarCoord, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem polarCoord_smul_left (α γ : Fin (Module.finrank K M) → T) (σ : T) :
    Q.polarCoord (σ • α) γ = σ * Q.polarCoord α γ := by
  simpa using Q.polarCoord_add_smul_left α 0 γ σ 0

theorem polarCoord_smul_right (α γ : Fin (Module.finrank K M) → T) (σ : T) :
    Q.polarCoord α (σ • γ) = σ * Q.polarCoord α γ := by
  rw [polarCoord_comm, polarCoord_smul_left, polarCoord_comm]

theorem map_polarCoord {T' : Type*} [CommRing T'] [Algebra K T'] (φ : T →ₐ[K] T')
    (α β : Fin (Module.finrank K M) → T) :
    φ (Q.polarCoord α β) = Q.polarCoord (φ ∘ α) (φ ∘ β) := by
  simp [polarCoord, map_sum, map_mul]

/-- The polar form of a `K`-point `Y` is the linear form `Y ᵥ* P`. -/
private theorem polarCoord_algebraMap_left (Y : Fin (Module.finrank K M) → K)
    (u : Fin (Module.finrank K M) → T) :
    Q.polarCoord (algebraMap K T ∘ Y) u = ∑ j, algebraMap K T ((Y ᵥ* Q.polarMatrix) j) * u j := by
  rw [polarCoord, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.vecMul, dotProduct, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Function.comp_apply, map_mul]; ring

/-- `Q` on the line `α + s β`. -/
private theorem aeval_line (α β : Fin (Module.finrank K M) → T) :
    aeval (fun j ↦ Polynomial.C (α j) + Polynomial.C (β j) * Polynomial.X) Q.eqn =
      Polynomial.C (aeval α Q.eqn) + Polynomial.C (Q.polarCoord α β) * Polynomial.X +
        Polynomial.C (aeval β Q.eqn) * Polynomial.X ^ 2 := by
  rw [aeval_eqn_eq_sum, aeval_eqn_eq_sum, polarCoord_eq_sum_quadCoeff]
  simp only [eqn, map_sum, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_apply,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [map_add, map_mul]; ring

/-- If some nonzero `σ w + τ v` is orthogonal to both `w` and `v`, then `Q` restricted to the
line `w + s v` has vanishing discriminant. -/
private theorem disc_eq_zero_of_radical {L : Type*} [Field L] [Algebra K L]
    (w v : Fin (Module.finrank K M) → L) (σ τ : L) (hστ : σ ≠ 0 ∨ τ ≠ 0)
    (hw : Q.polarCoord (σ • w + τ • v) w = 0) (hv : Q.polarCoord (σ • w + τ • v) v = 0) :
    Q.polarCoord w v ^ 2 - 4 * aeval w Q.eqn * aeval v Q.eqn = 0 := by
  rw [polarCoord_add_smul_left, polarCoord_self] at hw hv
  rw [Q.polarCoord_comm v w] at hw
  set d := Q.polarCoord w v ^ 2 - 4 * aeval w Q.eqn * aeval v Q.eqn
  have h₁ : σ * d = 0 := by
    linear_combination Q.polarCoord w v * hv - 2 * aeval v Q.eqn * hw
  have h₂ : τ * d = 0 := by
    linear_combination Q.polarCoord w v * hw - 2 * aeval w Q.eqn * hv
  rcases hστ with h | h
  · exact (mul_eq_zero.mp h₁).resolve_left h
  · exact (mul_eq_zero.mp h₂).resolve_left h

end QuadraticForm

/-! ### The tangent line through a point of `A` -/

namespace Poncelet

section Tangent

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

open Matrix

private theorem _root_.QuadraticForm.polarMatrix_transpose (Q : QuadraticForm K M) :
    Q.polarMatrixᵀ = Q.polarMatrix := by
  ext i j
  simp [QuadraticMap.polar_comm]

private theorem _root_.QuadraticForm.dotProduct_polarMatrix_mulVec (Q : QuadraticForm K M)
    (Y : Fin (Module.finrank K M) → K) :
    Y ⬝ᵥ Q.polarMatrix *ᵥ Y = 2 * aeval Y Q.eqn := by
  rw [← Q.polarCoord_self, QuadraticForm.polarCoord, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

/-- **The branch point.** Over an algebraically closed field there are a point `x` of `A` and a
point `Y` of `B` such that `C(x, ·)` is the polar of `Y` with respect to `B`: the line
`C(x, ·) = 0` is the tangent to `B` at `Y`. -/
private theorem exists_branch_data (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)
    [IsAlgClosed K] (hM : Module.finrank K M = 3)
    [NeZero (2 : K)] (hB : B.Nondegenerate) (hC : C.Nondegenerate) :
    ∃ x Y : Fin (Module.finrank K M) → K, x ≠ 0 ∧ Y ≠ 0 ∧ aeval x A.eqn = 0 ∧
      aeval Y B.eqn = 0 ∧
      x ᵥ* LinearMap.BilinForm.toMatrix (Module.finBasis K M) C = Y ᵥ* B.polarMatrix := by
  set Cm := LinearMap.BilinForm.toMatrix (Module.finBasis K M) C
  have hCm : IsUnit Cm.det := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero
    (Module.finBasis K M)).mp hC |>.isUnit
  have hPB : B.polarMatrix.det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis K M)).mp hB.polarBilin
  obtain ⟨N, hN⟩ : ∃ N, N = B.polarMatrix * Cm⁻¹ := ⟨_, rfl⟩
  obtain ⟨Y, hY, hYB, hYA⟩ := exists_common_zero B.polarMatrix (N * A.polarMatrix * Nᵀ)
    hPB.isUnit B.polarMatrix_transpose
    (by rw [transpose_mul, transpose_mul, transpose_transpose, A.polarMatrix_transpose,
      Matrix.mul_assoc])
    (by rw [Fintype.card_fin, hM])
  set x := Y ᵥ* N
  have hx : x ᵥ* Cm = Y ᵥ* B.polarMatrix := by
    rw [vecMul_vecMul, hN, Matrix.nonsing_inv_mul_cancel_right _ _ hCm]
  refine ⟨x, Y, fun h ↦ ?_, hY, ?_, ?_, hx⟩
  · apply hPB
    rw [← exists_vecMul_eq_zero_iff]
    exact ⟨Y, hY, by rw [← hx, h, zero_vecMul]⟩
  · have : x ⬝ᵥ A.polarMatrix *ᵥ x = 0 := by
      rw [← hYA, dotProduct_mulVec Y, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose,
        dotProduct_comm (N *ᵥ _) Y, dotProduct_mulVec Y N, dotProduct_mulVec x, dotProduct_comm]
    rw [A.dotProduct_polarMatrix_mulVec] at this
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  · rw [B.dotProduct_polarMatrix_mulVec] at hYB
    exact (mul_eq_zero.mp hYB).resolve_left two_ne_zero

end Tangent

/-! ### Points of a conic with given coordinates -/

end Poncelet

section ChartPoint

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Poncelet

omit [FiniteDimensional K M] in
theorem _root_.MvPolynomial.eval_smul_of_isHomogeneous
    {f : MvPolynomial (Fin (Module.finrank K M)) K}
    {d : ℕ} (hf : f.IsHomogeneous d) (c : K) (y : Fin (Module.finrank K M) → K) :
    eval (c • y) f = c ^ d * eval y f := by
  have := hf.eval₂_mul_const (RingHom.id K) y c
  have h' : c • y = fun i ↦ y i * c := by ext i; simp [mul_comm]
  rw [h']
  exact this.trans (mul_comm _ _)

end Poncelet

namespace QuadraticForm

variable (Q : QuadraticForm K M)

/-- `toZero` pulls `D₊(q)` back to `D₊(q)`. -/
private theorem toZero_preimage_basicOpen_mk (q : MvPolynomial (Fin (Module.finrank K M)) K) :
    Q.toZero ⁻¹ᵁ Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ q) =
      Proj.basicOpen Q.grading (Ideal.Quotient.mk _ q) := by
  rw [toZero, Proj.map_preimage_basicOpen, ringFromZero_mk]

private theorem surjective_ringFromZero : Function.Surjective Q.ringFromZero := by
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk _ p, Q.ringFromZero_mk p⟩

instance : IsClosedImmersion Q.toZero :=
  Proj.isClosedImmersion_map _ _ Q.surjective_ringFromZero

variable (k : Fin (Module.finrank K M)) (x : Fin (Module.finrank K M) → K) (hxk : x k ≠ 0)
  (hx : aeval x Q.eqn = 0)

include hxk hx

/-- Evaluation at `x / x k` on the chart `D₊(x k)`. -/
noncomputable def chartEval : Q.chartRing (X k) →+* K :=
  Ideal.Quotient.lift _ (eval ((x k)⁻¹ • x)) (by
    have : Ideal.span {Q.eqn, X k - 1} ≤ RingHom.ker (eval ((x k)⁻¹ • x)) := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker,
          MvPolynomial.eval_smul_of_isHomogeneous Q.eqn_isHomogeneous,
          show eval x Q.eqn = 0 by simpa [coe_aeval_eq_eval] using hx, mul_zero]
      · simp [hxk]
    exact fun a ha ↦ this ha)

theorem chartEval_mk (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    Q.chartEval k x hxk hx (Ideal.Quotient.mk _ f) = eval ((x k)⁻¹ • x) f :=
  Ideal.Quotient.lift_mk ..

/-- The point `x / x k` of `Spec K[x]/(Q, x k - 1)`. -/
noncomputable def chartPrime : Spec ↧(Q.chartRing (X k)) :=
  ⟨RingHom.ker (Q.chartEval k x hxk hx), RingHom.ker_isPrime _⟩

/-- The point `x` of the conic, on the chart `D₊(x k)`. -/
noncomputable def chartPoint : Q.scheme :=
  (Proj.basicOpen Q.grading (Ideal.Quotient.mk _ (X k))).ι
    ((Q.chartIsoSpec (X k) (isHomogeneous_X K k)).inv (Q.chartPrime k x hxk hx))

/-- The point `x` lies in `D₊(q)` exactly when `q(x) ≠ 0`. -/
private theorem chartPoint_mem_basicOpen_iff (q : MvPolynomial (Fin (Module.finrank K M)) K)
    (hq : q.IsHomogeneous 1) :
    Q.chartPoint k x hxk hx ∈ Proj.basicOpen Q.grading (Ideal.Quotient.mk _ q) ↔
      eval x q ≠ 0 := by
  rw [chartPoint, Q.mem_basicOpen_iff_chartIsoSpec (X k) (isHomogeneous_X K k) q hq,
    Scheme.inv_hom_apply]
  change Ideal.Quotient.mk _ q ∉ RingHom.ker (Q.chartEval k x hxk hx) ↔ _
  rw [RingHom.mem_ker, chartEval_mk, MvPolynomial.eval_smul_of_isHomogeneous hq]
  simp [hxk]

end QuadraticForm

namespace Poncelet

/-- On the chart `D₊(x k)` of `ℙ²`, a `K`-algebra map killing the linear forms `x k X i - x i X k`
is evaluation at `x / x k`. -/
private theorem algHom_mk_eq_eval {L : Type*} [CommRing L] [Algebra K L]
    (k : Fin (Module.finrank K M))
    (x : Fin (Module.finrank K M) → K) (hxk : x k ≠ 0)
    (ψ : Q0(K, M).chartRing (X k) →ₐ[K] L)
    (h : ∀ i, ψ (Ideal.Quotient.mk _ (MvPolynomial.C (x k) * X i - MvPolynomial.C (x i) * X k)) =
      0) (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    ψ (Ideal.Quotient.mk _ f) = algebraMap K L (eval ((x k)⁻¹ • x) f) := by
  have hk : ψ (Ideal.Quotient.mk _ (X k)) = 1 := by
    rw [Q0(K, M).chartRing_mk_p, map_one]
  have hmk (c : K) : (Ideal.Quotient.mk (Ideal.span {Q0(K, M).eqn, X k - 1}) (MvPolynomial.C c)) =
      algebraMap K _ c := rfl
  have : ψ.comp (Ideal.Quotient.mkₐ K _) = (Algebra.ofId K L).comp (aeval ((x k)⁻¹ • x)) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    have hi := h i
    simp only [map_sub, map_mul, hmk, AlgHom.commutes, hk, mul_one] at hi
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X, Pi.smul_apply, smul_eq_mul,
      Algebra.ofId_apply, map_mul]
    calc ψ (Ideal.Quotient.mk _ (X i))
        = algebraMap K L (x k)⁻¹ * (algebraMap K L (x k) * ψ (Ideal.Quotient.mk _ (X i))) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hxk, map_one, one_mul]
      _ = _ := by rw [sub_eq_zero.mp hi]
  have := congr($this f)
  simpa [coe_aeval_eq_eval] using this

end Poncelet

end ChartPoint

/-! ### Fibres through an isomorphism of arrows -/

namespace Poncelet

private theorem eq_of_arrowIso {X Y X' Y' : Scheme} (f : X ⟶ Y) (U : Y.Opens) (g : X' ⟶ Y')
    (E : Arrow.mk (f ∣_ U) ≅ Arrow.mk g) {x₁ x₂ : X} (hx₁ : f x₁ ∈ U) (hx₂ : f x₂ = f x₁)
    (h : ∀ z₁ z₂, g z₁ = E.hom.right ⟨f x₁, hx₁⟩ → g z₂ = E.hom.right ⟨f x₁, hx₁⟩ → z₁ = z₂) :
    x₁ = x₂ := by
  let x₁' : (f ⁻¹ᵁ U).toScheme := ⟨x₁, hx₁⟩
  let x₂' : (f ⁻¹ᵁ U).toScheme := ⟨x₂, show f x₂ ∈ U from hx₂ ▸ hx₁⟩
  have hw (x' : (f ⁻¹ᵁ U).toScheme) : g (E.hom.left x') = E.hom.right ((f ∣_ U) x') := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congr($(E.hom.w).base x')
  have h₁ : (f ∣_ U) x₁' = ⟨f x₁, hx₁⟩ := Subtype.ext (morphismRestrict_base_coe f U x₁')
  have h₂ : (f ∣_ U) x₂' = ⟨f x₁, hx₁⟩ :=
    Subtype.ext ((morphismRestrict_base_coe f U x₂').trans hx₂)
  have heq := h _ _ ((hw x₁').trans (by rw [h₁])) ((hw x₂').trans (by rw [h₂]))
  have hinv (x' : (f ⁻¹ᵁ U).toScheme) : E.inv.left (E.hom.left x') = x' := by
    rw [← Scheme.Hom.comp_apply, ← Arrow.comp_left, E.hom_inv_id, Arrow.id_left]
    rfl
  have := congrArg Subtype.val ((hinv x₁').symm.trans ((congrArg E.inv.left heq).trans (hinv x₂')))
  exact this

/-! ### The discriminant at the branch point -/

private theorem _root_.MvPolynomial.aeval_algebraMap_comp {σ K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] (Y : σ → K) (f : MvPolynomial σ K) :
    aeval (algebraMap K L ∘ Y) f = algebraMap K L (eval Y f) := by
  rw [aeval_def, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]

section Disc

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open Matrix

private theorem eval_linForm (z : Fin (Module.finrank K M) → K) (j : Fin (Module.finrank K M)) :
    eval z (C.linForm j) =
      (z ᵥ* LinearMap.BilinForm.toMatrix (Module.finBasis K M) C) j := by
  simp [LinearMap.BilinForm.linForm, vecMul, dotProduct, LinearMap.BilinForm.toMatrix_apply,
    mul_comm]

variable (hM : Module.finrank K M = 3) (p : MvPolynomial (Fin (Module.finrank K M)) K)
  (a : Fin (Module.finrank K M) → K) (l : Fin (Module.finrank K M))

/-- The line `w / v l + s v / v l` of `linePoly`: its constant and linear coefficients. -/
noncomputable abbrev lineα :
    Fin (Module.finrank K M) → Localization.Away (chartUnit B C hM p a l) :=
  fun j ↦ algebraMap _ _ (wVec C hM p l j) * invVl B C hM p a l

noncomputable abbrev lineβ :
    Fin (Module.finrank K M) → Localization.Away (chartUnit B C hM p a l) :=
  fun j ↦ algebraMap _ _ (crossVec C hM p a j) * invVl B C hM p a l

private theorem linePoly_eq_line : linePoly B C hM p a l =
    Polynomial.C (aeval (lineα B C hM p a l) B.eqn) +
      Polynomial.C (B.polarCoord (lineα B C hM p a l) (lineβ B C hM p a l)) * Polynomial.X +
      Polynomial.C (aeval (lineβ B C hM p a l) B.eqn) * Polynomial.X ^ 2 := by
  unfold linePoly lineVec
  exact B.aeval_line _ _

private theorem _root_.Polynomial.coeff_quadratic {T : Type*} [CommRing T] (x₀ x₁ x₂ : T) :
    (Polynomial.C x₀ + Polynomial.C x₁ * Polynomial.X + Polynomial.C x₂ * Polynomial.X ^ 2).coeff 0
      = x₀ ∧
    (Polynomial.C x₀ + Polynomial.C x₁ * Polynomial.X + Polynomial.C x₂ * Polynomial.X ^ 2).coeff 1
      = x₁ ∧
    (Polynomial.C x₀ + Polynomial.C x₁ * Polynomial.X + Polynomial.C x₂ * Polynomial.X ^ 2).coeff 2
      = x₂ := by
  simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- The discriminant of `lineQuadratic` is a unit multiple of that of `linePoly`. -/
theorem disc_lineQuadratic_eq : ∃ u : Localization.Away (chartUnit B C hM p a l), IsUnit u ∧
    (lineQuadratic B C hM p a l).coeff 1 ^ 2 - 4 * (lineQuadratic B C hM p a l).coeff 0 =
      u ^ 2 * (B.polarCoord (lineα B C hM p a l) (lineβ B C hM p a l) ^ 2 -
        4 * aeval (lineα B C hM p a l) B.eqn * aeval (lineβ B C hM p a l) B.eqn) := by
  set u : Localization.Away (chartUnit B C hM p a l) :=
    ↑(isUnit_coeff_linePoly_two B C hM p a l).unit⁻¹
  have hc (n : ℕ) : (linePoly B C hM p a l).coeff n =
      (Polynomial.C (aeval (lineα B C hM p a l) B.eqn) +
        Polynomial.C (B.polarCoord (lineα B C hM p a l) (lineβ B C hM p a l)) * Polynomial.X +
        Polynomial.C (aeval (lineβ B C hM p a l) B.eqn) * Polynomial.X ^ 2).coeff n := by
    rw [linePoly_eq_line]
  have hu : u * aeval (lineβ B C hM p a l) B.eqn = 1 := by
    have h2 : aeval (lineβ B C hM p a l) B.eqn = (linePoly B C hM p a l).coeff 2 := by
      rw [hc, (Polynomial.coeff_quadratic _ _ _).2.2]
    rw [h2]
    exact IsUnit.val_inv_mul _
  have h0 : (lineQuadratic B C hM p a l).coeff 0 = u * aeval (lineα B C hM p a l) B.eqn := by
    rw [lineQuadratic, Polynomial.coeff_C_mul, hc 0, (Polynomial.coeff_quadratic _ _ _).1]
  have h1 : (lineQuadratic B C hM p a l).coeff 1 =
      u * B.polarCoord (lineα B C hM p a l) (lineβ B C hM p a l) := by
    rw [lineQuadratic, Polynomial.coeff_C_mul, hc 1, (Polynomial.coeff_quadratic _ _ _).2.1]
  refine ⟨u, Units.isUnit _, ?_⟩
  rw [h0, h1]
  linear_combination (4 * u * aeval (lineα B C hM p a l) B.eqn) * hu

/-- (Residue field computation) Let `x` and `Y` be as in `exists_branch_data`, and let `φ` be a
map from the local model over `D(chartUnit)` of the chart `D₊(x k)` to a field, under which the
coordinates are `x / x k`. Then `B` restricted to the line has vanishing discriminant. -/
private theorem disc_line_eq_zero {L : Type*} [Field L] [Algebra K L] (hPB : B.polarMatrix.det ≠ 0)
    (x Y : Fin (Module.finrank K M) → K) (hY0 : Y ≠ 0) (hYB : aeval Y B.eqn = 0)
    (hxY : x ᵥ* LinearMap.BilinForm.toMatrix (Module.finBasis K M) C = Y ᵥ* B.polarMatrix)
    (k : Fin (Module.finrank K M)) (hxk : x k ≠ 0)
    (φ : Localization.Away (chartUnit B C hM (X k) a l) →ₐ[K] L)
    (hψ : ∀ f, φ (algebraMap (Q0(K, M).chartRing (X k)) _ (Ideal.Quotient.mk _ f)) =
      algebraMap K L (eval ((x k)⁻¹ • x) f)) :
    B.polarCoord (φ ∘ lineα B C hM (X k) a l) (φ ∘ lineβ B C hM (X k) a l) ^ 2 -
      4 * aeval (φ ∘ lineα B C hM (X k) a l) B.eqn * aeval (φ ∘ lineβ B C hM (X k) a l) B.eqn =
        0 := by
  let ψ : Q0(K, M).chartRing (X k) →ₐ[K] L :=
    φ.comp (IsScalarTower.toAlgHom K (Q0(K, M).chartRing (X k)) _)
  replace hψ (f : MvPolynomial (Fin (Module.finrank K M)) K) :
      ψ (Ideal.Quotient.mk _ f) = algebraMap K L (eval ((x k)⁻¹ • x) f) := hψ f
  -- The data in the residue field.
  set ι' := φ (invVl B C hM (X k) a l)
  have hι' : ι' ≠ 0 := ((isUnit_crossVec_l B C hM (X k) a l).unit⁻¹.isUnit.map φ).ne_zero
  set wb : Fin (Module.finrank K M) → L := fun j ↦ ψ (wVec C hM (X k) l j)
  set vb : Fin (Module.finrank K M) → L := fun j ↦ ψ (crossVec C hM (X k) a j)
  set cb : Fin (Module.finrank K M) → L := fun j ↦ ψ (cVec C (X k) j)
  set Yb : Fin (Module.finrank K M) → L := algebraMap K L ∘ Y
  have hα : φ ∘ lineα B C hM (X k) a l = ι' • wb := by
    funext j
    change φ (_ * _) = ι' * _
    rw [map_mul, mul_comm]
    rfl
  have hβ : φ ∘ lineβ B C hM (X k) a l = ι' • vb := by
    funext j
    change φ (_ * _) = ι' * _
    rw [map_mul, mul_comm]
    rfl
  have hc (j) : algebraMap K L (x k) * cb j = algebraMap K L ((Y ᵥ* B.polarMatrix) j) := by
    simp only [cb, cVec, hψ, eval_linForm, ← hxY, ← map_mul]
    congr 1
    simp only [vecMul, dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  have hpolY (z : Fin (Module.finrank K M) → L) :
      B.polarCoord Yb z = algebraMap K L (x k) * ∑ j, cb j * z j := by
    rw [B.polarCoord_algebraMap_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hc]
  have hcw : ∑ j, cb j * wb j = 0 := by
    simp only [cb, wb, ← map_mul, ← map_sum, sum_c_wVec, map_zero]
  have hcv : ∑ j, cb j * vb j = 0 := by
    simp only [cb, vb, ← map_mul, ← map_sum, sum_c_crossVec, map_zero]
  have hxk' : algebraMap K L (x k) ≠ 0 := (map_ne_zero _).mpr hxk
  have hYB' : aeval Yb B.eqn = 0 := by
    rw [MvPolynomial.aeval_algebraMap_comp,
      show eval Y B.eqn = 0 by simpa [coe_aeval_eq_eval] using hYB, map_zero]
  have hYc : ∑ j, cb j * Yb j = 0 := by
    have h2 : B.polarCoord Yb Yb = 0 := by rw [B.polarCoord_self, hYB', mul_zero]
    rw [hpolY] at h2
    exact mul_right_injective₀ hxk' (h2.trans (mul_zero _).symm)
  -- Some coordinate of `c` is nonzero.
  obtain ⟨j₀, hj₀⟩ : ∃ j, cb j ≠ 0 := by
    by_contra! h
    have : Y ᵥ* B.polarMatrix = 0 := funext fun j ↦ (algebraMap K L).injective (by
      rw [← hc, h j, mul_zero, Pi.zero_apply, map_zero])
    exact hPB (exists_vecMul_eq_zero_iff.mp ⟨Y, hY0, this⟩)
  -- Coordinates on `Fin 3`.
  set e := finCongr hM
  set c3 : Fin 3 → L := fun b ↦ cb (e.symm b)
  set a3 : Fin 3 → L := fun b ↦ algebraMap K L (a (e.symm b))
  set Y3 : Fin 3 → L := fun b ↦ Yb (e.symm b)
  have hw3 (j) : wb j = (c3 ⨯₃ Pi.single (e l) 1) (e j) := by
    change ψ.toRingHom (((fun b ↦ cVec C (X k) (e.symm b)) ⨯₃ Pi.single (e l) 1) (e j)) = _
    rw [map_crossProduct, map_comp_single]
    rfl
  have hv3 (j) : vb j = (a3 ⨯₃ c3) (e j) := by
    change ψ.toRingHom (((fun b ↦ algebraMap K _ (a (e.symm b))) ⨯₃
      (fun b ↦ cVec C (X k) (e.symm b))) (e j)) = _
    rw [map_crossProduct]
    have h₁ : (⇑ψ.toRingHom ∘ fun b ↦ algebraMap K (Q0(K, M).chartRing (X k)) (a (e.symm b))) =
        a3 := funext fun b ↦ ψ.commutes _
    rw [h₁]
    rfl
  have hvl : (a3 ⨯₃ c3) (e l) ≠ 0 := by
    rw [← hv3]
    exact ((isUnit_crossVec_l B C hM (X k) a l).map φ).ne_zero
  set m := e j₀
  have hm : c3 m ≠ 0 := by simpa [c3, m] using hj₀
  have hY3c : Y3 ⬝ᵥ c3 = 0 := by
    rw [dotProduct_comm, dotProduct, ← hYc]
    exact Equiv.sum_comp e.symm (fun j ↦ cb j * Yb j)
  have frame := cross_frame Y3 (c3 ⨯₃ Pi.single (e l) 1) (a3 ⨯₃ c3) (Pi.single m 1)
  rw [dotProduct_comm, dotProduct_cross_line, single_dotProduct, one_mul,
    dotProduct_cross_line, hY3c, mul_zero, zero_smul, add_zero] at frame
  set D := -(a3 ⨯₃ c3) (e l) * c3 m
  have hD0 : D ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hvl) hm
  set s₁ := Y3 ⬝ᵥ (a3 ⨯₃ c3) ⨯₃ Pi.single m 1
  set s₂ := Y3 ⬝ᵥ Pi.single m 1 ⨯₃ (c3 ⨯₃ Pi.single (e l) 1)
  have hrel (j) : D * Yb j = s₁ * wb j + s₂ * vb j := by
    rw [hw3, hv3]
    have := congrFun frame (e j)
    simpa [Y3] using this
  -- `D Y = s₁ w + s₂ v` is orthogonal to the line.
  rw [hα, hβ]
  have hU : (s₁ * ι'⁻¹) • (ι' • wb) + (s₂ * ι'⁻¹) • (ι' • vb) = D • Yb := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hrel, mul_assoc, inv_mul_cancel_left₀ hι', mul_assoc, inv_mul_cancel_left₀ hι']
  refine B.disc_eq_zero_of_radical _ _ (s₁ * ι'⁻¹) (s₂ * ι'⁻¹) ?_ ?_ ?_
  · by_contra! h
    rw [h.1, h.2, zero_smul, zero_smul, add_zero] at hU
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hY0
    have := congrFun hU j
    rw [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (map_ne_zero (algebraMap K L)).mpr hj
      (mul_right_injective₀ hD0 (this.symm.trans (mul_zero D).symm))
  · rw [hU, B.polarCoord_smul_left, B.polarCoord_smul_right, hpolY, hcw, mul_zero, mul_zero,
      mul_zero]
  · rw [hU, B.polarCoord_smul_left, B.polarCoord_smul_right, hpolY, hcv, mul_zero, mul_zero,
      mul_zero]

/-- **The discriminant vanishes at the branch point.** Let `x` and `Y` be as in
`exists_branch_data`, and let `𝔮` be a prime of the local model over `D(chartUnit)` of the chart
`D₊(x k)` at which the coordinates are `x / x k`. Then the discriminant of `lineQuadratic`
lies in `𝔮`. -/
private theorem disc_lineQuadratic_mem [NeZero (2 : K)] (hB : B.Nondegenerate)
    (x Y : Fin (Module.finrank K M) → K) (hY0 : Y ≠ 0) (hYB : aeval Y B.eqn = 0)
    (hxY : x ᵥ* LinearMap.BilinForm.toMatrix (Module.finBasis K M) C = Y ᵥ* B.polarMatrix)
    (k : Fin (Module.finrank K M)) (hxk : x k ≠ 0)
    (𝔮 : Ideal (Localization.Away (chartUnit B C hM (X k) a l))) [𝔮.IsPrime]
    (h𝔮 : ∀ i, algebraMap (Q0(K, M).chartRing (X k))
      (Localization.Away (chartUnit B C hM (X k) a l))
      (Ideal.Quotient.mk _ (MvPolynomial.C (x k) * X i - MvPolynomial.C (x i) * X k)) ∈ 𝔮) :
    (lineQuadratic B C hM (X k) a l).coeff 1 ^ 2 - 4 * (lineQuadratic B C hM (X k) a l).coeff 0 ∈
      𝔮 := by
  have hPB : B.polarMatrix.det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis K M)).mp hB.polarBilin
  let φ := IsScalarTower.toAlgHom K (Localization.Away (chartUnit B C hM (X k) a l))
    𝔮.ResidueField
  have hψ (f : MvPolynomial (Fin (Module.finrank K M)) K) :
      (φ.comp (IsScalarTower.toAlgHom K (Q0(K, M).chartRing (X k)) _)) (Ideal.Quotient.mk _ f) =
        algebraMap K _ (eval ((x k)⁻¹ • x) f) :=
    algHom_mk_eq_eval k x hxk _ (fun i ↦ Ideal.algebraMap_residueField_eq_zero.mpr (h𝔮 i)) f
  obtain ⟨u, -, hu⟩ := disc_lineQuadratic_eq B C hM (X k) a l
  rw [hu]
  refine 𝔮.mul_mem_left _ (Ideal.algebraMap_residueField_eq_zero.mp ?_)
  have haeval (α : Fin (Module.finrank K M) → Localization.Away (chartUnit B C hM (X k) a l)) :
      φ (aeval α B.eqn) = aeval (φ ∘ α) B.eqn := congr($(MvPolynomial.comp_aeval α φ) B.eqn)
  change φ _ = 0
  rw [map_sub, map_mul, map_mul, map_pow, B.map_polarCoord, haeval, haeval, map_ofNat]
  exact disc_line_eq_zero B C hM a l hPB x Y hY0 hYB hxY k hxk φ hψ

end Disc

/-! ### The fibre over the branch point -/

section Fibre

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open Matrix

/-- Over the image `y` in `ℙ²` of the branch point `x`, the fibre of `S 0 B C → ℙ²` has a single
point. The point `y` is described by the linear forms vanishing at it. -/
private theorem eq_of_sToA_zero_eq (hM : Module.finrank K M = 3)
    [NeZero (2 : K)] (hB : B.Nondegenerate) (hC : C.Nondegenerate)
    (x Y : Fin (Module.finrank K M) → K) (hY0 : Y ≠ 0) (hYB : aeval Y B.eqn = 0)
    (hxY : x ᵥ* LinearMap.BilinForm.toMatrix (Module.finBasis K M) C = Y ᵥ* B.polarMatrix)
    (k : Fin (Module.finrank K M)) (hxk : x k ≠ 0) (y : Q0(K, M).scheme)
    (hy : ∀ q : MvPolynomial (Fin (Module.finrank K M)) K, q.IsHomogeneous 1 →
      (y ∈ Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ q) ↔ eval x q ≠ 0))
    (w₁ w₂ : S 0 B C) (h₁ : sToA 0 B C w₁ = y) (h₂ : sToA 0 B C w₂ = y) : w₁ = w₂ := by
  have hyk : y ∈ Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ (X k)) :=
    (hy _ (isHomogeneous_X K k)).mpr (by simpa using hxk)
  let y' : (Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ (X k))).toScheme := ⟨y, hyk⟩
  set P := (Q0(K, M).chartIsoSpec (X k) (isHomogeneous_X K k)).hom y'
  have hP (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)
      (hq0 : eval x q = 0) : Ideal.Quotient.mk _ q ∈ P.asIdeal := by
    by_contra h
    exact (hy q hq).mp ((Q0(K, M).mem_basicOpen_iff_chartIsoSpec (X k) _ q hq y').mpr h) hq0
  obtain ⟨a, l, hg⟩ := exists_chartUnit_of_mem B C hM hB hC k y'
  set g := chartUnit B C hM (X k) a l
  have hymem : y ∈ (chartAwayι (X k) (isHomogeneous_X K k) g).opensRange :=
    mem_chartAwayι_of k g y' hg
  have : Nontrivial (Localization.Away g) := nontrivial_of_mem_opensRange hymem
  have hcont := sToA_preimage_le_W B C hM (X k) (isHomogeneous_X K k) a g (Dvd.intro _ rfl)
  let e := RingEquiv.ofRingHom (sAwayToModel B C hM (X k) a l) (modelToSChart B C hM (X k) a l)
    (sAwayToModel_modelToSChart B C hM (X k) a l) (modelToSChart_sAwayToModel B C hM (X k) a l)
  obtain ⟨E, hE⟩ := localModel_of_chart' B C (X k) (isHomogeneous_X K k) (linOfVec a)
    (linOfVec_isHomogeneous a) g hcont (lineQuadratic B C hM (X k) a l) e
    (sAwayToModel_comp_kappa B C hM (X k) a l)
  have hw₁ : sToA 0 B C w₁ ∈ (chartAwayι (X k) (isHomogeneous_X K k) g).opensRange :=
    h₁ ▸ hymem
  refine eq_of_arrowIso (sToA 0 B C) _ _ E hw₁ (h₂.trans h₁.symm) fun z₁ z₂ hz₁ hz₂ ↦ ?_
  set t : Spec ↧(Localization.Away g) := E.hom.right ⟨sToA 0 B C w₁, hw₁⟩
  have := t.isPrime
  have := z₁.isPrime
  have := z₂.isPrime
  -- The point `t` of `Spec (K[x]/(x k - 1))_g` lies over `P`.
  have ht : chartAwayι (X k) (isHomogeneous_X K k) g t = y := by
    have := congr($(hE).base ⟨sToA 0 B C w₁, hw₁⟩)
    exact this.trans h₁
  have htP : Spec.map (CommRingCat.ofHom (algebraMap (Q0(K, M).chartRing (X k))
      (Localization.Away g))) t = P := by
    have h : (Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ (X k))).ι
        ((Q0(K, M).chartIsoSpec (X k) (isHomogeneous_X K k)).inv (Spec.map (CommRingCat.ofHom
          (algebraMap _ (Localization.Away g))) t)) =
        (Proj.basicOpen Q0(K, M).grading (Ideal.Quotient.mk _ (X k))).ι y' := ht
    have h' := (Proj.basicOpen Q0(K, M).grading _).ι.isOpenEmbedding.injective h
    rw [← Scheme.inv_hom_apply (Q0(K, M).chartIsoSpec (X k) (isHomogeneous_X K k))
      (Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away g))) t), h']
  -- The discriminant lies in `t`.
  have hdisc := disc_lineQuadratic_mem B C hM a l hB x Y hY0 hYB hxY k hxk t.asIdeal fun i ↦ by
    rw [← Ideal.mem_comap]
    change _ ∈ (Spec.map (CommRingCat.ofHom
      (algebraMap (Q0(K, M).chartRing (X k)) (Localization.Away g))) t).asIdeal
    rw [htP]
    refine hP _ ?_ (by simp; ring)
    exact (by simpa using (isHomogeneous_C _ (x k)).mul (isHomogeneous_X K i) :
      IsHomogeneous (MvPolynomial.C (x k) * X i) 1).sub
      (by simpa using (isHomogeneous_C _ (x i)).mul (isHomogeneous_X K k))
  have h2 : IsUnit (2 : Localization.Away g) := by
    have := (NeZero.ne (2 : K)).isUnit.map (algebraMap K (Localization.Away g))
    rwa [map_ofNat] at this
  apply PrimeSpectrum.ext
  refine AdjoinRoot.eq_of_comap_eq_of_disc_mem h2 (monic_lineQuadratic B C hM (X k) a l)
    (natDegree_lineQuadratic B C hM (X k) a l) hdisc z₁.asIdeal z₂.asIdeal ?_ ?_
  · exact congrArg PrimeSpectrum.asIdeal hz₁
  · exact congrArg PrimeSpectrum.asIdeal hz₂

/-- **Over an algebraically closed field, some fibre of `S → A` has a single point:** over a
point of `A` whose polar line `C(x, ·) = 0` is tangent to `B`. -/
theorem exists_subsingleton_fibre_sToA [IsAlgClosed K]
    (hM : Module.finrank K M = 3) [NeZero (2 : K)] (hB : B.Nondegenerate) (hC : C.Nondegenerate) :
    ∃ a : A.scheme, ∀ z₁ z₂ : S A B C, sToA A B C z₁ = a → sToA A B C z₂ = a → z₁ = z₂ := by
  obtain ⟨x, Y, hx0, hY0, hxA, hYB, hxY⟩ := exists_branch_data A B C hM hB hC
  obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx0
  refine ⟨A.chartPoint k x hxk hxA, fun z₁ z₂ h₁ h₂ ↦ ?_⟩
  have : IsClosedImmersion (sToFstZero A B C) :=
    MorphismProperty.of_isPullback (isPullback_sToA A B C).flip inferInstance
  apply (sToFstZero A B C).isClosedEmbedding.injective
  have hz (z : S A B C) (hz : sToA A B C z = A.chartPoint k x hxk hxA) :
      sToA 0 B C (sToFstZero A B C z) = A.toZero (A.chartPoint k x hxk hxA) := by
    rw [← Scheme.Hom.comp_apply, (isPullback_sToA A B C).w, Scheme.Hom.comp_apply, hz]
  refine eq_of_sToA_zero_eq B C hM hB hC x Y hY0 hYB hxY k hxk _ (fun q hq ↦ ?_) _ _
    (hz z₁ h₁) (hz z₂ h₂)
  rw [← Scheme.Hom.mem_preimage, A.toZero_preimage_basicOpen_mk,
    A.chartPoint_mem_basicOpen_iff k x hxk hxA q hq]

end Fibre

end Poncelet
