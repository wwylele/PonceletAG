module

public import Mathlib

/-! # The standard involution of a rank-2 algebra

For a commutative `R`-algebra `T` that is free of rank 2, `x ↦ Tr(x) - x` is an `R`-algebra
involution of `T` (`Algebra.quadInvolution`). Under left multiplication `T → Mat₂(R)` it is the
adjugate, which is multiplicative and involutive on `2 × 2` matrices.

For `T = R[s]/(f)` with `f` monic of degree 2, it swaps the two roots:
`s ↦ -f.coeff 1 - s` (`AdjoinRoot.quadInvolution_root`). -/

@[expose] public section

open Matrix Polynomial

namespace Matrix

variable {R : Type*} [CommRing R]

/-- For `2 × 2` matrices, the adjugate is `tr M • 1 - M`. -/
theorem adjugate_fin_two_eq_trace_smul_sub (M : Matrix (Fin 2) (Fin 2) R) :
    M.adjugate = M.trace • 1 - M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two]

/-- Cayley–Hamilton for `2 × 2` matrices. -/
theorem mul_self_sub_trace_smul_add_det_smul (M : Matrix (Fin 2) (Fin 2) R) :
    M * M - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) R) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Matrix

namespace Algebra

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] [Module.Free R T]
  [Module.Finite R T] (h : Module.finrank R T = 2)

omit [Module.Free R T] [Module.Finite R T] in
include h in
/-- A rank-2 algebra lives over a nontrivial ring. -/
theorem nontrivial_of_finrank_eq_two : Nontrivial R := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Module.finrank_subsingleton] at h
    exact absurd h (by norm_num)
  · exact hR

/-- Under left multiplication, `Tr(x) - x` is the adjugate of `x`. -/
theorem leftMulMatrix_trace_sub [Nontrivial R] (x : T) :
    leftMulMatrix (Module.finBasisOfFinrankEq R T h) (algebraMap R T (trace R T x) - x) =
      (leftMulMatrix (Module.finBasisOfFinrankEq R T h) x).adjugate := by
  rw [map_sub, AlgHom.commutes, adjugate_fin_two_eq_trace_smul_sub,
    trace_eq_matrix_trace (Module.finBasisOfFinrankEq R T h), Algebra.algebraMap_eq_smul_one]

/-- The standard involution `x ↦ Tr(x) - x` of a rank-2 algebra. -/
noncomputable def quadInvolution : T →ₐ[R] T where
  toFun x := algebraMap R T (trace R T x) - x
  map_one' := by
    have := nontrivial_of_finrank_eq_two h
    exact leftMulMatrix_injective (Module.finBasisOfFinrankEq R T h) (by
      rw [leftMulMatrix_trace_sub h, map_one, adjugate_one])
  map_mul' x y := by
    have := nontrivial_of_finrank_eq_two h
    exact leftMulMatrix_injective (Module.finBasisOfFinrankEq R T h) (by
      rw [leftMulMatrix_trace_sub h, map_mul, adjugate_mul_distrib, ← leftMulMatrix_trace_sub h,
        ← leftMulMatrix_trace_sub h, ← map_mul, mul_comm])
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add]
    abel
  commutes' r := by
    have := nontrivial_of_finrank_eq_two h
    simp only [trace_algebraMap, h, nsmul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]
    rw [two_mul, add_sub_cancel_right]

theorem quadInvolution_apply (x : T) :
    quadInvolution h x = algebraMap R T (trace R T x) - x := rfl

@[simp]
theorem quadInvolution_quadInvolution (x : T) : quadInvolution h (quadInvolution h x) = x := by
  have := nontrivial_of_finrank_eq_two h
  simp only [quadInvolution_apply, map_sub, trace_algebraMap, h, nsmul_eq_mul, Nat.cast_ofNat]
  rw [map_mul, map_ofNat, two_mul]
  abel

include h in
/-- `x` satisfies `x² - Tr(x) x + n = 0` for some `n : R`. -/
theorem exists_mul_self_sub_trace_mul (x : T) :
    ∃ n : R, x * x - algebraMap R T (trace R T x) * x + algebraMap R T n = 0 := by
  have := nontrivial_of_finrank_eq_two h
  set b := Module.finBasisOfFinrankEq R T h
  refine ⟨(leftMulMatrix b x).det, leftMulMatrix_injective b ?_⟩
  rw [map_add, map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, map_zero,
    trace_eq_matrix_trace b, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  exact mul_self_sub_trace_smul_add_det_smul _

include h in
/-- If `2` is invertible, the standard involution of a rank-2 algebra is not the identity:
otherwise `x = Tr(x) / 2` for every `x`, and the algebra would have rank at most one. -/
theorem quadInvolution_ne_id (h2 : IsUnit (2 : R)) : quadInvolution h ≠ AlgHom.id R T := by
  intro heq
  have := nontrivial_of_finrank_eq_two h
  have hspan : Submodule.span R {(1 : T)} = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hx := congr($heq x)
    rw [quadInvolution_apply, AlgHom.id_apply, sub_eq_iff_eq_add] at hx
    refine Submodule.mem_span_singleton.mpr ⟨↑h2.unit⁻¹ * trace R T x, ?_⟩
    rw [Algebra.smul_def, mul_one, map_mul, hx, ← two_mul, ← mul_assoc,
      ← map_ofNat (algebraMap R T), ← map_mul, IsUnit.val_inv_mul, map_one, one_mul]
  have := finrank_span_le_card (R := R) ({1} : Set T)
  rw [hspan, finrank_top, h, Set.toFinset_singleton, Finset.card_singleton] at this
  omega

/-- The standard involution commutes with algebra isomorphisms. -/
theorem quadInvolution_algEquiv {T' : Type*} [CommRing T'] [Algebra R T'] [Module.Free R T']
    [Module.Finite R T'] (h' : Module.finrank R T' = 2) (e : T ≃ₐ[R] T') (x : T) :
    quadInvolution h' (e x) = e (quadInvolution h x) := by
  rw [quadInvolution_apply, quadInvolution_apply, trace_eq_of_algEquiv, map_sub, e.commutes]

end Algebra

section Transport

/-- Freeness transports along compatible ring isomorphisms. -/
theorem Module.Free.of_equiv_equiv {A₁ B₁ A₂ B₂ : Type*} [CommRing A₁] [CommRing B₁]
    [CommRing A₂] [CommRing B₂] [Algebra A₁ B₁] [Algebra A₂ B₂] (e₁ : A₁ ≃+* A₂)
    (e₂ : B₁ ≃+* B₂)
    (he : RingHom.comp (algebraMap A₂ B₂) ↑e₁ = RingHom.comp ↑e₂ (algebraMap A₁ B₁))
    [Module.Free A₁ B₁] : Module.Free A₂ B₂ := by
  let := ((algebraMap A₁ B₁).comp e₁.symm.toRingHom).toAlgebra
  let b := (Module.Free.chooseBasis A₁ B₁).mapCoeffs e₁ (fun c x ↦ by
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra])
  have : Module.Free A₂ B₁ := .of_basis b
  let e : B₁ ≃ₐ[A₂] B₂ :=
    { e₂ with
      commutes' := fun r ↦ by
        simpa [RingHom.algebraMap_toAlgebra] using congr($he.symm (e₁.symm r)) }
  exact .of_equiv e.toLinearEquiv

/-- Being free of rank 2 transports along compatible ring isomorphisms. -/
theorem Algebra.free_finite_finrank_of_equiv_equiv {A₁ B₁ A₂ B₂ : Type*} [CommRing A₁]
    [CommRing B₁] [CommRing A₂] [CommRing B₂] [Algebra A₁ B₁] [Algebra A₂ B₂] (e₁ : A₁ ≃+* A₂)
    (e₂ : B₁ ≃+* B₂)
    (he : RingHom.comp (algebraMap A₂ B₂) ↑e₁ = RingHom.comp ↑e₂ (algebraMap A₁ B₁))
    [Module.Free A₁ B₁] [Module.Finite A₁ B₁] (h : Module.finrank A₁ B₁ = 2) :
    Module.Free A₂ B₂ ∧ Module.Finite A₂ B₂ ∧ Module.finrank A₂ B₂ = 2 :=
  ⟨.of_equiv_equiv e₁ e₂ he, .of_equiv_equiv e₁ e₂ he,
    (Algebra.finrank_eq_of_equiv_equiv e₁ e₂ he).symm.trans h⟩

end Transport

section Localization

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.Free R S] [Module.Finite R S] (h : Module.finrank R S = 2)
  {Rₘ Sₘ : Type*} [CommRing Rₘ] [Algebra R Rₘ] [CommRing Sₘ] [Algebra S Sₘ]
  (M : Submonoid R) [IsLocalization M Rₘ] [IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ]
  [Algebra Rₘ Sₘ] [Algebra R Sₘ] [IsScalarTower R Rₘ Sₘ] [IsScalarTower R S Sₘ]
  [Module.Free Rₘ Sₘ] [Module.Finite Rₘ Sₘ] (h' : Module.finrank Rₘ Sₘ = 2)

omit [Module.Free Rₘ Sₘ] [Module.Finite Rₘ Sₘ] in
include h M in
/-- A localization of a free rank-2 algebra is free of rank 2. -/
theorem Algebra.free_finite_finrank_localization [Nontrivial Rₘ] :
    Module.Free Rₘ Sₘ ∧ Module.Finite Rₘ Sₘ ∧ Module.finrank Rₘ Sₘ = 2 := by
  have := nontrivial_of_finrank_eq_two h
  let b := Module.Free.chooseBasis R S
  let b' := b.localizationLocalization Rₘ M Sₘ
  refine ⟨.of_basis b', .of_basis b', ?_⟩
  rw [Module.finrank_eq_card_basis b', ← Module.finrank_eq_card_basis b, h]

include M in
/-- The standard involution commutes with localization. -/
theorem Algebra.quadInvolution_localization (a : S) :
    quadInvolution h' (algebraMap S Sₘ a) = algebraMap S Sₘ (quadInvolution h a) := by
  rw [quadInvolution_apply, quadInvolution_apply, trace_localization R M, map_sub,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S Sₘ]

end Localization

namespace AdjoinRoot

variable {R : Type*} [CommRing R]

theorem eq_X_sq_add (f : R[X]) (hf : f.Monic) (h2 : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · have : f.coeff 2 = 1 := h2 ▸ hf.coeff_natDegree
    simp [this]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

variable [Nontrivial R] {f : R[X]}

omit [Nontrivial R] in
theorem free_of_monic (hf : f.Monic) : Module.Free R (AdjoinRoot f) :=
  .of_basis (powerBasis' hf).basis

omit [Nontrivial R] in
theorem finite_of_monic (hf : f.Monic) : Module.Finite R (AdjoinRoot f) :=
  .of_basis (powerBasis' hf).basis

theorem finrank_of_monic (hf : f.Monic) :
    haveI := free_of_monic hf
    Module.finrank R (AdjoinRoot f) = f.natDegree := by
  have := free_of_monic hf
  rw [Module.finrank_eq_card_basis (powerBasis' hf).basis, Fintype.card_fin, powerBasis'_dim]

/-- For `f` monic of degree 2, the trace of the root is `-f.coeff 1`. -/
theorem trace_root [Module.Free R (AdjoinRoot f)] [Module.Finite R (AdjoinRoot f)]
    (hf : f.Monic) (h2 : f.natDegree = 2) (h : Module.finrank R (AdjoinRoot f) = 2) :
    Algebra.trace R (AdjoinRoot f) (root f) = -f.coeff 1 := by
  obtain ⟨n, hn⟩ := Algebra.exists_mul_self_sub_trace_mul h (root f)
  have hroot : root f ^ 2 + algebraMap R _ (f.coeff 1) * root f + algebraMap R _ (f.coeff 0) =
      0 := by
    have key : ∀ p : R[X], p = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) →
        p.eval₂ (of f) (root f) =
          root f ^ 2 + algebraMap R _ (f.coeff 1) * root f + algebraMap R _ (f.coeff 0) := by
      rintro p rfl
      simp [algebraMap_eq]
    exact (key f (eq_X_sq_add f hf h2)).symm.trans (eval₂_root f)
  set t := Algebra.trace R (AdjoinRoot f) (root f)
  have hmk : mk f (C (t + f.coeff 1) * X + C (f.coeff 0 - n)) = 0 := by
    simp only [map_add, map_mul, mk_C, mk_X, map_sub, ← algebraMap_eq]
    linear_combination hroot - hn
  rw [mk_eq_zero] at hmk
  have hdeg : degree (C (t + f.coeff 1) * X + C (f.coeff 0 - n)) < degree f := by
    rw [degree_eq_natDegree hf.ne_zero, h2]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  have hz : C (t + f.coeff 1) * X + C (f.coeff 0 - n) = 0 := by
    rw [← (modByMonic_eq_self_iff hf).mpr hdeg]
    exact (modByMonic_eq_zero_iff_dvd hf).mpr hmk
  have := congrArg (coeff · 1) hz
  simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero, ↓reduceIte, one_ne_zero, add_zero]
    at this
  linear_combination this

/-- For `f` monic of degree 2, the standard involution sends the root to the other root. -/
theorem quadInvolution_root [Module.Free R (AdjoinRoot f)] [Module.Finite R (AdjoinRoot f)]
    (hf : f.Monic) (h2 : f.natDegree = 2) (h : Module.finrank R (AdjoinRoot f) = 2) :
    Algebra.quadInvolution h (root f) = -algebraMap R _ (f.coeff 1) - root f := by
  rw [Algebra.quadInvolution_apply, trace_root hf h2 h, map_neg]

/-- If `2 ≠ 0`, the standard involution of `R[s]/(f)` moves the root. -/
theorem quadInvolution_root_ne [Module.Free R (AdjoinRoot f)] [Module.Finite R (AdjoinRoot f)]
    (hf : f.Monic) (h2 : f.natDegree = 2) (h : Module.finrank R (AdjoinRoot f) = 2)
    (htwo : (2 : R) ≠ 0) : Algebra.quadInvolution h (root f) ≠ root f := by
  intro heq
  rw [quadInvolution_root hf h2 h] at heq
  have hmk : mk f (C (-f.coeff 1) - C 2 * X) = 0 := by
    simp only [map_sub, map_mul, mk_C, mk_X, map_neg, ← algebraMap_eq, map_ofNat]
    linear_combination heq
  rw [mk_eq_zero] at hmk
  have hdeg : degree (C (-f.coeff 1) - C 2 * X) < degree f := by
    rw [degree_eq_natDegree hf.ne_zero, h2]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_C_le.trans_lt (by norm_num)
    · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
  have hz : C (-f.coeff 1) - C 2 * X = 0 := by
    rw [← (modByMonic_eq_self_iff hf).mpr hdeg]
    exact (modByMonic_eq_zero_iff_dvd hf).mpr hmk
  have := congrArg (coeff · 1) hz
  simp only [coeff_sub, coeff_C_mul_X, coeff_C, coeff_zero, one_ne_zero, ↓reduceIte, zero_sub,
    neg_eq_zero] at this
  exact htwo this

end AdjoinRoot
