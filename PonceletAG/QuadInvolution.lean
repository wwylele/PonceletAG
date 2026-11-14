module

public import Mathlib

/-! # The standard involution of a rank-2 algebra

For a commutative `R`-algebra `T` that is free of rank 2, `x ↦ Tr(x) - x` is an `R`-algebra
involution of `T` (`Algebra.quadInvolution`). Under left multiplication `T → Mat₂(R)` it is the
adjugate, which is multiplicative and involutive on `2 × 2` matrices. It commutes with
localization (`Algebra.quadInvolution_localization`), and is not the identity when `2` is
invertible (`Algebra.quadInvolution_ne_id`). -/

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

end Algebra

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
