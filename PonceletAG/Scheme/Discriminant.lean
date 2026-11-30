module

public import PonceletAG.Scheme.Branch

/-! # The discriminant of the local model is the dual conic

Let `c(x) = C(x, ·)` and let `D(x) = c(x)ᵀ adj(P_B) c(x)` (`dualPoly`): `D(x) = 0` says that the
line `C(x, ·) = 0` is tangent to `B`. On the local model `R[s]/(f)` of `S 0 B C → ℙ²` over the chart
`D₊(p)`, the discriminant of `f = lineQuadratic` is `-w² D` for a unit-like `w`
(`disc_lineQuadratic_eq_dualPoly`).

The computation rests on the identity, for a symmetric `3 × 3` matrix `P`,
`(uᵀPv)² - (uᵀPu)(vᵀPv) = -(u × v)ᵀ adj(P) (u × v)` (`Matrix.dotProduct_mulVec_sq_sub`), applied
to the two direction vectors `w = c × e l` and `v = a × c` of the line, whose cross product is
`-(v l) c`. -/

@[expose] public section

open MvPolynomial Matrix
open AlgebraicGeometry CategoryTheory Limits

namespace Poncelet

/-- For a symmetric `3 × 3` matrix `P`: `(uᵀPv)² - (uᵀPu)(vᵀPv) = -(u × v)ᵀ adj(P) (u × v)`. -/
private theorem _root_.Matrix.dotProduct_mulVec_sq_sub {R : Type*} [CommRing R]
    (P : Matrix (Fin 3) (Fin 3) R)
    (hP : Pᵀ = P) (u v : Fin 3 → R) :
    (u ⬝ᵥ P *ᵥ v) ^ 2 - (u ⬝ᵥ P *ᵥ u) * (v ⬝ᵥ P *ᵥ v) =
      -((u ⨯₃ v) ⬝ᵥ P.adjugate *ᵥ (u ⨯₃ v)) := by
  have h10 : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP 0) 1
  have h20 : P 2 0 = P 0 2 := by simpa using congrFun (congrFun hP 0) 2
  have h21 : P 2 1 = P 1 2 := by simpa using congrFun (congrFun hP 1) 2
  rw [Matrix.adjugate_fin_three]
  simp [cross_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10, h20, h21]
  ring

section Dual

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (B : QuadraticForm K M) (C : LinearMap.BilinForm K M) (hM : Module.finrank K M = 3)

open Matrix

/-- The adjugate of the polar matrix of `B`, indexed by `Fin 3`. -/
noncomputable abbrev adjPolar : Matrix (Fin 3) (Fin 3) K :=
  (B.polarMatrix.reindex (finCongr hM) (finCongr hM)).adjugate

/-- The dual conic pulled back along `x ↦ C(x, ·)`: `D(x) = c(x)ᵀ adj(P_B) c(x)`. -/
noncomputable def dualPoly : MvPolynomial (Fin (Module.finrank K M)) K :=
  ∑ b, ∑ b', MvPolynomial.C (adjPolar B hM b b') * C.linForm ((finCongr hM).symm b) *
    C.linForm ((finCongr hM).symm b')

theorem dualPoly_isHomogeneous : (dualPoly B C hM).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun b _ ↦ IsHomogeneous.sum _ _ _ fun b' _ ↦ by
    simpa using ((isHomogeneous_C _ _).mul (C.linForm_isHomogeneous _)).mul
      (C.linForm_isHomogeneous _)

/-- The polar form in coordinates is `αᵀ P β` on `Fin 3`. -/
private theorem _root_.QuadraticForm.polarCoord_eq_dotProduct {T : Type*} [CommRing T] [Algebra K T]
    (Q : QuadraticForm K M) (α β : Fin (Module.finrank K M) → T) :
    Q.polarCoord α β = (α ∘ (finCongr hM).symm) ⬝ᵥ
      ((Q.polarMatrix.reindex (finCongr hM) (finCongr hM)).map (algebraMap K T)) *ᵥ
        (β ∘ (finCongr hM).symm) := by
  rw [QuadraticForm.polarCoord, sum_finCongr hM, dotProduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sum_finCongr hM, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b' _ ↦ by simp [mul_comm, mul_left_comm]

variable (p : MvPolynomial (Fin (Module.finrank K M)) K) (a : Fin (Module.finrank K M) → K)
  (l : Fin (Module.finrank K M))

/-- On the chart, `P(w, v)² - P(w, w) P(v, v) = -(v l)² D`. -/
private theorem polarCoord_wVec_crossVec :
    B.polarCoord (wVec C hM p l) (crossVec C hM p a) ^ 2 -
      B.polarCoord (wVec C hM p l) (wVec C hM p l) *
        B.polarCoord (crossVec C hM p a) (crossVec C hM p a) =
      -(crossVec C hM p a l) ^ 2 * Ideal.Quotient.mk _ (dualPoly B C hM) := by
  set e := finCongr hM
  set T := Q0(K, M).chartRing p
  set c3 : Fin 3 → T := fun b ↦ cVec C p (e.symm b)
  set a3 : Fin 3 → T := fun b ↦ algebraMap K T (a (e.symm b))
  set P3 := (B.polarMatrix.reindex e e).map (algebraMap K T)
  have hw : wVec C hM p l ∘ e.symm = c3 ⨯₃ Pi.single (e l) 1 := by
    funext b; simp [wVec, c3, e]
  have hv : crossVec C hM p a ∘ e.symm = a3 ⨯₃ c3 := by
    funext b; simp only [Function.comp_apply, crossVec, e, Equiv.apply_symm_apply]; rfl
  have hP3 : P3ᵀ = P3 := by
    ext i j
    simp [P3, QuadraticMap.polar_comm]
  have hcross : (c3 ⨯₃ Pi.single (e l) 1) ⨯₃ (a3 ⨯₃ c3) = -((a3 ⨯₃ c3) (e l)) • c3 := by
    ext i
    have := dotProduct_cross_line (Pi.single i 1) a3 c3 (e l)
    simpa [single_dotProduct] using this
  rw [B.polarCoord_eq_dotProduct hM, B.polarCoord_eq_dotProduct hM,
    B.polarCoord_eq_dotProduct hM, hw, hv, Matrix.dotProduct_mulVec_sq_sub _ hP3, hcross]
  have hadj : P3.adjugate = (adjPolar B hM).map (algebraMap K T) :=
    ((algebraMap K T).map_adjugate _).symm
  have hl : crossVec C hM p a l = (a3 ⨯₃ c3) (e l) := by
    rw [← hv]; simp [e]
  rw [hadj, hl]
  simp only [neg_smul, mulVec_neg, mulVec_smul, dotProduct_neg, neg_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, neg_neg]
  have hD : c3 ⬝ᵥ (adjPolar B hM).map (algebraMap K T) *ᵥ c3 =
      Ideal.Quotient.mk _ (dualPoly B C hM) := by
    simp only [dualPoly, map_sum, map_mul, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    simp only [c3, cVec, Matrix.map_apply]
    rw [show (Ideal.Quotient.mk (Ideal.span {Q0(K, M).eqn, p - 1}))
      (MvPolynomial.C (adjPolar B hM b b')) = algebraMap K T (adjPolar B hM b b') from rfl]
    ring
  rw [hD]
  ring

/-- **The discriminant of the local model is `-w² D`.** -/
theorem disc_lineQuadratic_eq_dualPoly :
    ∃ w : Localization.Away (chartUnit B C hM p a l), IsUnit w ∧
      (lineQuadratic B C hM p a l).coeff 1 ^ 2 - 4 * (lineQuadratic B C hM p a l).coeff 0 =
        -w ^ 2 * algebraMap (Q0(K, M).chartRing p) _
          (Ideal.Quotient.mk (Ideal.span {Q0(K, M).eqn, p - 1}) (dualPoly B C hM)) := by
  set R := Localization.Away (chartUnit B C hM p a l)
  set iv := invVl B C hM p a l
  obtain ⟨u, hu1, hu⟩ := disc_lineQuadratic_eq B C hM p a l
  refine ⟨u * iv, hu1.mul (isUnit_crossVec_l B C hM p a l).unit⁻¹.isUnit, ?_⟩
  rw [hu]
  have hα : lineα B C hM p a l = iv • (algebraMap _ R ∘ wVec C hM p l) := by
    funext j; exact mul_comm _ _
  have hβ : lineβ B C hM p a l = iv • (algebraMap _ R ∘ crossVec C hM p a) := by
    funext j; exact mul_comm _ _
  have hiv : iv * algebraMap _ R (crossVec C hM p a l) = 1 :=
    IsUnit.val_inv_mul (isUnit_crossVec_l B C hM p a l)
  let φ := IsScalarTower.toAlgHom K (Q0(K, M).chartRing p) R
  have key := congrArg φ (polarCoord_wVec_crossVec B C hM p a l)
  rw [map_sub φ, map_mul φ, map_pow φ, map_mul φ, map_neg φ,
    map_pow φ] at key
  change algebraMap _ R _ ^ 2 - algebraMap _ R _ * algebraMap _ R _ =
    -algebraMap _ R _ ^ 2 * algebraMap _ R _ at key
  have hφ (x y : Fin (Module.finrank K M) → Q0(K, M).chartRing p) :
      algebraMap _ R (B.polarCoord x y) = B.polarCoord (algebraMap _ R ∘ x) (algebraMap _ R ∘ y) :=
    B.map_polarCoord φ x y
  rw [hφ, hφ, hφ] at key
  have h2α := B.polarCoord_self (lineα B C hM p a l)
  have h2β := B.polarCoord_self (lineβ B C hM p a l)
  rw [hα, B.polarCoord_smul_left, B.polarCoord_smul_right] at h2α
  rw [hβ, B.polarCoord_smul_left, B.polarCoord_smul_right] at h2β
  rw [hα, hβ, B.polarCoord_smul_left, B.polarCoord_smul_right]
  have e₁ : 4 * aeval (iv • (algebraMap _ R ∘ wVec C hM p l)) B.eqn *
      aeval (iv • (algebraMap _ R ∘ crossVec C hM p a)) B.eqn =
      (iv * (iv * B.polarCoord (algebraMap _ R ∘ wVec C hM p l)
        (algebraMap _ R ∘ wVec C hM p l))) *
      (iv * (iv * B.polarCoord (algebraMap _ R ∘ crossVec C hM p a)
        (algebraMap _ R ∘ crossVec C hM p a))) := by
    rw [h2α, h2β]; ring
  rw [e₁]
  linear_combination (u ^ 2 * iv ^ 4) * key -
    (u ^ 2 * iv ^ 2 * algebraMap _ R
      (Ideal.Quotient.mk (Ideal.span {Q0(K, M).eqn, p - 1}) (dualPoly B C hM)) *
      (iv * algebraMap _ R (crossVec C hM p a l) + 1)) * hiv

end Dual

end Poncelet
