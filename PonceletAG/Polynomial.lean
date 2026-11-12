module

public import Mathlib

/-!
# Eliminating a variable from a linear and a quadratic equation

Given `b : MvPolynomial (Fin 2) R` of total degree at most `2` and a linear equation
`c₀ + c₁ t₀ + c₂ t₁ = 0` with `c₁` a unit, eliminating `t₀` gives
`R[t₀, t₁]/(b, c₀ + c₁ t₀ + c₂ t₁) ≃ₐ[R] R[s]/(elimQuadratic)`
(`MvPolynomial.quotientLinearQuadraticEquiv`), where `elimQuadratic` is `b` with `t₀` substituted,
normalized to be monic (assuming its `s²` coefficient is a unit).
-/

@[expose] public section

namespace MvPolynomial

variable {R : Type*} [CommRing R] (b : MvPolynomial (Fin 2) R) (c₀ c₁ c₂ : R) (hc₁ : IsUnit c₁)

/-- The substitution `t₀ ↦ -c₁⁻¹ (c₀ + c₂ s)`, `t₁ ↦ s`, which solves `c₀ + c₁ t₀ + c₂ t₁ = 0`. -/
noncomputable def elimSubst : Fin 2 → Polynomial R :=
  ![Polynomial.C (-(↑hc₁.unit⁻¹ : R)) * (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X),
    Polynomial.X]

/-- `b` with `t₀` eliminated using `c₀ + c₁ t₀ + c₂ t₁ = 0`. -/
noncomputable abbrev elimPoly : Polynomial R := aeval (elimSubst c₀ c₁ c₂ hc₁) b

variable (hlead : IsUnit ((elimPoly b c₀ c₁ c₂ hc₁).coeff 2))

/-- `elimPoly` normalized to be monic. -/
noncomputable def elimQuadratic : Polynomial R :=
  Polynomial.C (↑hlead.unit⁻¹ : R) * elimPoly b c₀ c₁ c₂ hc₁

/-- Substituting polynomials of degree at most `1` into `p` gives degree at most `totalDegree p`. -/
theorem natDegree_aeval_le_of_totalDegree_le {σ S : Type*} [CommRing S] [Algebra R S]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d) (g : σ → Polynomial S)
    (hg : ∀ i, (g i).natDegree ≤ 1) : (aeval g p).natDegree ≤ d := by
  rw [aeval_def, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [Polynomial.algebraMap_apply]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ ↦ (Polynomial.natDegree_pow_le).trans
    (Nat.mul_le_mul_left _ (hg i))).trans ?_
  simp only [mul_one]
  exact (le_totalDegree hm).trans hp

theorem natDegree_elimPoly_le (hb : b.totalDegree ≤ 2) :
    (elimPoly b c₀ c₁ c₂ hc₁).natDegree ≤ 2 := by
  refine natDegree_aeval_le_of_totalDegree_le hb _ fun i ↦ ?_
  fin_cases i
  · change (Polynomial.C _ * (Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X)).natDegree ≤ 1
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  · exact Polynomial.natDegree_X_le

theorem coeff_elimQuadratic_two : (elimQuadratic b c₀ c₁ c₂ hc₁ hlead).coeff 2 = 1 := by
  rw [elimQuadratic, Polynomial.coeff_C_mul, IsUnit.val_inv_mul]

theorem monic_elimQuadratic (hb : b.totalDegree ≤ 2) :
    (elimQuadratic b c₀ c₁ c₂ hc₁ hlead).Monic :=
  Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_elimPoly_le b c₀ c₁ c₂ hc₁ hb))
    (coeff_elimQuadratic_two b c₀ c₁ c₂ hc₁ hlead)

theorem natDegree_elimQuadratic [Nontrivial R] (hb : b.totalDegree ≤ 2) :
    (elimQuadratic b c₀ c₁ c₂ hc₁ hlead).natDegree = 2 :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_elimPoly_le b c₀ c₁ c₂ hc₁ hb))
    (by rw [coeff_elimQuadratic_two]; exact one_ne_zero)

/-- The linear equation `c₀ + c₁ t₀ + c₂ t₁`. -/
noncomputable abbrev linEqn : MvPolynomial (Fin 2) R :=
  MvPolynomial.C c₀ + MvPolynomial.C c₁ * MvPolynomial.X 0 + MvPolynomial.C c₂ * MvPolynomial.X 1

theorem aeval_elimSubst_linEqn : aeval (elimSubst c₀ c₁ c₂ hc₁) (linEqn c₀ c₁ c₂) = 0 := by
  have hv : Polynomial.C c₁ * Polynomial.C (↑hc₁.unit⁻¹ : R) = 1 := by
    rw [← Polynomial.C_mul, hc₁.mul_val_inv, Polynomial.C_1]
  simp only [linEqn, map_add, map_mul, aeval_C, aeval_X, elimSubst, Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.algebraMap_eq, Polynomial.C_neg]
  linear_combination (-(Polynomial.C c₀ + Polynomial.C c₂ * Polynomial.X)) * hv

theorem elimPoly_eq : elimPoly b c₀ c₁ c₂ hc₁ =
    Polynomial.C (hlead.unit : R) * elimQuadratic b c₀ c₁ c₂ hc₁ hlead := by
  rw [elimQuadratic, ← mul_assoc, ← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1, one_mul]

/-- `R[t₀, t₁]/(b, c₀ + c₁ t₀ + c₂ t₁) → R[s]/(elimQuadratic)`. -/
noncomputable def quotToAdjoinRoot :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {b, linEqn c₀ c₁ c₂}) →ₐ[R]
      AdjoinRoot (elimQuadratic b c₀ c₁ c₂ hc₁ hlead) :=
  Ideal.Quotient.liftₐ _ ((AdjoinRoot.mkₐ _).comp (aeval (elimSubst c₀ c₁ c₂ hc₁))) fun a ha ↦ by
    refine (Ideal.span_le (I := RingHom.ker ((AdjoinRoot.mkₐ _).comp
      (aeval (R := R) (elimSubst c₀ c₁ c₂ hc₁))))).mpr ?_ ha
    rintro x (hx | hx) <;> rw [hx, SetLike.mem_coe, RingHom.mem_ker]
    · change AdjoinRoot.mk _ (elimPoly b c₀ c₁ c₂ hc₁) = 0
      rw [elimPoly_eq b c₀ c₁ c₂ hc₁ hlead, map_mul, AdjoinRoot.mk_self, mul_zero]
    · change AdjoinRoot.mk _ (aeval (elimSubst c₀ c₁ c₂ hc₁) (linEqn c₀ c₁ c₂)) = 0
      rw [aeval_elimSubst_linEqn, map_zero]

/-- In the quotient, `t₀ = -c₁⁻¹ (c₀ + c₂ t₁)` and `t₁ = t₁`. -/
theorem aeval_elimSubst_quot (i : Fin 2) :
    Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {b, linEqn c₀ c₁ c₂}) (MvPolynomial.X 1))
      (elimSubst c₀ c₁ c₂ hc₁ i) = Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  match i with
  | 0 =>
    have hlin := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (by simp) : linEqn c₀ c₁ c₂ ∈ Ideal.span {b, linEqn c₀ c₁ c₂})
    rw [linEqn, map_add, map_add, map_mul, map_mul] at hlin
    have hC (c : R) : Ideal.Quotient.mk (Ideal.span {b, linEqn c₀ c₁ c₂}) (MvPolynomial.C c) =
        algebraMap R _ c := rfl
    rw [hC, hC, hC] at hlin
    have hv : algebraMap R (MvPolynomial (Fin 2) R ⧸ Ideal.span {b, linEqn c₀ c₁ c₂})
        (↑hc₁.unit⁻¹ : R) * algebraMap R _ c₁ = 1 := by
      rw [← map_mul, hc₁.val_inv_mul, map_one]
    change Polynomial.aeval _ (Polynomial.C _ * (Polynomial.C c₀ + Polynomial.C c₂ *
      Polynomial.X)) = _
    simp only [map_mul, map_add, Polynomial.aeval_C, Polynomial.aeval_X, map_neg]
    linear_combination (-(algebraMap R _ (↑hc₁.unit⁻¹ : R))) * hlin +
      Ideal.Quotient.mk _ (MvPolynomial.X 0) * hv
  | 1 => exact Polynomial.aeval_X _

theorem aeval_elimQuadratic_quot :
    Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {b, linEqn c₀ c₁ c₂}) (MvPolynomial.X 1))
      (elimQuadratic b c₀ c₁ c₂ hc₁ hlead) = 0 := by
  have h₁ : Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {b, linEqn c₀ c₁ c₂})
      (MvPolynomial.X 1)) (elimPoly b c₀ c₁ c₂ hc₁) = Ideal.Quotient.mk _ b := by
    rw [elimPoly, ← AlgHom.comp_apply, comp_aeval]
    simp_rw [aeval_elimSubst_quot]
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← comp_aeval, AlgHom.comp_apply, aeval_X_left_apply]
  have hb0 : Ideal.Quotient.mk (Ideal.span {b, linEqn c₀ c₁ c₂}) b = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [elimQuadratic, map_mul, h₁, hb0, mul_zero]

/-- `R[s]/(elimQuadratic) → R[t₀, t₁]/(b, c₀ + c₁ t₀ + c₂ t₁)`, `s ↦ t₁`. -/
noncomputable def adjoinRootToQuot :
    AdjoinRoot (elimQuadratic b c₀ c₁ c₂ hc₁ hlead) →ₐ[R]
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {b, linEqn c₀ c₁ c₂}) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (Ideal.Quotient.mk _ (MvPolynomial.X 1))
    (aeval_elimQuadratic_quot b c₀ c₁ c₂ hc₁ hlead)

theorem adjoinRootToQuot_root :
    adjoinRootToQuot b c₀ c₁ c₂ hc₁ hlead (AdjoinRoot.root _) =
      Ideal.Quotient.mk _ (MvPolynomial.X 1) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem adjoinRootToQuot_mk (g : Polynomial R) :
    adjoinRootToQuot b c₀ c₁ c₂ hc₁ hlead (AdjoinRoot.mk _ g) =
      Polynomial.aeval (Ideal.Quotient.mk _ (MvPolynomial.X 1)) g :=
  AdjoinRoot.liftAlgHom_mk _ _ _ _ g

/-- (5) Eliminating `t₀` using `c₀ + c₁ t₀ + c₂ t₁ = 0`, with `c₁` a unit:
`R[t₀, t₁]/(b, c₀ + c₁ t₀ + c₂ t₁) ≃ R[s]/(elimQuadratic)`, with `t₁ ↦ s`. -/
noncomputable def quotientLinearQuadraticEquiv :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {b, linEqn c₀ c₁ c₂}) ≃ₐ[R]
      AdjoinRoot (elimQuadratic b c₀ c₁ c₂ hc₁ hlead) :=
  AlgEquiv.ofAlgHom (quotToAdjoinRoot b c₀ c₁ c₂ hc₁ hlead)
    (adjoinRootToQuot b c₀ c₁ c₂ hc₁ hlead)
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, adjoinRootToQuot_root, AlgHom.id_apply]
      change AdjoinRoot.mk _ (aeval (elimSubst c₀ c₁ c₂ hc₁) (MvPolynomial.X 1)) = _
      rw [aeval_X]
      exact AdjoinRoot.mk_X))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.comp_apply,
        AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
      change adjoinRootToQuot b c₀ c₁ c₂ hc₁ hlead
        (AdjoinRoot.mk _ (aeval (elimSubst c₀ c₁ c₂ hc₁) (MvPolynomial.X i))) = _
      rw [aeval_X, adjoinRootToQuot_mk]
      exact aeval_elimSubst_quot b c₀ c₁ c₂ hc₁ i))

@[simp]
theorem quotientLinearQuadraticEquiv_mk_X (i : Fin 2) :
    quotientLinearQuadraticEquiv b c₀ c₁ c₂ hc₁ hlead (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
      AdjoinRoot.mk _ (elimSubst c₀ c₁ c₂ hc₁ i) := by
  change AdjoinRoot.mk _ (aeval (elimSubst c₀ c₁ c₂ hc₁) (MvPolynomial.X i)) = _
  rw [aeval_X]

@[simp]
theorem quotientLinearQuadraticEquiv_symm_root :
    (quotientLinearQuadraticEquiv b c₀ c₁ c₂ hc₁ hlead).symm (AdjoinRoot.root _) =
      Ideal.Quotient.mk _ (MvPolynomial.X 1) :=
  adjoinRootToQuot_root b c₀ c₁ c₂ hc₁ hlead

end MvPolynomial

/-! ### Auxiliary lemmas on multivariate polynomials -/

theorem MvPolynomial.totalDegree_aeval_le {R S σ τ : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {p : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    (g : σ → MvPolynomial τ S) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (aeval g p).totalDegree ≤ d := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hg i))).trans ?_
  simp only [mul_one]
  exact (le_totalDegree hm).trans hp

/-- A nonzero polynomial of degree at most `2` over a field `κ ⊇ K` with `2 ≠ 0` in `K` does not
vanish at all points with coordinates in `K`. -/
theorem MvPolynomial.exists_eval_algebraMap_ne_zero {K κ σ : Type*} [Field K] [Field κ]
    [Algebra K κ] [NeZero (2 : K)] [Finite σ] (P : MvPolynomial σ κ) (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ 2) : ∃ a : σ → K, eval (algebraMap K κ ∘ a) P ≠ 0 := by
  classical
  by_contra! h
  refine hP (eq_zero_of_eval_zero_at_prod_finset P
    (fun _ ↦ ({0, 1, -1} : Finset K).image (algebraMap K κ)) (fun i ↦ ?_) fun x hx ↦ ?_)
  · have h₁ : (1 : K) ≠ -1 := by
      intro h; have := NeZero.ne (2 : K); apply this; linear_combination h
    rw [Finset.card_image_of_injective _ (algebraMap K κ).injective]
    have : ({0, 1, -1} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [eq_comm]),
        Finset.card_pair h₁]
    rw [this]
    exact (degreeOf_le_totalDegree P i).trans_lt (by lia)
  · choose a ha using fun i ↦ Finset.mem_image.mp (hx i)
    have : x = algebraMap K κ ∘ a := _root_.funext fun i ↦ (ha i).2.symm
    rw [this]
    exact h a

/-- Substituting `y i * c` into a homogeneous polynomial of degree `d` multiplies it by `c ^ d`. -/
theorem MvPolynomial.IsHomogeneous.eval₂_mul_const {R S σ : Type*} [CommSemiring R]
    [CommSemiring S] [Finite σ] {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d)
    (g : R →+* S) (y : σ → S) (c : S) :
    MvPolynomial.eval₂ g (fun i ↦ y i * c) f = MvPolynomial.eval₂ g y f * c ^ d := by
  have := Fintype.ofFinite σ
  rw [eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have := hf (mem_support_iff.mp hm)
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [mul_assoc, ← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

/-- If `φ v = c • Y - t • w` with `f(Y) = 0` and `f` homogeneous, then `t ∣ φ (f v)`. -/
theorem MvPolynomial.map_aeval_mem_span {K σ R T : Type*} [CommRing K] [Finite σ] [CommRing R]
    [CommRing T] [Algebra K R] [Algebra K T] (φ : R →+* T)
    (hφ : ∀ k, φ (algebraMap K R k) = algebraMap K T k) {f : MvPolynomial σ K} {d : ℕ}
    (hf : f.IsHomogeneous d) (v : σ → R) (Y w : σ → T) (c t : T)
    (hv : ∀ j, φ (v j) = c * Y j - t * w j) (hY : aeval Y f = 0) :
    φ (aeval v f) ∈ Ideal.span {t} := by
  set π := Ideal.Quotient.mk (Ideal.span {t})
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have ht : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hk : (π.comp φ).comp (algebraMap K R) = π.comp (algebraMap K T) :=
    RingHom.ext fun k ↦ by simp only [RingHom.comp_apply, hφ]
  have hv' : (π.comp φ) ∘ v = fun j ↦ π (Y j) * π c := _root_.funext fun j ↦ by
    simp only [Function.comp_apply, RingHom.comp_apply, hv, map_sub, map_mul, ht, zero_mul,
      sub_zero, mul_comm]
  change (π.comp φ) (aeval v f) = 0
  rw [aeval_def, eval₂_comp_left, hk, hv', hf.eval₂_mul_const, ← hom_eval₂, ← aeval_def,
    hY, map_zero, zero_mul]

section CrossProduct

open Matrix

/-- On the line `q ⬝ Y = 1`, `c ⬝ Y = 0`: `v l • Y = Y l • v + c × e l` where `v = q × c`. -/
theorem cross_line_eq {T : Type*} [CommRing T] (Y q c : Fin 3 → T) (l : Fin 3)
    (h₁ : q ⬝ᵥ Y = 1) (h₂ : c ⬝ᵥ Y = 0) :
    (q ⨯₃ c) l • Y = Y l • (q ⨯₃ c) + c ⨯₃ Pi.single l 1 := by
  have e₁ : Y ⨯₃ (q ⨯₃ c) = -c := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm Y c, h₁, h₂]
    simp
  have e₂ := cross_cross_eq_smul_sub_smul Y (q ⨯₃ c) (Pi.single l 1)
  rw [e₁] at e₂
  have hY : Y ⬝ᵥ Pi.single l 1 = Y l := by simp
  have hv : (q ⨯₃ c) ⬝ᵥ Pi.single l 1 = (q ⨯₃ c) l := by simp
  rw [hY, hv] at e₂
  have : -c ⨯₃ Pi.single l 1 = -(c ⨯₃ Pi.single l 1) := by simp
  rw [this] at e₂
  linear_combination e₂

theorem map_crossProduct {T T' : Type*} [CommRing T] [CommRing T'] (φ : T →+* T')
    (u w : Fin 3 → T) (i : Fin 3) : φ ((u ⨯₃ w) i) = ((φ ∘ u) ⨯₃ (φ ∘ w)) i := by
  fin_cases i <;> simp [cross_apply]

theorem map_comp_single {T T' : Type*} [CommRing T] [CommRing T'] (φ : T →+* T') (k : Fin 3) :
    φ ∘ Pi.single k (1 : T) = Pi.single k 1 := by
  funext i
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-- On the line `Y l = 1`, `c ⬝ Y = 0`: `q × c = (q × c) l • Y - (q ⬝ Y) • (c × e l)`. -/
theorem cross_point_eq {T : Type*} [CommRing T] (Y q c : Fin 3 → T) (l : Fin 3)
    (h₁ : Y l = 1) (h₂ : c ⬝ᵥ Y = 0) :
    q ⨯₃ c = (q ⨯₃ c) l • Y - (q ⬝ᵥ Y) • (c ⨯₃ Pi.single l 1) := by
  have e₁ : Y ⨯₃ (q ⨯₃ c) = -((q ⬝ᵥ Y) • c) := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm Y c, h₂]
    simp
  have e₂ := cross_cross_eq_smul_sub_smul Y (q ⨯₃ c) (Pi.single l 1)
  rw [e₁] at e₂
  have hY : Y ⬝ᵥ Pi.single l 1 = 1 := by simp [h₁]
  have hv : (q ⨯₃ c) ⬝ᵥ Pi.single l 1 = (q ⨯₃ c) l := by simp
  rw [hY, hv, one_smul] at e₂
  have : -((q ⬝ᵥ Y) • c) ⨯₃ Pi.single l 1 = -((q ⬝ᵥ Y) • (c ⨯₃ Pi.single l 1)) := by
    ext i; fin_cases i <;> simp [cross_apply]
  rw [this] at e₂
  linear_combination (norm := module) (-1 : T) • e₂

end CrossProduct
