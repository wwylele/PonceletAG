module

public import PonceletAG.SPoint
public import TauCeti.AlgebraicGeometry.TangentSpace.Dimension
public import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk

/-! # Regularity of `S` from transversality

The conics `A` and `B*`, the point conic dual to `B`, *meet transversally* (`Transversal`) if no
point `X` of `A` has a tangent line `Y` that is also a line of `B` touching `B*` at `X`. Under this
hypothesis `S` is regular at its closed points, hence integral with discrete valuation rings at its
closed points (`isIntegral_S_of_transversal`, `isDiscreteValuationRing_stalk_of_transversal`).

## The Jacobian bound

At a `K`-point `ψ` of `K[z]/J`, a first-order Taylor expansion writes the class of `g ∈ ker ψ` in
`ker ψ / (ker ψ)²` as `∑ ∂ᵢg(p) [zᵢ - pᵢ]` (`toCotangent_mk_eq`). So these classes span, and
each equation in `J` is a linear relation among them: the dimension of the cotangent space is at
most the number of variables minus the rank of the Jacobian of `J` (`finrank_cotangent_add_le`).
On the charts of `S`, transversality says that the five equations have independent gradients, so
the cotangent space has dimension at most one. -/

@[expose] public section

universe u

open MvPolynomial

namespace MvPolynomial

variable {σ K : Type*} [Field K] [Fintype σ]

/-- **First-order Taylor expansion**: `g - g(p) - ∑ ∂ᵢg(p) (Xᵢ - pᵢ)` vanishes to order two at
`p`. -/
theorem sub_sub_sum_mem_ker_sq (p : σ → K) (g : MvPolynomial σ K) :
    g - C (eval p g) - ∑ i, C (eval p (pderiv i g)) * (X i - C (p i)) ∈
      RingHom.ker (eval p) ^ 2 := by
  classical
  have hXmem (j : σ) : X j - C (p j) ∈ RingHom.ker (eval p) := by simp
  have hLmem (f : MvPolynomial σ K) :
      ∑ i, C (eval p (pderiv i f)) * (X i - C (p i)) ∈ RingHom.ker (eval p) :=
    Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hXmem i)
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    have e : f + g - C (eval p (f + g)) - ∑ i, C (eval p (pderiv i (f + g))) * (X i - C (p i)) =
        (f - C (eval p f) - ∑ i, C (eval p (pderiv i f)) * (X i - C (p i))) +
          (g - C (eval p g) - ∑ i, C (eval p (pderiv i g)) * (X i - C (p i))) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [e]
    exact add_mem hf hg
  | mul_X f j hf =>
    set Lf := ∑ i, C (eval p (pderiv i f)) * (X i - C (p i))
    have hd (i : σ) : eval p (pderiv i (f * X j)) =
        p j * eval p (pderiv i f) + if i = j then eval p f else 0 := by
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        eval_X]
      by_cases h : i = j
      · subst h
        simp only [Pi.single_eq_same, map_one, mul_one, ite_true]
        ring
      · simp [h]
    have hsum : ∑ i, C (eval p (pderiv i (f * X j))) * (X i - C (p i)) =
        C (p j) * Lf + C (eval p f) * (X j - C (p j)) := by
      simp only [hd, map_add, map_mul, add_mul, Finset.sum_add_distrib, Lf, Finset.mul_sum,
        mul_assoc, apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
    rw [hsum]
    have e : f * X j - C (eval p (f * X j)) - (C (p j) * Lf + C (eval p f) * (X j - C (p j))) =
        (f - C (eval p f) - Lf) * X j + Lf * (X j - C (p j)) := by
      simp only [map_mul, eval_X]
      ring
    rw [e, pow_two]
    exact add_mem (by rw [← pow_two]; exact Ideal.mul_mem_right _ _ hf)
      (Ideal.mul_mem_mul (hLmem f) (hXmem j))

variable (J : Ideal (MvPolynomial σ K)) (ψ : (MvPolynomial σ K ⧸ J) →ₐ[K] K)

/-- The coordinates of a `K`-point of `K[z]/J`. -/
noncomputable abbrev pointCoords : σ → K := fun i ↦ ψ (Ideal.Quotient.mk J (X i))

omit [Fintype σ] in
theorem comp_mk_eq_aeval :
    ψ.comp (Ideal.Quotient.mkₐ K J) = aeval (pointCoords J ψ) :=
  MvPolynomial.algHom_ext fun _ ↦ by rw [aeval_X]; rfl

omit [Fintype σ] in
theorem apply_mk_eq_eval (g : MvPolynomial σ K) :
    ψ (Ideal.Quotient.mk J g) = eval (pointCoords J ψ) g := by
  have := congr($(comp_mk_eq_aeval J ψ) g)
  simpa [coe_aeval_eq_eval] using this

omit [Fintype σ] in
theorem mk_X_sub_C_mem (i : σ) :
    Ideal.Quotient.mk J (X i - C (pointCoords J ψ i)) ∈ RingHom.ker ψ := by
  rw [RingHom.mem_ker, apply_mk_eq_eval]
  simp

/-- The class of `zᵢ - pᵢ` in the cotangent space at `ψ`. -/
noncomputable abbrev cotangentBasis (i : σ) : (RingHom.ker ψ).Cotangent :=
  (RingHom.ker ψ).toCotangent ⟨_, mk_X_sub_C_mem J ψ i⟩

/-- **The cotangent class of `g` is its differential at the point.** -/
theorem toCotangent_mk_eq (g : MvPolynomial σ K)
    (hg : Ideal.Quotient.mk J g ∈ RingHom.ker ψ) :
    (RingHom.ker ψ).toCotangent ⟨_, hg⟩ =
      ∑ i, eval (pointCoords J ψ) (pderiv i g) • cotangentBasis J ψ i := by
  set p := pointCoords J ψ
  set I := RingHom.ker ψ
  have hgp : eval p g = 0 := by
    rw [← apply_mk_eq_eval]; exact hg
  -- the remainder of the Taylor expansion lies in `I²`
  have hR := sub_sub_sum_mem_ker_sq p g
  rw [hgp, map_zero, sub_zero] at hR
  have hle : (RingHom.ker (eval p) ^ 2).map (Ideal.Quotient.mk J) ≤ I ^ 2 := by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun h hh ↦ ?_) 2
    rw [Ideal.mem_comap, RingHom.mem_ker, apply_mk_eq_eval]
    exact hh
  have hRI := hle (Ideal.mem_map_of_mem _ hR)
  have hsum : (⟨_, hg⟩ : I) = ∑ i, eval p (pderiv i g) • (⟨_, mk_X_sub_C_mem J ψ i⟩ : I) +
      ⟨_, Ideal.pow_le_self two_ne_zero hRI⟩ := by
    ext
    rw [Submodule.coe_add, Submodule.coe_sum]
    have hC (c : K) : Ideal.Quotient.mk J (C c) = algebraMap K _ c := rfl
    simp only [Submodule.coe_smul_of_tower, map_sub, map_sum, map_mul, hC, p]
    rw [Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def (A := MvPolynomial σ K ⧸ J) _ _]
    abel
  rw [hsum, map_add, map_sum,
    (I.toCotangent_eq_zero ⟨_, Ideal.pow_le_self two_ne_zero hRI⟩).mpr hRI, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← algebraMap_smul (MvPolynomial σ K ⧸ J) (eval p (pderiv i g)), map_smul]
  exact algebraMap_smul (MvPolynomial σ K ⧸ J) (eval p (pderiv i g)) (cotangentBasis J ψ i)

/-- **The Jacobian bound.** If equations `g j ∈ J` have linearly independent gradients at a
`K`-point, the cotangent space there has dimension at most the number of variables minus the number
of equations. -/
theorem finrank_cotangent_add_le {ι : Type*} [Fintype ι] (g : ι → MvPolynomial σ K)
    (hgJ : ∀ j, g j ∈ J)
    (hind : LinearIndependent K fun j i ↦ eval (pointCoords J ψ) (pderiv i (g j))) :
    Module.finrank K (RingHom.ker ψ).Cotangent + Fintype.card ι ≤ Fintype.card σ := by
  set I := RingHom.ker ψ
  set L : (σ → K) →ₗ[K] I.Cotangent := Fintype.linearCombination K (cotangentBasis J ψ)
  have hL (c : σ → K) : L c = ∑ i, c i • cotangentBasis J ψ i :=
    Fintype.linearCombination_apply K _ c
  have hsurj : Function.Surjective L := by
    intro z
    obtain ⟨⟨f, hf⟩, rfl⟩ := I.toCotangent_surjective z
    obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective f
    exact ⟨_, by rw [hL, toCotangent_mk_eq J ψ g' hf]⟩
  have hker : Submodule.span K (Set.range fun j i ↦ eval (pointCoords J ψ) (pderiv i (g j))) ≤
      LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h0 : Ideal.Quotient.mk J (g j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hgJ j)
    have hmem : Ideal.Quotient.mk J (g j) ∈ I := by rw [h0]; exact I.zero_mem
    rw [SetLike.mem_coe, LinearMap.mem_ker, hL, ← toCotangent_mk_eq J ψ (g j) hmem]
    refine (I.toCotangent_eq_zero _).mpr ?_
    change Ideal.Quotient.mk J (g j) ∈ I ^ 2
    rw [h0]
    exact Ideal.zero_mem _
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card] at hrn
  have h1 := Submodule.finrank_mono hker
  rw [finrank_span_eq_card hind] at h1
  omega

end MvPolynomial

theorem MvPolynomial.pderiv_inr_rename_inl {σ τ R : Type*} [CommSemiring R] (b : τ)
    (f : MvPolynomial σ R) : pderiv (Sum.inr b) (rename (Sum.inl : σ → σ ⊕ τ) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f a hf => simp [hf, Derivation.leibniz]

theorem MvPolynomial.pderiv_inl_rename_inr {σ τ R : Type*} [CommSemiring R] (a : σ)
    (f : MvPolynomial τ R) : pderiv (Sum.inl a) (rename (Sum.inr : τ → σ ⊕ τ) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f a hf => simp [hf, Derivation.leibniz]

/-- A closed point of an integral scheme of dimension one has coheight one. -/
theorem AlgebraicGeometry.Scheme.coheight_eq_one_of_isClosed {X : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X] (hdim : topologicalKrullDim X = 1) {x : X}
    (hx : IsClosed {x}) : Order.coheight x = 1 := by
  rw [TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim.le]
  rintro rfl
  have hall (y : X) : y = genericPoint X := by
    have hy : y ∈ closure {genericPoint X} := by rw [genericPoint_closure]; trivial
    rwa [hx.closure_eq] at hy
  have : Subsingleton X := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology X
  rw [hdim] at h0
  exact absurd h0 (by norm_num)

namespace Poncelet

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

/-- **`A` and the dual conic of `B` meet transversally.** There is no point `X` of `A` whose
tangent line `Y` (`α • polar A X = C(·, Y)`) is a line of `B` touching the dual conic of `B` at
`X` (`β • polar B Y = C(X, ·)`). -/
def Transversal : Prop :=
  ∀ X Y : M, X ≠ 0 → Y ≠ 0 → A X = 0 → B Y = 0 → ∀ α β : K,
    (∀ v, α * QuadraticMap.polar A X v = C v Y) → ¬ ∀ w, β * QuadraticMap.polar B Y w = C X w

/-- The five equations of `S` on the chart `V k l`. -/
noncomputable abbrev sGens (k l : Fin (Module.finrank K M)) :
    Fin 5 → MvPolynomial (Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M)) K :=
  ![rename Sum.inl A.eqn, rename Sum.inr B.eqn, rename Sum.inl (X k) - 1,
    rename Sum.inr (X l) - 1, C.poly]

theorem sGens_mem (k l : Fin (Module.finrank K M)) (j : Fin 5) :
    sGens A B C k l j ∈ Ideal.span {rename Sum.inl A.eqn, rename Sum.inr B.eqn,
      rename Sum.inl (X k) - 1, rename Sum.inr (X l) - 1, C.poly} :=
  Ideal.subset_span (by fin_cases j <;> simp)

theorem eval_pderiv_poly_inl (p : Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M) → K)
    (a : Fin (Module.finrank K M)) : eval p (pderiv (Sum.inl a) C.poly) =
      ∑ j, C (Module.finBasis K M a) (Module.finBasis K M j) * p (Sum.inr j) := by
  simp only [LinearMap.BilinForm.poly, LinearMap.BilinForm.linForm, map_sum, Derivation.leibniz,
    pderiv_X, smul_eq_mul, map_add, map_mul, pderiv_rename Sum.inl_injective, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Pi.single_apply, mul_comm]

theorem eval_pderiv_poly_inr (p : Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M) → K)
    (b : Fin (Module.finrank K M)) : eval p (pderiv (Sum.inr b) C.poly) =
      ∑ m, C (Module.finBasis K M m) (Module.finBasis K M b) * p (Sum.inl m) := by
  simp only [LinearMap.BilinForm.poly, LinearMap.BilinForm.linForm, map_sum, Derivation.leibniz,
    pderiv_X, smul_eq_mul, map_add, map_mul, pderiv_inr_rename_inl, mul_zero, add_zero]
  simp [Pi.single_apply, mul_comm]

theorem bilin_basis_equivFun_symm (F : LinearMap.BilinForm K M) (a : Fin (Module.finrank K M))
    (z : Fin (Module.finrank K M) → K) :
    F (Module.finBasis K M a) ((Module.finBasis K M).equivFun.symm z) =
      ∑ j, F (Module.finBasis K M a) (Module.finBasis K M j) * z j := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  simp [mul_comm]

theorem bilin_equivFun_symm_basis (F : LinearMap.BilinForm K M) (b : Fin (Module.finrank K M))
    (z : Fin (Module.finrank K M) → K) :
    F ((Module.finBasis K M).equivFun.symm z) (Module.finBasis K M b) =
      ∑ m, F (Module.finBasis K M m) (Module.finBasis K M b) * z m := by
  rw [Module.Basis.equivFun_symm_apply, map_sum, LinearMap.sum_apply]
  simp [mul_comm]

variable {A B C}

/-- **Transversality makes the five equations of `S` independent** at every point of a chart. -/
theorem linearIndependent_sGens [NeZero (2 : K)] (hA : A.polarBilin.Nondegenerate)
    (hB : B.polarBilin.Nondegenerate) (hT : Transversal A B C) {k l : Fin (Module.finrank K M)}
    (p : Fin (Module.finrank K M) ⊕ Fin (Module.finrank K M) → K)
    (hpA : eval (p ∘ Sum.inl) A.eqn = 0) (hpB : eval (p ∘ Sum.inr) B.eqn = 0)
    (hpk : p (Sum.inl k) = 1) (hpl : p (Sum.inr l) = 1) (hpC : eval p C.poly = 0) :
    LinearIndependent K fun j i ↦ eval p (pderiv i (sGens A B C k l j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set x := p ∘ Sum.inl
  set y := p ∘ Sum.inr
  set e := Module.finBasis K M
  set X0 := e.equivFun.symm x
  set Y0 := e.equivFun.symm y
  have hcx : QuadraticForm.coords K X0 = x := e.equivFun.apply_symm_apply x
  have hcy : QuadraticForm.coords K Y0 = y := e.equivFun.apply_symm_apply y
  -- the components of the relation
  have hl (a : Fin (Module.finrank K M)) : c 0 * eval x (pderiv a A.eqn) +
      c 2 * (if k = a then 1 else 0) + c 4 * ∑ j, C (e a) (e j) * y j = 0 := by
    have h := congrFun hc (Sum.inl a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five, Pi.zero_apply,
      sGens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [pderiv_rename Sum.inl_injective, eval_rename, pderiv_inl_rename_inr, map_zero,
      map_sub, rename_X, pderiv_X, Derivation.map_one_eq_zero, sub_zero, map_sub, rename_X,
      pderiv_X, Derivation.map_one_eq_zero, sub_zero, eval_pderiv_poly_inl] at h
    simp only [Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ite_false, map_zero, mul_zero,
      add_zero, apply_ite (MvPolynomial.eval p), map_one] at h
    exact h
  have hr (b : Fin (Module.finrank K M)) : c 1 * eval y (pderiv b B.eqn) +
      c 3 * (if l = b then 1 else 0) + c 4 * ∑ m, C (e m) (e b) * x m = 0 := by
    have h := congrFun hc (Sum.inr b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five, Pi.zero_apply,
      sGens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [pderiv_inr_rename_inl, map_zero, pderiv_rename Sum.inr_injective, eval_rename,
      map_sub, rename_X, pderiv_X, Derivation.map_one_eq_zero, sub_zero, map_sub, rename_X,
      pderiv_X, Derivation.map_one_eq_zero, sub_zero, eval_pderiv_poly_inr] at h
    simp only [Pi.single_apply, Sum.inr.injEq, reduceCtorEq, ite_false, map_zero, mul_zero,
      zero_add, add_zero, apply_ite (MvPolynomial.eval p), map_one] at h
    exact h
  have hxk : x k = 1 := hpk
  have hyl : y l = 1 := hpl
  -- Euler's identity along the point itself
  have hEA : ∑ a, x a * eval x (pderiv a A.eqn) = 0 := by
    have h := congrArg (eval x) A.eqn_isHomogeneous.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, map_nsmul] at h
    rw [h, hpA, smul_zero]
  have hEB : ∑ b, y b * eval y (pderiv b B.eqn) = 0 := by
    have h := congrArg (eval y) B.eqn_isHomogeneous.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, map_nsmul] at h
    rw [h, hpB, smul_zero]
  have hpxy : Sum.elim x y = p := Sum.elim_comp_inl_inr p
  have hCx : ∑ a, x a * ∑ j, C (e a) (e j) * y j = 0 := by
    have h := eval_poly C x y
    rw [hpxy, hpC] at h
    rw [h]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hCy : ∑ b, y b * ∑ m, C (e m) (e b) * x m = 0 := by
    have h := eval_poly C x y
    rw [hpxy, hpC] at h
    rw [h]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc2 : c 2 = 0 := by
    have h0 : ∑ a, x a * (c 0 * eval x (pderiv a A.eqn) + c 2 * (if k = a then 1 else 0) +
        c 4 * ∑ j, C (e a) (e j) * y j) = 0 := Finset.sum_eq_zero fun a _ ↦ by rw [hl a, mul_zero]
    rw [Finset.sum_congr rfl fun a _ ↦ (show x a * (c 0 * eval x (pderiv a A.eqn) +
        c 2 * (if k = a then 1 else 0) + c 4 * ∑ j, C (e a) (e j) * y j) =
        c 0 * (x a * eval x (pderiv a A.eqn)) + c 2 * (if k = a then x a else 0) +
          c 4 * (x a * ∑ j, C (e a) (e j) * y j) by split_ifs <;> ring),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hEA, hCx, Finset.sum_ite_eq,
      ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ k)), hxk] at h0
    simpa using h0
  have hc3 : c 3 = 0 := by
    have h0 : ∑ b, y b * (c 1 * eval y (pderiv b B.eqn) + c 3 * (if l = b then 1 else 0) +
        c 4 * ∑ m, C (e m) (e b) * x m) = 0 := Finset.sum_eq_zero fun b _ ↦ by rw [hr b, mul_zero]
    rw [Finset.sum_congr rfl fun b _ ↦ (show y b * (c 1 * eval y (pderiv b B.eqn) +
        c 3 * (if l = b then 1 else 0) + c 4 * ∑ m, C (e m) (e b) * x m) =
        c 1 * (y b * eval y (pderiv b B.eqn)) + c 3 * (if l = b then y b else 0) +
          c 4 * (y b * ∑ m, C (e m) (e b) * x m) by split_ifs <;> ring),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hEB, hCy, Finset.sum_ite_eq,
      ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ l)), hyl] at h0
    simpa using h0
  -- in terms of the forms
  have hpolA (a : Fin (Module.finrank K M)) :
      eval x (pderiv a A.eqn) = QuadraticMap.polar A (e a) X0 := by
    have h : eval x (pderiv a A.eqn) = ∑ j, A.polarMatrix a j * x j := by
      simpa [coe_aeval_eq_eval] using A.aeval_pderiv_eqn x a
    rw [h, ← QuadraticMap.polarBilin_apply_apply, bilin_basis_equivFun_symm]
    simp [LinearMap.BilinForm.toMatrix_apply]
  have hpolB (b : Fin (Module.finrank K M)) :
      eval y (pderiv b B.eqn) = QuadraticMap.polar B (e b) Y0 := by
    have h : eval y (pderiv b B.eqn) = ∑ j, B.polarMatrix b j * y j := by
      simpa [coe_aeval_eq_eval] using B.aeval_pderiv_eqn y b
    rw [h, ← QuadraticMap.polarBilin_apply_apply, bilin_basis_equivFun_symm]
    simp [LinearMap.BilinForm.toMatrix_apply]
  have hvA (v : M) : c 0 * QuadraticMap.polar A v X0 + c 4 * C v Y0 = 0 := by
    let L : M →ₗ[K] K := c 0 • A.polarBilin.flip X0 + c 4 • C.flip Y0
    have hL : L = 0 := e.ext fun a ↦ by
      have h := hl a
      have hCa : C (e a) Y0 = ∑ j, C (e a) (e j) * y j := bilin_basis_equivFun_symm C a y
      rw [hc2, zero_mul, add_zero, hpolA, ← hCa] at h
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        QuadraticMap.polarBilin_apply_apply, smul_eq_mul, LinearMap.zero_apply]
      exact h
    have h := LinearMap.congr_fun hL v
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      QuadraticMap.polarBilin_apply_apply, smul_eq_mul, LinearMap.zero_apply] at h
    exact h
  have hvB (w : M) : c 1 * QuadraticMap.polar B w Y0 + c 4 * C X0 w = 0 := by
    let L : M →ₗ[K] K := c 1 • B.polarBilin.flip Y0 + c 4 • C X0
    have hL : L = 0 := e.ext fun b ↦ by
      have h := hr b
      have hCb : C X0 (e b) = ∑ m, C (e m) (e b) * x m := bilin_equivFun_symm_basis C b x
      rw [hc3, zero_mul, add_zero, hpolB, ← hCb] at h
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
        QuadraticMap.polarBilin_apply_apply, smul_eq_mul, LinearMap.zero_apply]
      exact h
    have h := LinearMap.congr_fun hL w
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      QuadraticMap.polarBilin_apply_apply, smul_eq_mul, LinearMap.zero_apply] at h
    exact h
  have hX0 : X0 ≠ 0 := fun h ↦ by
    have := congrFun hcx k
    rw [h, hxk] at this
    simp at this
  have hY0 : Y0 ≠ 0 := fun h ↦ by
    have := congrFun hcy l
    rw [h, hyl] at this
    simp at this
  have hAX : A X0 = 0 := by
    rw [← A.aeval_coords_eqn, hcx]
    simpa [coe_aeval_eq_eval] using hpA
  have hBY : B Y0 = 0 := by
    rw [← B.aeval_coords_eqn, hcy]
    simpa [coe_aeval_eq_eval] using hpB
  have hc4 : c 4 = 0 := by
    by_contra h4
    refine hT X0 Y0 hX0 hY0 hAX hBY (-c 0 / c 4) (-c 1 / c 4) (fun v ↦ ?_) (fun w ↦ ?_)
    · have h := hvA v
      rw [QuadraticMap.polar_comm] at h
      field_simp
      linear_combination -h
    · have h := hvB w
      rw [QuadraticMap.polar_comm] at h
      field_simp
      linear_combination -h
  have hc0 : c 0 = 0 := by
    by_contra h0
    refine hX0 (hA.2 X0 fun v ↦ ?_)
    have h := hvA v
    rw [hc4, zero_mul, add_zero] at h
    rw [QuadraticMap.polarBilin_apply_apply]
    exact (mul_eq_zero.mp h).resolve_left h0
  have hc1 : c 1 = 0 := by
    by_contra h1
    refine hY0 (hB.2 Y0 fun w ↦ ?_)
    have h := hvB w
    rw [hc4, zero_mul, add_zero] at h
    rw [QuadraticMap.polarBilin_apply_apply]
    exact (mul_eq_zero.mp h).resolve_left h1
  intro j
  fin_cases j
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hc4

/-- **The Jacobian bound on `S`**: at a `K`-point of a chart of `S`, the cotangent space has
dimension at most one. -/
theorem finrank_cotangent_sChart_le_one [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hA : A.polarBilin.Nondegenerate) (hB : B.polarBilin.Nondegenerate) (hT : Transversal A B C)
    {k l : Fin (Module.finrank K M)} (ψ : sChartRing A B C (X k) (X l) →ₐ[K] K) :
    Module.finrank K (RingHom.ker ψ).Cotangent ≤ 1 := by
  set J := Ideal.span {rename Sum.inl A.eqn, rename Sum.inr B.eqn, rename Sum.inl (X k) - 1,
    rename Sum.inr (X l) - 1, C.poly}
  set p := pointCoords J ψ
  have hz (j : Fin 5) : eval p (sGens A B C k l j) = 0 := by
    rw [← apply_mk_eq_eval, Ideal.Quotient.eq_zero_iff_mem.mpr (sGens_mem A B C k l j), map_zero]
  have hpA : eval (p ∘ Sum.inl) A.eqn = 0 := by simpa [eval_rename] using hz 0
  have hpB : eval (p ∘ Sum.inr) B.eqn = 0 := by simpa [eval_rename] using hz 1
  have hpk : p (Sum.inl k) = 1 := by simpa [sub_eq_zero] using hz 2
  have hpl : p (Sum.inr l) = 1 := by simpa [sub_eq_zero] using hz 3
  have hpC : eval p C.poly = 0 := hz 4
  have h := finrank_cotangent_add_le J ψ (sGens A B C k l) (sGens_mem A B C k l)
    (linearIndependent_sGens hA hB hT p hpA hpB hpk hpl hpC)
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

variable (A B C)

/-- A closed point of `S` is not a generic point: by flatness over `A`, the generic point of `A`
lifts to a generization of it. -/
theorem one_le_coheight_of_isClosed [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hA : A.polarBilin.Nondegenerate) (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate)
    {x : S A B C} (hx : IsClosed {x}) : 1 ≤ Order.coheight x := by
  have := A.isIntegral_scheme hM hA
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  have hdimA := A.topologicalKrullDim_scheme hM hA
  have ha : IsClosed {sToA A B C x} := by
    simpa [Set.image_singleton] using (sToA A B C).isClosedMap _ hx
  have haη : sToA A B C x ≠ genericPoint A.scheme :=
    (Scheme.coheight_eq_one_iff_ne_genericPoint hdimA.le).mp
      (AlgebraicGeometry.Scheme.coheight_eq_one_of_isClosed hdimA ha)
  obtain ⟨y, hyx, hy⟩ := Flat.generalizingMap (sToA A B C)
    (genericPoint_specializes (sToA A B C x))
  have hne : x ≠ y := by
    rintro rfl
    exact haη hy
  refine Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr fun hmax ↦ hne ?_)
  have hxy : x ⤳ y := hmax (show x ≤ y from hyx)
  exact (hxy.antisymm hyx).eq

/-- **`S` is regular at its closed points** when `A` and the dual of `B` meet transversally. -/
theorem isRegularLocalRing_stalk_of_isClosed [IsAlgClosed K] [NeZero (2 : K)]
    (hM : Module.finrank K M = 3) (hA : A.polarBilin.Nondegenerate)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) (hT : Transversal A B C)
    (x : S A B C) (hx : IsClosed {x}) : IsRegularLocalRing ((S A B C).presheaf.stalk x) := by
  have hcoh := one_le_coheight_of_isClosed A B C hM hA hB hC hx
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_V A B).ge (trivial : sToProd A B C x ∈ ⊤))
  obtain ⟨l, hkl⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
  set U := sToProd A B C ⁻¹ᵁ V A B k l
  set e := sChartIso A B C (X k) (isHomogeneous_X K k) (X l) (isHomogeneous_X K l)
  set x' : U.toScheme := ⟨x, hkl⟩
  have hx' : U.ι x' = x := rfl
  have hcl : IsClosed {e.hom x'} := by
    have : {e.hom x'} = e.inv ⁻¹' {x'} := by
      ext q
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact Scheme.hom_inv_apply e x'
      · rintro h; rw [← h, Scheme.inv_hom_apply]
    rw [this]
    refine IsClosed.preimage e.inv.continuous ?_
    have : {x'} = U.ι ⁻¹' {x} := by
      ext q
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun h ↦ h ▸ hx', fun h ↦ U.ι.isOpenEmbedding.injective (h.trans hx'.symm)⟩
    rw [this]
    exact hx.preimage U.ι.continuous
  obtain ⟨ψ, hψ⟩ := PrimeSpectrum.exists_kernelPoint_eq_of_isClosed (k := K) _ hcl
  -- the stalk of `S` at `x` is the stalk of the chart at `ψ`
  have i2 : IsIso (e.hom.stalkMap x') := inferInstance
  let φ : (S A B C).presheaf.stalk x ≅
      (Spec (.of (sChartRing A B C (X k) (X l)))).presheaf.stalk (e.hom x') :=
    (U.stalkIso x').symm ≪≫ (asIso (e.hom.stalkMap x')).symm
  have hreg : IsRegularLocalRing
      ((Spec (.of (sChartRing A B C (X k) (X l)))).presheaf.stalk (AlgHom.kernelPoint ψ)) := by
    rw [AlgHom.isRegularLocalRing_kernelStalk_iff]
    have h1 : (Module.finrank K (RingHom.ker ψ).Cotangent : WithBot ℕ∞) ≤ 1 := by
      exact_mod_cast finrank_cotangent_sChart_le_one hM hA hB hT ψ
    have h2 := AlgHom.ringKrullDim_kernelStalk_le_finrank_kernelCotangent ψ
    have h3 : 1 ≤ ringKrullDim
        ((Spec (.of (sChartRing A B C (X k) (X l)))).presheaf.stalk (AlgHom.kernelPoint ψ)) := by
      rw [hψ, ← ringKrullDim_eq_of_ringEquiv φ.commRingCatIsoToRingEquiv,
        ringKrullDim_stalk_eq_coheight]
      exact_mod_cast hcoh
    exact le_antisymm (h1.trans h3) h2
  rw [hψ] at hreg
  exact IsRegularLocalRing.of_ringEquiv φ.symm.commRingCatIsoToRingEquiv

end Poncelet
