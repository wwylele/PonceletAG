module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Auxiliary lemmas on polynomials

Degree bounds for substitutions into multivariate polynomials, nonvanishing of a polynomial at a
point over a subfield, homogeneity under scaling, and cross-product identities in `Fin 3`.
-/

@[expose] public section

namespace MvPolynomial

/-- Substituting polynomials of degree at most `1` into `p` gives degree at most `totalDegree p`. -/
theorem natDegree_aeval_le_of_totalDegree_le {R : Type*} [CommRing R] {σ S : Type*} [CommRing S]
    [Algebra R S]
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

/-- Scaling the argument of a homogeneous polynomial of degree `d` by `c` multiplies it by
`c ^ d`. -/
theorem MvPolynomial.eval_smul_of_isHomogeneous {R σ : Type*} [CommSemiring R] [Finite σ]
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) (c : R) (y : σ → R) :
    eval (c • y) f = c ^ d * eval y f := by
  have := hf.eval₂_mul_const (RingHom.id R) y c
  have h' : c • y = fun i ↦ y i * c := by ext i; simp [mul_comm]
  rw [h']
  exact this.trans (mul_comm _ _)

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
