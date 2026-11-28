module

public import PonceletAG.Algebra.Polynomial
public import TauCeti.FieldTheory.FunctionField.Radical.Genus
public import TauCeti.FieldTheory.FunctionField.PlaneCurve.Projective
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-! # A double cover of a conic branched along a conic has genus one

Let `F / K` be the function field of a smooth conic `G = 0`, with affine coordinates `x, y`, and
let `D` be a ternary quadratic form. Put `u = D(x, y, 1)` and let `E = (x)_∞ ⊔ (y)_∞` be the
divisor cut out by the line at infinity, of degree `2`
(`TauCeti.degree_sup_poles_of_isHomogeneous`). Then `m = (u) + 2E` is the divisor cut out on the
conic by `D = 0`: it is effective (`ord_aeval_ge_of_isHomogeneous`) of degree `4`.

If `D` meets the conic transversally, that is `m ≤ 1` at every place, then `u` has odd order
exactly at the four places of `m`. So a quadratic extension `F' = F(√u)` has genus one, by the
genus formula for Kummer extensions (`TauCeti.genus_eq_one_of_sq_eq`). -/

@[expose] public section

open MvPolynomial Matrix
open scoped IntermediateField

namespace TauCeti

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

omit [Field K] [Algebra K F] in
private theorem _root_.MvPolynomial.aeval_mem_integers [Field K] [Algebra K F] (P : Place K F)
    {σ : Type*} (v : σ → F) (hv : ∀ i, v i ∈ P.integers) (D : MvPolynomial σ K) :
    aeval v D ∈ P.integers := by
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hv i)

/-- If `x` and `y` have order at least `-e` at a place, a ternary form of degree `2` evaluated at
`(x, y, 1)` has order at least `-2e`. -/
private theorem ord_aeval_ge_of_isHomogeneous (P : Place K F) {D : MvPolynomial (Fin 3) K}
    (hD : D.IsHomogeneous 2) {x y : F} {e : ℤ} (he : 0 ≤ e) (hxe : x ≠ 0 → -e ≤ P.ord x)
    (hye : y ≠ 0 → -e ≤ P.ord y) (hu : aeval ![x, y, 1] D ≠ 0) :
    -2 * e ≤ P.ord (aeval ![x, y, 1] D) := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ne_zero_ord_eq e
  have hint (z : F) (hz : z ≠ 0 → -e ≤ P.ord z) : z * t ∈ P.integers := by
    rw [Place.mem_integers_iff_ord_nonneg]
    by_cases h0 : z = 0
    · simp [h0]
    · rw [P.ord_mul h0 ht0, ht]; linarith [hz h0]
  have hmem : aeval (fun i ↦ ![x, y, 1] i * t) D ∈ P.integers := by
    refine MvPolynomial.aeval_mem_integers P _ (fun i ↦ ?_) D
    fin_cases i
    · exact hint x hxe
    · exact hint y hye
    · exact hint 1 (fun _ ↦ by simp; omega)
  have hhom := hD.eval₂_mul_const (algebraMap K F) ![x, y, 1] t
  rw [← aeval_def, ← aeval_def] at hhom
  rw [hhom, Place.mem_integers_iff_ord_nonneg, P.ord_mul hu (pow_ne_zero 2 ht0), P.ord_pow,
    ht] at hmem
  push_cast at hmem
  linarith

/-- **A double cover of a conic branched along a conic has genus one.** Let `F / K` be the
function field of a smooth conic `G(x, y, 1) = 0`, `K` algebraically closed of characteristic not
two, and let `F' / F` be a quadratic extension containing a square root `z` of `u = D(x, y, 1)`
for a ternary quadratic form `D`. If `D = 0` meets the conic transversally, i.e.
`ord_P u + 2 E_P ≤ 1` at every place, where `E = (x)_∞ ⊔ (y)_∞`, then `F'` has genus one. -/
private theorem genus_eq_one_of_sq_eq [IsAlgClosed K] (hF : IsFunctionField K F) (h2 : (2 : K) ≠ 0)
    {G D : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous 2)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    (hD : D.IsHomogeneous 2) {x y : F} (hx : Transcendental K x) (hy0 : y ≠ 0)
    (hgen : K⟮x, y⟯ = ⊤) (h : aeval ![x, y, 1] G = 0)
    {F' : Type*} [Field F'] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F']
    (hfin : Module.finrank F F' = 2) {z : F'}
    (hz : z ^ 2 = algebraMap F F' (aeval ![x, y, 1] D)) (hu : aeval ![x, y, 1] D ≠ 0)
    (hloc : ∀ P : Place K F,
      P.ord (aeval ![x, y, 1] D) + 2 * ((-P.ord x ⊔ 0) ⊔ (-P.ord y ⊔ 0)) ≤ 1) :
    genus K F' = 1 := by
  set u := aeval ![x, y, 1] D
  have hx0 : x ≠ 0 := hx.ne_zero
  set xu := Units.mk0 x hx0
  set yu := Units.mk0 y hy0
  set uu := Units.mk0 u hu
  set E := Divisor.poles hF xu ⊔ Divisor.poles hF yu
  have hE : Divisor.degree E = 2 := by
    have := degree_sup_poles_of_isHomogeneous (K := K) hF hG hsm (x := xu) (y := yu) hx hgen h
    exact_mod_cast this
  have hEc (P : Place K F) : E.coeff P = (-P.ord x ⊔ 0) ⊔ (-P.ord y ⊔ 0) := by
    rw [AlgebraicGeometry.WeilDivisor.coeff_sup, Divisor.coeff_poles, Divisor.coeff_poles]; rfl
  set m := Divisor.principal hF uu + (2 : ℤ) • E
  have hm (P : Place K F) : m.coeff P = P.ord u + 2 * E.coeff P := by
    change (Divisor.principal hF uu + (2 : ℤ) • E) P = _
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact congrArg (· + 2 * E.coeff P) (Divisor.coeff_principal hF uu P)
  have hm0 (P : Place K F) : 0 ≤ m.coeff P := by
    rw [hm, hEc]
    have := ord_aeval_ge_of_isHomogeneous P hD (e := (-P.ord x ⊔ 0) ⊔ (-P.ord y ⊔ 0))
      (by positivity) (fun _ ↦ by omega) (fun _ ↦ by omega) hu
    linarith
  have hm1 (P : Place K F) : m.coeff P ≤ 1 := by rw [hm, hEc]; exact hloc P
  have hdeg : Divisor.degree m = 4 := by
    rw [Divisor.degree_add, Divisor.degree_principal, Divisor.degree_zsmul, hE]; norm_num
  -- The places of odd order of `u` are the four places of `m`.
  set S := m.support
  have hS (Q : Place K F) (hQ : Q ∉ S) : (2 : ℤ) ∣ Q.ord u := by
    have h0 : m.coeff Q = 0 := Finsupp.notMem_support_iff.mp hQ
    rw [hm] at h0
    exact ⟨-E.coeff Q, by linarith⟩
  have hm1' (Q : Place K F) (hQ : Q ∈ S) : m.coeff Q = 1 := by
    have := Finsupp.mem_support_iff.mp hQ
    have h0 := hm0 Q
    have h1 := hm1 Q
    change m Q ≠ 0 at this
    change 0 ≤ m Q at h0
    change m Q ≤ 1 at h1
    change m Q = 1
    omega
  have hodd (Q : Place K F) (hQ : Q ∈ S) : Int.gcd 2 (Q.ord u) = 1 := by
    have h := hm1' Q hQ
    rw [hm] at h
    exact Int.isCoprime_iff_gcd_eq_one.mp ⟨E.coeff Q, 1, by linarith⟩
  have hsum : ∑ Q ∈ S, ((2 : ℤ) - Int.gcd 2 (Q.ord u)) * Q.degree = 4 := by
    rw [← hdeg, Divisor.degree_eq_sum_support]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    rw [hodd Q hQ]
    change _ = m.coeff Q * _
    rw [hm1' Q hQ]; norm_num
  obtain ⟨P, hP⟩ : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    rw [hS0, Finset.sum_empty] at hsum
    norm_num at hsum
  -- `F' = F(z)`.
  have hgen' : F⟮z⟯ = ⊤ := by
    have hnot : z ∉ (⊥ : IntermediateField F F') := by
      intro hz'
      obtain ⟨v, rfl⟩ := IntermediateField.mem_bot.mp hz'
      rw [← map_pow] at hz
      have hv := (algebraMap F F').injective hz
      have hv0 : v ≠ 0 := by rintro rfl; exact hu (by rw [← hv]; ring)
      have := hodd P hP
      rw [← hv, P.ord_pow] at this
      simp at this
    have hfd : FiniteDimensional F F' := Module.finite_of_finrank_eq_succ hfin
    have h1 : Module.finrank F F⟮z⟯ ≠ 1 := fun h ↦
      hnot (IntermediateField.adjoin_simple_eq_bot_iff.mp
        (IntermediateField.finrank_eq_one_iff.mp h))
    have hmul := Module.finrank_mul_finrank F F⟮z⟯ F'
    rw [hfin] at hmul
    have h2' : Module.finrank F⟮z⟯ F' = 1 := by
      rcases Nat.dvd_prime Nat.prime_two |>.mp (Dvd.intro_left _ hmul) with h | h
      · exact h
      · rw [h] at hmul; omega
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp h2'
  -- The genus formula.
  have hex : IsIntegrallyClosedIn K F := isIntegrallyClosedIn_of_isAlgClosed
  have hg0 : genus K F = 0 := by
    have := genus_eq_of_isHomogeneous (K := K) hG hsm hx hgen h
    simpa using this
  have key := two_mul_genus_sub_two_eq_of_pow_eq_of_gcd_ord_eq_one hF hex hgen' hz
    (by exact_mod_cast h2) S hS P (hodd P hP)
  push_cast at key
  rw [hsum, hg0] at key
  push_cast at key
  omega

/-- Translating by a constant does not change the pole part of the order. -/
private theorem neg_ord_add_algebraMap_sup (P : Place K F) (y : F) (c : K) :
    -P.ord (y + algebraMap K F c) ⊔ 0 = -P.ord y ⊔ 0 := by
  have hc := P.algebraMap_mem_integers c
  by_cases hy : y ∈ P.integers
  · have h1 := (P.mem_integers_iff_ord_nonneg).mp hy
    have h2 := (P.mem_integers_iff_ord_nonneg).mp (add_mem hy hc)
    omega
  · have hy0 : y ≠ 0 := by rintro rfl; exact hy (zero_mem _)
    have hneg : P.ord y < 0 := by
      by_contra h; exact hy ((P.mem_integers_iff_ord_nonneg).mpr (by omega))
    by_cases hc0 : algebraMap K F c = 0
    · rw [hc0, add_zero]
    · have hc' := (P.mem_integers_iff_ord_nonneg).mp hc
      rw [P.ord_add_eq_min_of_ord_ne hy0 hc0 (by omega), min_eq_left (by omega)]

/-- **`genus_eq_one_of_sq_eq` for arbitrary affine coordinates** `x, y` generating `F`. -/
theorem genus_eq_one_of_sq_eq' [IsAlgClosed K] (hF : IsFunctionField K F) (h2 : (2 : K) ≠ 0)
    {G D : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous 2)
    (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
    (hD : D.IsHomogeneous 2) {x y : F} (hgen : K⟮x, y⟯ = ⊤) (h : aeval ![x, y, 1] G = 0)
    {F' : Type*} [Field F'] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F']
    (hfin : Module.finrank F F' = 2) {z : F'}
    (hz : z ^ 2 = algebraMap F F' (aeval ![x, y, 1] D)) (hu : aeval ![x, y, 1] D ≠ 0)
    (hloc : ∀ P : Place K F,
      P.ord (aeval ![x, y, 1] D) + 2 * ((-P.ord x ⊔ 0) ⊔ (-P.ord y ⊔ 0)) ≤ 1) :
    genus K F' = 1 := by
  -- Translate `y` to make it nonzero, when `x` is transcendental.
  have key (x y : F) (G D : MvPolynomial (Fin 3) K) (hG : G.IsHomogeneous 2)
      (hsm : ∀ b : Fin 3 → K, b ≠ 0 → aeval b G = 0 → ∃ l, aeval b (pderiv l G) ≠ 0)
      (hD : D.IsHomogeneous 2) (hx : Transcendental K x) (hgen : K⟮x, y⟯ = ⊤)
      (h : aeval ![x, y, 1] G = 0) (hz : z ^ 2 = algebraMap F F' (aeval ![x, y, 1] D))
      (hu : aeval ![x, y, 1] D ≠ 0)
      (hloc : ∀ P : Place K F,
        P.ord (aeval ![x, y, 1] D) + 2 * ((-P.ord x ⊔ 0) ⊔ (-P.ord y ⊔ 0)) ≤ 1) :
      genus K F' = 1 := by
    obtain ⟨c, hc⟩ : ∃ c : K, y + algebraMap K F c ≠ 0 := by
      by_cases hy : y = 0
      · exact ⟨1, by simp [hy]⟩
      · exact ⟨0, by simpa using hy⟩
    set M : Matrix (Fin 3) (Fin 3) K := !![1, 0, 0; 0, 1, -c; 0, 0, 1]
    have hM : M.det = 1 := by simp [M, Matrix.det_fin_three]
    have hv : M.map (algebraMap K F) *ᵥ ![x, y + algebraMap K F c, 1] = ![x, y, 1] := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hev (p : MvPolynomial (Fin 3) K) :
        aeval ![x, y + algebraMap K F c, 1] (linearSubst M p) = aeval ![x, y, 1] p := by
      rw [aeval_linearSubst, hv]
    refine genus_eq_one_of_sq_eq hF h2 (hG.linearSubst M)
      (fun b hb hGb ↦ exists_aeval_pderiv_linearSubst_ne_zero (by rw [hM]; exact one_ne_zero)
        hsm hb hGb)
      (hD.linearSubst M) hx hc ?_ (by rw [hev]; exact h) hfin (by rw [hev]; exact hz)
      (by rw [hev]; exact hu) (fun P ↦ by rw [hev, neg_ord_add_algebraMap_sup]; exact hloc P)
    rw [← hgen]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | hw)
      · rw [hw]; exact IntermediateField.subset_adjoin _ _ (by simp)
      · rw [Set.mem_singleton_iff] at hw
        rw [hw]
        exact add_mem (IntermediateField.subset_adjoin _ _ (by simp))
          (IntermediateField.algebraMap_mem _ c)
    · rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | hw)
      · rw [hw]; exact IntermediateField.subset_adjoin _ _ (by simp)
      · rw [Set.mem_singleton_iff] at hw
        rw [hw]
        have h₁ : y + algebraMap K F c ∈ K⟮x, y + algebraMap K F c⟯ :=
          IntermediateField.subset_adjoin _ _ (by simp)
        simpa using sub_mem h₁ (IntermediateField.algebraMap_mem _ c)
  -- One of `x`, `y` is transcendental; swap them if necessary.
  by_cases hx : Transcendental K x
  · exact key x y G D hG hsm hD hx hgen h hz hu hloc
  have hy : Transcendental K y := by
    by_contra hy
    obtain ⟨t, ht⟩ := hF.exists_transcendental
    have hxa : IsAlgebraic K x := by simpa [Transcendental] using hx
    have hya : IsAlgebraic K y := by simpa [Transcendental] using hy
    have := IntermediateField.isAlgebraic_adjoin (K := K) (S := {x, y}) (by
      rintro _ (rfl | rfl)
      exacts [hxa.isIntegral, hya.isIntegral])
    rw [hgen] at this
    exact ht ((IntermediateField.topEquiv.isAlgebraic).isAlgebraic t)
  set Q : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
  have hQ : Q.det = -1 := by simp [Q, Matrix.det_fin_three]
  have hv : Q.map (algebraMap K F) *ᵥ ![y, x, 1] = ![x, y, 1] := by
    ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hev (p : MvPolynomial (Fin 3) K) :
      aeval ![y, x, 1] (linearSubst Q p) = aeval ![x, y, 1] p := by
    rw [aeval_linearSubst, hv]
  refine key y x _ _ (hG.linearSubst Q)
    (fun b hb hGb ↦ exists_aeval_pderiv_linearSubst_ne_zero (by rw [hQ]; norm_num) hsm hb hGb)
    (hD.linearSubst Q) hy ?_ (by rw [hev]; exact h) (by rw [hev]; exact hz) (by rw [hev]; exact hu)
    (fun P ↦ by rw [hev, sup_comm (-P.ord y ⊔ 0)]; exact hloc P)
  rw [← hgen]
  show IntermediateField.adjoin K {y, x} = IntermediateField.adjoin K {x, y}
  rw [Set.pair_comm]

end TauCeti
