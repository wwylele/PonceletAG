module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic

/-! # Kähler differentials of a free quadratic extension

Let `T` be an `R`-algebra that is free over `R` with basis `1, y`, where `y² ∈ R` and `2` is a unit
in `T`. Every element of `T` is `r₀ + r₁ y`, and `δ(r₀ + r₁ y) = r₁ mod y` is an `R`-derivation
`T → T ⧸ (y)`. Together with `y · dy = d(y²) / 2 = 0` it identifies `Ω[T⁄R] ≅ T ⧸ (y)`
(`Poncelet.kaehlerDifferentialEquivQuotient`), so the zeroth Fitting ideal of `Ω[T⁄R]`, the
ramification ideal, is `(y)` (`Poncelet.fittingIdeal_kaehlerDifferential_eq_span`). -/

@[expose] public section

namespace Poncelet

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {y : T}
  (hind : ∀ r₀ r₁ : R, algebraMap R T r₀ + algebraMap R T r₁ * y = 0 → r₀ = 0 ∧ r₁ = 0)
  (hspan : ∀ t : T, ∃ r₀ r₁ : R, t = algebraMap R T r₀ + algebraMap R T r₁ * y)

/-- The coefficient of `y` of an element `r₀ + r₁ y`. -/
noncomputable def coeffY (t : T) : R := (hspan t).choose_spec.choose

include hind in
theorem coeffY_eq {t : T} {r₀ r₁ : R}
    (ht : t = algebraMap R T r₀ + algebraMap R T r₁ * y) : coeffY hspan t = r₁ := by
  have h := (hspan t).choose_spec.choose_spec
  have := hind ((hspan t).choose - r₀) (coeffY hspan t - r₁) (by
    rw [map_sub, map_sub]
    unfold coeffY
    linear_combination h.symm.trans ht)
  exact sub_eq_zero.mp this.2

include hind in
/-- The `R`-linear map `r₀ + r₁ y ↦ r₁ mod y`. -/
noncomputable def linY : T →ₗ[R] T ⧸ Ideal.span {y} where
  toFun t := Ideal.Quotient.mk _ (algebraMap R T (coeffY hspan t))
  map_add' a b := by
    obtain ⟨a₀, a₁, rfl⟩ := hspan a
    obtain ⟨b₀, b₁, rfl⟩ := hspan b
    rw [coeffY_eq hind hspan rfl, coeffY_eq hind hspan rfl,
      coeffY_eq hind hspan (r₀ := a₀ + b₀) (r₁ := a₁ + b₁) (by simp only [map_add]; ring),
      map_add, map_add]
  map_smul' r a := by
    obtain ⟨a₀, a₁, rfl⟩ := hspan a
    rw [coeffY_eq hind hspan rfl,
      coeffY_eq hind hspan (r₀ := r * a₀) (r₁ := r * a₁)
        (by simp only [Algebra.smul_def, map_mul]; ring),
      RingHom.id_apply, map_mul, map_mul, Algebra.smul_def]
    rfl

theorem linY_apply (t : T) :
    linY hind hspan t = Ideal.Quotient.mk _ (algebraMap R T (coeffY hspan t)) := rfl

/-- The derivation `r₀ + r₁ y ↦ r₁ mod y`. -/
noncomputable def derivY (hy : ∃ c : R, y ^ 2 = algebraMap R T c) :
    Derivation R T (T ⧸ Ideal.span {y}) :=
  Derivation.mk' (linY hind hspan) fun a b ↦ by
    obtain ⟨c, hc⟩ := hy
    obtain ⟨a₀, a₁, rfl⟩ := hspan a
    obtain ⟨b₀, b₁, rfl⟩ := hspan b
    rw [linY_apply, linY_apply, linY_apply, coeffY_eq hind hspan rfl, coeffY_eq hind hspan rfl,
      coeffY_eq hind hspan (r₀ := a₀ * b₀ + c * a₁ * b₁) (r₁ := a₀ * b₁ + a₁ * b₀)
        (by simp only [map_add, map_mul]; linear_combination (algebraMap R T a₁ *
          algebraMap R T b₁) * hc)]
    simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_add]
    rw [Ideal.Quotient.eq]
    refine Ideal.mem_span_singleton.mpr ⟨-(algebraMap R T a₁ * algebraMap R T b₁) * 2, ?_⟩
    simp only [map_add, map_mul]
    ring

include hind in
theorem derivY_apply (hy : ∃ c : R, y ^ 2 = algebraMap R T c) {t : T} {r₀ r₁ : R}
    (ht : t = algebraMap R T r₀ + algebraMap R T r₁ * y) :
    derivY hind hspan hy t = Ideal.Quotient.mk _ (algebraMap R T r₁) := by
  change linY hind hspan t = _
  rw [linY_apply, coeffY_eq hind hspan ht]

include hind in
/-- **`Ω[T⁄R] ≅ T ⧸ (y)`** for `T` free over `R` with basis `1, y`, `y² ∈ R` and `2` a unit. -/
noncomputable def kaehlerDifferentialEquivQuotient (h2 : IsUnit (2 : T))
    (hy : ∃ c : R, y ^ 2 = algebraMap R T c) : Ω[T⁄R] ≃ₗ[T] T ⧸ Ideal.span {y} := by
  let D := KaehlerDifferential.D R T
  have hyD : y • D y = 0 := by
    obtain ⟨c, hc⟩ := hy
    have h : (2 : T) • (y • D y) = 0 := by
      have := D.leibniz y y
      rw [← pow_two, hc, Derivation.map_algebraMap] at this
      rw [two_smul]; exact this.symm
    exact (h2.smul_eq_zero).mp h
  let φ : Ω[T⁄R] →ₗ[T] T ⧸ Ideal.span {y} := (derivY hind hspan hy).liftKaehlerDifferential
  let ψ : T ⧸ Ideal.span {y} →ₗ[T] Ω[T⁄R] :=
    (Ideal.span {y}).liftQ (LinearMap.toSpanSingleton T _ (D y)) (by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
        LinearMap.toSpanSingleton_apply]
      exact hyD)
  have hφy : φ (D y) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D,
      derivY_apply hind hspan hy (r₀ := 0) (r₁ := 1) (by simp), map_one, map_one]
  refine LinearEquiv.ofLinearMap φ ψ ?_ ?_
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun t ↦ ?_)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.id_coe,
      id_eq, ψ, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, map_smul, hφy]
    change t • (Submodule.Quotient.mk (1 : T) : T ⧸ Ideal.span {y}) = _
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  · ext t
    obtain ⟨r₀, r₁, rfl⟩ := hspan t
    change ψ ((derivY hind hspan hy).liftKaehlerDifferential (KaehlerDifferential.D R T _)) =
      KaehlerDifferential.D R T _
    rw [Derivation.liftKaehlerDifferential_comp_D, derivY_apply hind hspan hy rfl,
      ← Ideal.Quotient.mk_eq_mk, ← Submodule.mkQ_apply]
    rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero, algebraMap_smul]
    change (Ideal.span {y}).liftQ _ _ ((Ideal.span {y}).mkQ _) = _
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
      algebraMap_smul]

include hind hspan in
/-- **The Fitting ideal of `Ω[T⁄R]` is `(y)`** for `T` free over `R` with basis `1, y`, `y² ∈ R`
and `2` a unit. -/
theorem fittingIdeal_kaehlerDifferential_eq_span [Module.Finite T Ω[T⁄R]] (h2 : IsUnit (2 : T))
    (hy : ∃ c : R, y ^ 2 = algebraMap R T c) :
    TauCeti.fittingIdeal T Ω[T⁄R] 0 = Ideal.span {y} := by
  rw [TauCeti.fittingIdeal_congr (kaehlerDifferentialEquivQuotient hind hspan h2 hy) 0]
  exact TauCeti.fittingIdeal_quotient_zero _

end Poncelet
