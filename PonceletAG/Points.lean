module

public import PonceletAG.Theorem
public import PonceletAG.SPoint

/-! # Poncelet's closure theorem on pairs of projective points

The set `s A B C` of pairs `(X, Y)` of projective points with `A X = 0`, `B Y = 0` and
`C X Y = 0` carries the involutions `flipBPair : (X, Y) ↦ (X, Y')` and
`flipAPair : (X, Y) ↦ (X', Y)`, which swap the two pairs with the same first (resp. second)
point. These are the involutions `σB` and `σA` of the scheme `S A B C` on its closed points, so
the closure theorem `Poncelet.iterate_eq_of_iterate_eq_flip` transfers to them
(`iterate_eq_of_iterate_eq_flipPair`).
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry Order
open scoped LinearAlgebra.Projectivization

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

/-- **A line meets a nondegenerate plane conic in at most two points.** If `v₁, v₂, v₃` are
isotropic for `Q` and lie on the plane `φ = 0`, and `v₂, v₃` are both different from `v₁`
projectively, then `v₂` and `v₃` are the same projective point: otherwise the plane `φ = 0` would
be spanned by `v₁, v₂` and totally isotropic, which a nondegenerate form in dimension 3 forbids. -/
theorem QuadraticForm.mk_eq_of_isotropic (Q : QuadraticForm K M) (hQ : Q.polarBilin.Nondegenerate)
    (hM : Module.finrank K M = 3) (φ : M →ₗ[K] K) (hφ : φ ≠ 0) {v₁ v₂ v₃ : M} (h₁ : v₁ ≠ 0)
    (h₂ : v₂ ≠ 0) (h₃ : v₃ ≠ 0) (hQ₁ : Q v₁ = 0) (hQ₂ : Q v₂ = 0) (hQ₃ : Q v₃ = 0)
    (hφ₁ : φ v₁ = 0) (hφ₂ : φ v₂ = 0) (hφ₃ : φ v₃ = 0)
    (h₂₁ : Projectivization.mk K v₂ h₂ ≠ .mk K v₁ h₁)
    (h₃₁ : Projectivization.mk K v₃ h₃ ≠ .mk K v₁ h₁) :
    Projectivization.mk K v₃ h₃ = .mk K v₂ h₂ := by
  by_contra h₃₂
  have hne {u v : M} (hu : u ≠ 0) (hv : v ≠ 0)
      (h : Projectivization.mk K v hv ≠ .mk K u hu) (a : K) : a • u ≠ v :=
    fun ha ↦ h ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a, ha⟩)
  replace h₂₁ := hne h₁ h₂ h₂₁
  replace h₃₁ := hne h₁ h₃ h₃₁
  replace h₃₂ := hne h₂ h₃ h₃₂
  have hli : LinearIndependent K ![v₁, v₂] := (LinearIndependent.pair_iff' h₁).mpr h₂₁
  -- The plane `φ = 0` has dimension 2.
  have hrange : Module.finrank K (LinearMap.range φ) = 1 := by
    refine le_antisymm ((Submodule.finrank_le _).trans (by simp)) ?_
    rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    exact hφ
  have hker : Module.finrank K (LinearMap.ker φ) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    omega
  -- It is spanned by `v₁` and `v₂`.
  set U := Submodule.span K (Set.range ![v₁, v₂])
  have hU : Module.finrank K U = 2 := by simpa using finrank_span_eq_card hli
  have hUker : U = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) (hU.trans hker.symm)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact hφ₁
    · exact hφ₂
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show v₃ ∈ U by rw [hUker]; exact hφ₃)
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  have hc0 : c 0 ≠ 0 := fun h ↦ h₃₂ (c 1) (by rw [← hc, h, zero_smul, zero_add])
  have hc1 : c 1 ≠ 0 := fun h ↦ h₃₁ (c 0) (by rw [← hc, h, zero_smul, add_zero])
  -- So `v₁` and `v₂` are orthogonal, and the plane is totally isotropic.
  have h12 : QuadraticMap.polar Q v₁ v₂ = 0 := by
    have : Q v₃ = c 0 * c 1 * QuadraticMap.polar Q v₁ v₂ := by
      rw [← hc, QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hQ₁, hQ₂]
      simp only [smul_eq_mul]
      ring
    rw [hQ₃] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (mul_ne_zero hc0 hc1)
  have hiso (i j : Fin 2) : Q.polarBilin (![v₁, v₂] i) (![v₁, v₂] j) = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply]
    fin_cases i <;> fin_cases j
    · simp [QuadraticMap.polar_self, hQ₁]
    · exact h12
    · simpa [QuadraticMap.polar_comm] using h12
    · simp [QuadraticMap.polar_self, hQ₂]
  have hle : U ≤ LinearMap.BilinForm.orthogonal Q.polarBilin U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hn
    have e0 := hiso 0 j
    have e1 := hiso 1 j
    simp only [QuadraticMap.polarBilin_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1
    simp [Fin.sum_univ_two, e0, e1]
  have hrefl : Q.polarBilin.IsRefl := fun x y h ↦ by
    rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply]
  have hdim := LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl U
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot hQ, inf_bot_eq, finrank_bot, hU, hM] at hdim
  have := Submodule.finrank_mono hle
  omega

/-- A closed point of an integral scheme of dimension one has coheight one. -/
theorem AlgebraicGeometry.Scheme.coheight_eq_one_of_isClosed {X : Scheme.{u}} [IsIntegral X]
    (hdim : topologicalKrullDim X = 1) {x : X} (hx : IsClosed {x}) : coheight x = 1 := by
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

section DoubleCover

variable {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsDominant f]

/-- **The fibres of a double cover are the orbits of its involution.** Two closed points over the
same point of the base are equal or swapped by `σ`: their places restrict to the same place of the
base, so they are conjugate under the Galois group `{1, σ}`. -/
theorem eq_or_eq_of_map_eq [X.IsSeparated] [IsSeparated (X ↘ Spec (.of K))]
    [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]
    [IsFinite f] [Flat f] (hdeg : ∀ y, f.finrank y = 2)
    (σ : X ≅ X) (hσf : σ.hom ≫ f = f) (hσ : σ.hom ≠ 𝟙 X) {x x' : CodimensionOnePoint X}
    (hy : IsDiscreteValuationRing (Y.presheaf.stalk (f x))) (h : f x' = f x) :
    x' = x ∨ x' = Scheme.Iso.codimensionOnePoint σ x := by
  let _ := functionFieldAlgebra f
  have := isScalarTower_functionField (K := K) f
  have : FiniteDimensional Y.functionField X.functionField :=
    Module.finite_of_finrank_eq_succ (finrank_functionField f hdeg)
  have := isGalois_functionField (K := K) f hdeg σ hσf hσ
  -- the place of a point over `y` restricts to the place of `y`
  have key (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)] (z : CodimensionOnePoint X)
      (hz : f z = y) :
      (X.toPlace (k := K) (z : X)).restrict K Y.functionField = Y.toPlace (k := K) y := by
    subst hz
    refine (Place.eq_of_integers_le fun r hr ↦ ?_).symm
    rw [Place.mem_integers_restrict_iff, Place.mem_integers_iff_ord_nonneg]
    rw [Place.mem_integers_iff_ord_nonneg] at hr
    exact Scheme.ord_toPlace_functionFieldMap_nonneg f (z : X) r hr
  have hmem : X.toPlace (k := K) (x' : X) ∈
      MulAction.orbit (X.functionField ≃ₐ[Y.functionField] X.functionField)
        (X.toPlace (k := K) (x : X)) := by
    rw [← Place.setOf_restrict_eq_eq_orbit]
    exact (key _ x' h).trans (key _ x rfl).symm
  obtain ⟨τ, hτ⟩ := hmem
  rcases eq_one_or_eq_of_finrank_eq_two (finrank_functionField f hdeg) (functionFieldAut f σ hσf)
    (functionFieldAut_ne_one (K := K) f σ hσf hσ) τ with rfl | rfl
  · left
    refine CodimensionOnePoint.toPlace_injective (k := K) ?_
    simpa using hτ.symm
  · right
    refine CodimensionOnePoint.toPlace_injective (k := K) ?_
    simp only
    rw [toPlace_codimensionOnePoint f σ hσf]
    exact hτ.symm

end DoubleCover

end Poncelet

namespace Poncelet

open Classical in
/-- `(X, Y) ↦ (X, Y')`: the other pair with the same point `X`, if any. -/
noncomputable def flipBPair (z : s A B C) : s A B C :=
  if h : ∃ w : s A B C, w.1.1 = z.1.1 ∧ w ≠ z then h.choose else z

open Classical in
/-- `(X, Y) ↦ (X', Y)`: the other pair with the same line `Y`, if any. -/
noncomputable def flipAPair (z : s A B C) : s A B C :=
  if h : ∃ w : s A B C, w.1.2 = z.1.2 ∧ w ≠ z then h.choose else z

variable [NeZero (2 : K)] (hM : Module.finrank K M = 3) (hA : A.polarBilin.Nondegenerate)
  (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate)

omit [NeZero (2 : K)] in
include hM hB hC in
/-- At most two pairs share a point `X`. -/
theorem eq_of_fst_eq_of_ne {z w w' : s A B C} (hw : w.1.1 = z.1.1) (hw' : w'.1.1 = z.1.1)
    (hwz : w ≠ z) (hw'z : w' ≠ z) : w = w' := by
  obtain ⟨⟨X, Y⟩, hz⟩ := z
  obtain ⟨⟨X₁, Y₁⟩, h₁⟩ := w
  obtain ⟨⟨X₂, Y₂⟩, h₂⟩ := w'
  simp only at hw hw'
  subst X₁ X₂
  have hY₁ : Y₁ ≠ Y := fun h ↦ hwz (by subst h; rfl)
  have hY₂ : Y₂ ≠ Y := fun h ↦ hw'z (by subst h; rfl)
  suffices Y₂ = Y₁ by subst this; rfl
  induction X using Projectivization.ind with | h x hx
  induction Y using Projectivization.ind with | h y hy
  induction Y₁ using Projectivization.ind with | h y₁ hy₁
  induction Y₂ using Projectivization.ind with | h y₂ hy₂
  simp only [s, Set.mem_ofPred_eq, QuadraticForm.pass_mk, LinearMap.BilinMap.pass_mk] at hz h₁ h₂
  refine B.mk_eq_of_isotropic hB hM (C x)
    (fun h ↦ hx (hC.1 x fun y ↦ by simpa using LinearMap.congr_fun h y)) hy hy₁ hy₂
    hz.2.1 h₁.2.1 h₂.2.1 hz.2.2 h₁.2.2 h₂.2.2 hY₁ hY₂

omit [NeZero (2 : K)] in
include hM hA hC in
/-- At most two pairs share a line `Y`. -/
theorem eq_of_snd_eq_of_ne {z w w' : s A B C} (hw : w.1.2 = z.1.2) (hw' : w'.1.2 = z.1.2)
    (hwz : w ≠ z) (hw'z : w' ≠ z) : w = w' := by
  obtain ⟨⟨X, Y⟩, hz⟩ := z
  obtain ⟨⟨X₁, Y₁⟩, h₁⟩ := w
  obtain ⟨⟨X₂, Y₂⟩, h₂⟩ := w'
  simp only at hw hw'
  subst Y₁ Y₂
  have hX₁ : X₁ ≠ X := fun h ↦ hwz (by subst h; rfl)
  have hX₂ : X₂ ≠ X := fun h ↦ hw'z (by subst h; rfl)
  suffices X₂ = X₁ by subst this; rfl
  induction Y using Projectivization.ind with | h y hy
  induction X using Projectivization.ind with | h x hx
  induction X₁ using Projectivization.ind with | h x₁ hx₁
  induction X₂ using Projectivization.ind with | h x₂ hx₂
  simp only [s, Set.mem_ofPred_eq, QuadraticForm.pass_mk, LinearMap.BilinMap.pass_mk] at hz h₁ h₂
  refine A.mk_eq_of_isotropic hA hM (LinearMap.flip C y)
    (fun h ↦ hy (hC.2 y fun x ↦ by simpa using LinearMap.congr_fun h x)) hx hx₁ hx₂ hz.1 h₁.1
    h₂.1 hz.2.2 h₁.2.2 h₂.2.2
    hX₁ hX₂

omit [NeZero (2 : K)] in
include hM hB hC in
theorem flipBPair_eq {z w : s A B C} (hw : w.1.1 = z.1.1) (hwz : w ≠ z) :
    flipBPair A B C z = w := by
  have h : ∃ w : s A B C, w.1.1 = z.1.1 ∧ w ≠ z := ⟨w, hw, hwz⟩
  rw [flipBPair, dite_eq_left_of_eq_true (eq_true h)]
  exact eq_of_fst_eq_of_ne A B C hM hB hC h.choose_spec.1 hw h.choose_spec.2 hwz

omit [NeZero (2 : K)] in
include hM hA hC in
theorem flipAPair_eq {z w : s A B C} (hw : w.1.2 = z.1.2) (hwz : w ≠ z) :
    flipAPair A B C z = w := by
  have h : ∃ w : s A B C, w.1.2 = z.1.2 ∧ w ≠ z := ⟨w, hw, hwz⟩
  rw [flipAPair, dite_eq_left_of_eq_true (eq_true h)]
  exact eq_of_snd_eq_of_ne A B C hM hA hC h.choose_spec.1 hw h.choose_spec.2 hwz

omit [NeZero (2 : K)] in
include hM hA hC in
@[simp]
theorem flipAPair_flipAPair (z : s A B C) : flipAPair A B C (flipAPair A B C z) = z := by
  by_cases h : ∃ w : s A B C, w.1.2 = z.1.2 ∧ w ≠ z
  · have h1 : flipAPair A B C z = h.choose := by
      unfold flipAPair; exact dite_eq_left_of_eq_true (eq_true h)
    rw [h1]
    exact flipAPair_eq A B C hM hA hC h.choose_spec.1.symm h.choose_spec.2.symm
  · have h1 : flipAPair A B C z = z := by
      unfold flipAPair; exact dite_eq_right_of_eq_false (eq_false h)
    rw [h1, h1]

omit [NeZero (2 : K)] in
include hM hA hC in
theorem flipAPair_injective : Function.Injective (flipAPair A B C) :=
  Function.LeftInverse.injective (flipAPair_flipAPair A B C hM hA hC)

omit [NeZero (2 : K)] in
theorem sToA_sPt_eq_of_fst_eq [NeZero (2 : K)] {z w : s A B C} (h : z.1.1 = w.1.1) :
    sToA A B C (sPt z) = sToA A B C (sPt w) := by
  obtain ⟨⟨X, Y⟩, hz⟩ := z
  obtain ⟨⟨X', Y'⟩, hw⟩ := w
  simp only at h
  subst h
  rw [sToA_sPt, sToA_sPt]

omit [NeZero (2 : K)] in
theorem sToB_sPt_eq_of_snd_eq [NeZero (2 : K)] {z w : s A B C} (h : z.1.2 = w.1.2) :
    sToB A B C (sPt z) = sToB A B C (sPt w) := by
  obtain ⟨⟨X, Y⟩, hz⟩ := z
  obtain ⟨⟨X', Y'⟩, hw⟩ := w
  simp only at h
  subst h
  rw [sToB_sPt, sToB_sPt]

omit [NeZero (2 : K)] in
include hM in
/-- The stalks of a nondegenerate conic at its closed points are discrete valuation rings. -/
theorem isDiscreteValuationRing_stalk_conic (Q : QuadraticForm K M)
    (hQ : Q.polarBilin.Nondegenerate) [IsIntegral Q.scheme] {y : Q.scheme} (hy : IsClosed {y}) :
    IsDiscreteValuationRing (Q.scheme.presheaf.stalk y) := by
  have : Smooth (Q.scheme ↘ Spec (.of K)) := smooth_conic hM Q hQ
  have : ∀ z : Q.scheme, IsRegularLocalRing (Q.scheme.presheaf.stalk z) :=
    isRegularLocalRing_stalk_of_smooth (Q.scheme ↘ Spec (.of K))
  have h : ∀ x : CodimensionOnePoint Q.scheme,
      IsDiscreteValuationRing (Q.scheme.presheaf.stalk (x : Q.scheme)) := fun x ↦ inferInstance
  exact h ⟨y, Scheme.coheight_eq_one_of_isClosed (Q.topologicalKrullDim_scheme hM hQ) hy⟩

/-- The closed point of `S` at a pair `z`. -/
noncomputable def sCodimPt [IsIntegral (S A B C)] (hdim : topologicalKrullDim (S A B C) = 1)
    (z : s A B C) : CodimensionOnePoint (S A B C) :=
  ⟨sPt z, by exact Scheme.coheight_eq_one_of_isClosed hdim (isClosed_sPt z)⟩

theorem sCodimPt_val [IsIntegral (S A B C)] (hdim : topologicalKrullDim (S A B C) = 1)
    (z : s A B C) : (sCodimPt A B C hdim z : S A B C) = sPt z := rfl

theorem sCodimPt_injective [IsIntegral (S A B C)] (hdim : topologicalKrullDim (S A B C) = 1) :
    Function.Injective (sCodimPt A B C hdim) := fun z w h ↦ by
  have h' := congrArg Subtype.val h
  rw [sCodimPt_val, sCodimPt_val] at h'
  exact sPt_injective h'

theorem sCodimPt_surjective [IsAlgClosed K] [IsIntegral (S A B C)]
    (hdim : topologicalKrullDim (S A B C) = 1) : Function.Surjective (sCodimPt A B C hdim) :=
  fun x ↦ by
    have hdim' : ∀ y : S A B C, coheight y ≤ 1 := fun y ↦ by
      exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans hdim.le
    obtain ⟨z, hz⟩ := exists_sPt_eq x.1 (isClosed_singleton_of_coheight_le_one hdim' x)
    exact ⟨z, Subtype.ext hz⟩

section Bridge

variable [IsAlgClosed K] (hS : Smooth (S A B C ↘ Spec (.of K)))

include hM hA hB hC hS in
theorem sCodimPt_flipBPair [IsIntegral (S A B C)] (hdim : topologicalKrullDim (S A B C) = 1)
    (z : s A B C) :
    sCodimPt A B C hdim (flipBPair A B C z) = σB A B C hM hB hC (sCodimPt A B C hdim z) := by
  have := isDiscreteValuationRing_stalk A B C hS
  have := isSeparated_S A B C
  have := isIntegral_conic hM A hA
  have := isDominant_sToA A B C hM hB hC
  have := isFinite_sToA A B C hM hB hC
  have := flat_sToA A B C hM hB hC
  obtain ⟨w, hw⟩ := sCodimPt_surjective A B C hdim (σB A B C hM hB hC (sCodimPt A B C hdim z))
  have hwA : sToA A B C (sPt w) = sToA A B C (sPt z) := by
    have e : sPt w = (flipB A B C hM hB hC) (sPt z) := congrArg Subtype.val hw
    rw [e, ← Scheme.Hom.comp_apply, flipB_sToA]
  by_cases hwz : w = z
  · subst hwz
    have hdvr : IsDiscreteValuationRing
        (A.scheme.presheaf.stalk (sToA A B C (sCodimPt A B C hdim w : S A B C))) :=
      isDiscreteValuationRing_stalk_conic hM A hA (by
        change IsClosed {sToA A B C (sPt w)}
        rw [sToA_sPt]
        exact isClosed_singleton_of_section (A.pPoint_toSpecK _ _))
    have hfix : flipBPair A B C w = w := by
      unfold flipBPair
      refine dite_eq_right_of_eq_false (eq_false ?_)
      rintro ⟨w', hw'1, hw'ne⟩
      rcases eq_or_eq_of_map_eq (K := K) (sToA A B C) (finrank_sToA A B C hM hB hC)
          (flipBIso A B C hM hB hC) (flipB_sToA A B C hM hB hC) (flipB_ne_id A B C hM hB hC)
          (x := sCodimPt A B C hdim w) (x' := sCodimPt A B C hdim w') hdvr
          (sToA_sPt_eq_of_fst_eq A B C hw'1) with h | h
      · exact hw'ne (sCodimPt_injective A B C hdim h)
      · exact hw'ne (sCodimPt_injective A B C hdim (h.trans hw.symm))
    rw [hfix]
    exact hw
  · rw [flipBPair_eq A B C hM hB hC (fst_eq_of_sToA_sPt_eq hwA) hwz, hw]

include hM hA hB hC hS in
theorem sCodimPt_flipAPair [IsIntegral (S A B C)] (hdim : topologicalKrullDim (S A B C) = 1)
    (z : s A B C) :
    sCodimPt A B C hdim (flipAPair A B C z) = σA A B C hM hA hC (sCodimPt A B C hdim z) := by
  have := isDiscreteValuationRing_stalk A B C hS
  have := isSeparated_S A B C
  have := isIntegral_conic hM B hB
  have := isDominant_sToB A B C hM hA hC
  have := isFinite_sToB A B C hM hA hC
  have := flat_sToB A B C hM hA hC
  obtain ⟨w, hw⟩ := sCodimPt_surjective A B C hdim (σA A B C hM hA hC (sCodimPt A B C hdim z))
  have hwB : sToB A B C (sPt w) = sToB A B C (sPt z) := by
    have e : sPt w = (flipA A B C hM hA hC) (sPt z) := congrArg Subtype.val hw
    rw [e, ← Scheme.Hom.comp_apply, flipA_sToB]
  by_cases hwz : w = z
  · subst hwz
    have hdvr : IsDiscreteValuationRing
        (B.scheme.presheaf.stalk (sToB A B C (sCodimPt A B C hdim w : S A B C))) :=
      isDiscreteValuationRing_stalk_conic hM B hB (by
        change IsClosed {sToB A B C (sPt w)}
        rw [sToB_sPt]
        exact isClosed_singleton_of_section (B.pPoint_toSpecK _ _))
    have hfix : flipAPair A B C w = w := by
      unfold flipAPair
      refine dite_eq_right_of_eq_false (eq_false ?_)
      rintro ⟨w', hw'1, hw'ne⟩
      rcases eq_or_eq_of_map_eq (K := K) (sToB A B C) (finrank_sToB A B C hM hA hC)
          (flipAIso A B C hM hA hC) (flipA_sToB A B C hM hA hC) (flipA_ne_id A B C hM hA hC)
          (x := sCodimPt A B C hdim w) (x' := sCodimPt A B C hdim w') hdvr
          (sToB_sPt_eq_of_snd_eq A B C hw'1) with h | h
      · exact hw'ne (sCodimPt_injective A B C hdim h)
      · exact hw'ne (sCodimPt_injective A B C hdim (h.trans hw.symm))
    rw [hfix]
    exact hw
  · rw [flipAPair_eq A B C hM hA hC (snd_eq_of_sToB_sPt_eq hwB) hwz, hw]

include hM hA hB hC hS in
/-- **Poncelet's closure theorem on pairs.** If `flipAPair ∘ flipBPair` returns some pair to
itself after `n` steps, it returns every pair to itself after `n` steps. -/
theorem iterate_eq_of_iterate_eq_flipPair (n : ℕ) (z₀ : s A B C)
    (h₀ : (flipAPair A B C ∘ flipBPair A B C)^[n] z₀ = z₀) (z : s A B C) :
    (flipAPair A B C ∘ flipBPair A B C)^[n] z = z := by
  have := isIntegral_S A B C hM hA hB hC hS
  have hdim := topologicalKrullDim_S A B C hM hA hB hC
  have hsemi : Function.Semiconj (sCodimPt A B C hdim) (flipAPair A B C ∘ flipBPair A B C)
      (σA A B C hM hA hC ∘ σB A B C hM hB hC) := fun z ↦ by
    simp only [Function.comp_apply]
    rw [sCodimPt_flipAPair A B C hM hA hB hC hS, sCodimPt_flipBPair A B C hM hA hB hC hS]
  have h1 : (σA A B C hM hA hC ∘ σB A B C hM hB hC)^[n] (sCodimPt A B C hdim z₀) =
      sCodimPt A B C hdim z₀ := by
    rw [← hsemi.iterate_right n, h₀]
  have h2 := iterate_eq_of_iterate_eq_flip A B C hM hA hB hC hS n _ h1 (sCodimPt A B C hdim z)
  rw [← hsemi.iterate_right n] at h2
  exact sCodimPt_injective A B C hdim h2

end Bridge

end Poncelet
