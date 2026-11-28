module

public import PonceletAG.Scheme.LocalModel
public import PonceletAG.Scheme.ChartContainment
public import PonceletAG.Scheme.ChartChoice

/-! # Finiteness and flatness of the projections of `S`

The local model of `S 0 B C → ℙ²`, and from it: `sToA` and `sToB` are finite and flat of degree 2.
See `sketch.md` for the overall proof sketch. -/

@[expose] public section

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

/-!
### Local model of `S 0 B C → ℙ²`

The plan for `IsFinite`, `Flat` and `finrank = 2`: around every point of `ℙ²` there is an affine
open `U = Spec R` over which `S 0 B C` is `Spec R[s]/(monic quadratic)`. This is free of rank 2,
so all three properties follow by locality on the target (`isFinite_flat_finrank_of_localModel`).

The local model (`sToA_zero_localModel`) is assembled from:
1. `QuadraticForm.awayEquivChartRing`: the chart `D₊(p)` of a conic, for a linear form
   `p`, has ring `K[x]/(Q(x), p(x) - 1)`.
2. `isAffineOpen_W`, `sIdealSheaf_ideal_W`: the charts `D₊(p) × D₊(q)` of `A × B` for arbitrary
   linear forms `p`, `q`, and the ideal of `S` on them.
3. `sChartIso`, `sChartIso_hom_sChartMap`: on such a chart, `S → A` is `Spec` of the explicit
   ring map
   `K[x]/(A, p - 1) → K[x, y]/(A(x), B(y), p(x) - 1, q(y) - 1, C(x, y))`.
4. `QuadraticForm.exists_aeval_eqn_ne_zero`: over any field extending `K`, `B` does not vanish
   on the whole line `C(x, ·) = 0`.
5. `exists_localModel_ring`: solving the linear equation `C(x, y) = 0` along the line
   `y = (c × e l + s v) / v l` turns the chart ring into `R[s]/(monic quadratic)`.
-/

/-- (Core) Around every point `y` of `ℙ²` there are linear forms `p`, `q` and `g ∈ K[x]/(p - 1)`
with `y ∈ D(g)`, such that over `D(g)` all of `S 0 B C` lies in the chart `W p q`, and the chart
ring localized at `g` is `R[s]/(monic quadratic)` over `R = (K[x]/(p - 1))_g`. -/
private theorem exists_chart_localModel [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) (y : Q0(K, M).scheme) :
    ∃ (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
      (q : MvPolynomial (Fin (Module.finrank K M)) K) (_ : q.IsHomogeneous 1)
      (g : Q0(K, M).chartRing p), y ∈ (chartAwayι p hp g).opensRange ∧
      sToA 0 B C ⁻¹ᵁ (chartAwayι p hp g).opensRange ≤ sToProd 0 B C ⁻¹ᵁ W 0 B p q ∧
      ∃ (f : Polynomial (Localization.Away g)), f.Monic ∧ f.natDegree = 2 ∧
        ∃ e : Localization.Away (sChartMap 0 B C p q g) ≃+* AdjoinRoot f,
          e.toRingHom.comp (Localization.awayMap (sChartMap 0 B C p q) g) =
            algebraMap (Localization.Away g) (AdjoinRoot f) := by
  obtain ⟨k, a, l, hy⟩ := exists_chartUnit B C hM hB hC y
  have := nontrivial_of_mem_opensRange hy
  exact ⟨X k, isHomogeneous_X K k, linOfVec a, linOfVec_isHomogeneous a, _, hy,
    sToA_preimage_le_W B C hM _ _ a _ (Dvd.intro _ rfl),
    exists_localModel_ring B C hM (X k) a l⟩

/-- The local model: around every point of `ℙ²`, `S 0 B C → ℙ²` is
`Spec R[s]/(monic quadratic) → Spec R`. -/
private theorem sToA_zero_localModel [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) (y : Q0(K, M).scheme) :
    ∃ U : Q0(K, M).scheme.affineOpens, y ∈ U.val ∧
      ∃ (R : Type _) (_ : CommRing R) (f : Polynomial R), f.Monic ∧ f.natDegree = 2 ∧
        Nonempty (Arrow.mk (sToA 0 B C ∣_ U.val) ≅
          Arrow.mk (Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot f))))) := by
  obtain ⟨p, hp, q, hq, g, hy, hcont, f, hf, hdeg, e, he⟩ :=
    exists_chart_localModel B C hM hB hC y
  exact ⟨⟨_, isAffineOpen_opensRange (chartAwayι p hp g)⟩, hy, Localization.Away g,
    inferInstance, f, hf, hdeg, localModel_of_chart B C p hp q hq g hcont f e he⟩

private theorem isFinite_sToA_zero [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) :
    IsFinite (sToA 0 B C) :=
  (isFinite_flat_finrank_of_localModel _ 2 (sToA_zero_localModel B C hM hB hC)).1

theorem isFinite_sToA [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) :
    IsFinite (sToA A B C) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_sToA A B C)
    (isFinite_sToA_zero B C hM hB hC)

/-- The incidence curve over all of `ℙ²` is flat over `ℙ²`. -/
private theorem flat_sToA_zero [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) :
    Flat (sToA 0 B C) :=
  (isFinite_flat_finrank_of_localModel _ 2 (sToA_zero_localModel B C hM hB hC)).2.1

theorem flat_sToA [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) :
    Flat (sToA A B C) :=
  MorphismProperty.of_isPullback (P := @Flat) (isPullback_sToA A B C)
    (flat_sToA_zero B C hM hB hC)

/-- The incidence curve over all of `ℙ²` has degree 2 over every point of `ℙ²`. -/
private theorem finrank_sToA_zero [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) (y : Q0(K, M).scheme) :
    (sToA 0 B C).finrank y = 2 :=
  (isFinite_flat_finrank_of_localModel _ 2 (sToA_zero_localModel B C hM hB hC)).2.2 y

theorem finrank_sToA [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hB : B.polarBilin.Nondegenerate) (hC : C.Nondegenerate) (x : A.scheme) :
    (sToA A B C).finrank x = 2 := by
  have := isFinite_sToA_zero B C hM hB hC
  have := flat_sToA_zero B C hM hB hC
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_sToA A B C)]
  exact finrank_sToA_zero B C hM hB hC _

section Swap

/-! ### Swapping the factors

`S A B C ≅ S B A C.flip`, under which `sToB A B C` is `sToA B A C.flip`. -/

open TensorProduct

private theorem tEqn_flip (p q : MvPolynomial (Fin (Module.finrank K M)) K) :
    (∑ j, Algebra.TensorProduct.includeLeftRingHom (Ideal.Quotient.mk _ (X j)) *
      Algebra.TensorProduct.includeRight (Ideal.Quotient.mk _ (C.flip.linForm j)) :
        A.chartRing p ⊗[K] B.chartRing q) = tEqn A B C p q := by
  have h (a : A.chartRing p) (b : B.chartRing q) :
      Algebra.TensorProduct.includeLeftRingHom a * Algebra.TensorProduct.includeRight b =
        a ⊗ₜ[K] b := by
    simp
  simp only [tEqn, h, chartRing_mk_linForm, TensorProduct.tmul_sum, TensorProduct.sum_tmul,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [Finset.sum_comm]
  rfl

/-- The swap pulls the local equation `C.flip(y, x)` of `S B A C.flip` back to `C(x, y)`. -/
theorem prodSwap_appLE_wEqn (p : MvPolynomial (Fin (Module.finrank K M)) K)
    (hp : p.IsHomogeneous 1) (q : MvPolynomial (Fin (Module.finrank K M)) K)
    (hq : q.IsHomogeneous 1) :
    (prodSwap A B).appLE (W B A q p) (W A B p q) (prodSwap_preimage_W A B p q).ge
      (wEqn B A C.flip q hq p hp) = wEqn A B C p hp q hq := by
  rw [← wRingIso_hom_tEqn A B C p hp q hq, ← tEqn_flip A B C p q]
  refine Eq.trans ?_ (map_sum (wRingIso A B p hp q hq).hom.hom _ _).symm
  simp only [wEqn, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, wRingIso_hom_includeLeft A B p hp q hq _ (isHomogeneous_X K j),
    wRingIso_hom_includeRight A B p hp q hq _ (C.flip.linForm_isHomogeneous j), mul_comm]
  congr 1
  · exact Scheme.Hom.appLE_res_app_of_comp_eq _ (pullbackSymmetry_hom_comp_snd _ _) _ _ _ _
  · exact Scheme.Hom.appLE_res_app_of_comp_eq _ (pullbackSymmetry_hom_comp_fst _ _) _ _ _ _

/-- The ideal sheaf of `S B A C.flip` pulls back along the swap to that of `S A B C`. -/
private theorem sIdealSheaf_comap_prodSwap :
    (sIdealSheaf B A C.flip).comap (prodSwap A B) = sIdealSheaf A B C :=
  sIdealSheaf_comap_of (prodSwap A B) Prod.swap (fun _ ↦ prodSwap_preimage_W A B _ _)
    (fun _ ↦ prodSwap_appLE_wEqn A B C _ _ _ _)

/-- The swap `S A B C ⟶ S B A C.flip`. -/
noncomputable def sSwap : S A B C ⟶ S B A C.flip :=
  Scheme.IdealSheafData.subschemeMap _ _ (prodSwap A B)
    (sIdealSheaf_le_map_of (prodSwap A B) Prod.swap (fun _ ↦ prodSwap_preimage_W A B _ _)
      (fun _ ↦ prodSwap_appLE_wEqn A B C _ _ _ _))

/-- `sToB A B C` is `sToA B A C.flip` up to the swap. -/
private theorem isPullback_sToB : IsPullback (sSwap A B C) (sToB A B C) (sToA B A C.flip)
    (𝟙 B.scheme) := by
  refine CategoryTheory.IsPullback.paste_vert ?_ (isPullback_prodSwap A B)
  refine (isPullback_of_isClosedImmersion (sToProd A B C) (sToProd B A C.flip) (sSwap A B C)
    (prodSwap A B) (Scheme.IdealSheafData.subschemeMap_subschemeι ..).symm ?_).flip
  rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
  exact sIdealSheaf_comap_prodSwap A B C

end Swap

/-- The incidence curve is finite over `B`. -/
theorem isFinite_sToB [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hA : A.polarBilin.Nondegenerate) (hC : C.Nondegenerate) :
    IsFinite (sToB A B C) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_sToB A B C)
    (isFinite_sToA B A C.flip hM hA hC.flip)

/-- The incidence curve is flat over `B`. -/
theorem flat_sToB [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hA : A.polarBilin.Nondegenerate) (hC : C.Nondegenerate) :
    Flat (sToB A B C) :=
  MorphismProperty.of_isPullback (P := @Flat) (isPullback_sToB A B C)
    (flat_sToA B A C.flip hM hA hC.flip)

/-- The incidence curve has degree 2 over every point of `B`. -/
theorem finrank_sToB [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hA : A.polarBilin.Nondegenerate) (hC : C.Nondegenerate) (x : B.scheme) :
    (sToB A B C).finrank x = 2 := by
  have := isFinite_sToA B A C.flip hM hA hC.flip
  have := flat_sToA B A C.flip hM hA hC.flip
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_sToB A B C)]
  exact finrank_sToA B A C.flip hM hA hC.flip _
