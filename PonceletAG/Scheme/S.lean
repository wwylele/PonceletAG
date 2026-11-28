module

public import PonceletAG.Scheme.SDef
public import PonceletAG.Scheme.Conic
public import PonceletAG.Algebra.Ring
public import PonceletAG.AlgebraicGeometry.SchemeLemma

/-! # The curve `S`

The curve `S = {(X, Y) : A X = 0, B Y = 0, C X Y = 0}`, first as a set of pairs of points of the
projective plane (`s`), then as a closed subscheme of the product `A × B` (`S`). -/

@[expose] public section

/- Throughout the file, we use K to denote the underlying field, and use `ℙ K (Fin 3 → K)` for
the projective space, or `Fin 2 → K` when restricting to an affine space. -/

variable {K : Type*} [Field K]

/- Sometimes our lemma is more general over any module. We use M in this case. Restrict the
dimension of `M` to 3 if needed -/
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/- Both conics `A` and `B` are represented by quadratic forms. Note that for `B`, the
quadratic form does NOT represent the equation of all points on the conic; instead, it represents
the equation of all *tangents*. In other words, a line $u * x + v * y + w * z = 0$ is tangent to
$B$ if and only if `B ![x, y, z] = 0` -/
variable (A B : QuadraticForm K M)

/-
To express that `Y` passes through `X`, we say `X ⬝ᵥ Y = 0` with their projective coordinates
`Fin 3 → K`. We can generalize this notion with a bilinear form `C` and say `C x y = 0`
-/
variable (C : LinearMap.BilinForm K M)

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section ProductScheme

theorem iSup_V : ⨆ k, ⨆ l, V A B k l = ⊤ := by
  refine top_le_iff.mp fun z _ ↦ ?_
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [A.iSup_basicOpen_coord]; trivial : pullback.fst A.toSpecK B.toSpecK z ∈ _)
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [B.iSup_basicOpen_coord]; trivial : pullback.snd A.toSpecK B.toSpecK z ∈ _)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, TopologicalSpace.Opens.mem_iSup.mpr ⟨l, hk, hl⟩⟩

/-- `C(x, e j)` in the chart ring of a conic. -/
theorem chartRing_mk_linForm (Q : QuadraticForm K M) (p : MvPolynomial (Fin (Module.finrank K M)) K)
    (j : Fin (Module.finrank K M)) :
    (Ideal.Quotient.mk (Ideal.span {Q.eqn, p - 1}) (C.linForm j) : Q.chartRing p) =
      ∑ i, C (Module.finBasis K M i) (Module.finBasis K M j) •
        Ideal.Quotient.mk (Ideal.span {Q.eqn, p - 1}) (X i) := by
  rw [LinearMap.BilinForm.linForm, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul]
  exact (Algebra.smul_def (R := K) (A := Q.chartRing p) _ _).symm

/-- A restriction of `wEqn p q`, expressed through any smaller charts `DA ≤ D₊(p)` and
`DB ≤ D₊(q)`. -/
private theorem wEqn_res (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)
    {U : (prodAB A B).Opens} (hU : U ≤ W A B p q)
    {DA : A.scheme.Opens} {DB : B.scheme.Opens}
    (hA : U ≤ pullback.fst A.toSpecK B.toSpecK ⁻¹ᵁ DA)
    (hB : U ≤ pullback.snd A.toSpecK B.toSpecK ⁻¹ᵁ DB)
    (hDA : DA ≤ Proj.basicOpen A.grading (Ideal.Quotient.mk _ p))
    (hDB : DB ≤ Proj.basicOpen B.grading (Ideal.Quotient.mk _ q)) :
    (prodAB A B).presheaf.map (homOfLE hU).op (wEqn A B C p hp q hq) =
      ∑ j, (pullback.fst A.toSpecK B.toSpecK).appLE DA U hA
        (A.scheme.presheaf.map (homOfLE hDA).op
        (A.ratioBy (C.linForm j) (C.linForm_isHomogeneous j) p hp)) *
        (pullback.snd A.toSpecK B.toSpecK).appLE DB U hB
        (B.scheme.presheaf.map (homOfLE hDB).op (B.ratioBy (X j) (isHomogeneous_X K j) q hq)) := by
  simp only [wEqn, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]
  congr 1
  · rw [Scheme.Hom.res_app', Scheme.Hom.res_appLE', Scheme.Hom.appLE_res']
  · rw [Scheme.Hom.res_app', Scheme.Hom.res_appLE', Scheme.Hom.appLE_res']

/-- On the overlap of two charts, the two local equations generate the same ideal. -/
private theorem span_wEqn_restrict
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)
    (p' : MvPolynomial (Fin (Module.finrank K M)) K) (hp' : p'.IsHomogeneous 1)
    (q' : MvPolynomial (Fin (Module.finrank K M)) K) (hq' : q'.IsHomogeneous 1) :
    Ideal.span {(prodAB A B).presheaf.map (homOfLE inf_le_left).op (wEqn A B C p hp q hq)} =
      Ideal.span {(prodAB A B).presheaf.map (homOfLE (inf_le_right :
        W A B p q ⊓ W A B p' q' ≤ _)).op (wEqn A B C p' hp' q' hq')} := by
  have hA : W A B p q ⊓ W A B p' q' ≤ pullback.fst A.toSpecK B.toSpecK ⁻¹ᵁ
      Proj.basicOpen A.grading (Ideal.Quotient.mk _ p * Ideal.Quotient.mk _ p') := by
    rw [Proj.basicOpen_mul]
    exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
  have hB : W A B p q ⊓ W A B p' q' ≤ pullback.snd A.toSpecK B.toSpecK ⁻¹ᵁ
      Proj.basicOpen B.grading (Ideal.Quotient.mk _ q * Ideal.Quotient.mk _ q') := by
    rw [Proj.basicOpen_mul]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  have hAk := (Proj.basicOpen_mul A.grading (Ideal.Quotient.mk _ p)
    (Ideal.Quotient.mk _ p')).trans_le inf_le_left
  have hAk' := (Proj.basicOpen_mul A.grading (Ideal.Quotient.mk _ p)
    (Ideal.Quotient.mk _ p')).trans_le inf_le_right
  have hBl := (Proj.basicOpen_mul B.grading (Ideal.Quotient.mk _ q)
    (Ideal.Quotient.mk _ q')).trans_le inf_le_left
  have hBl' := (Proj.basicOpen_mul B.grading (Ideal.Quotient.mk _ q)
    (Ideal.Quotient.mk _ q')).trans_le inf_le_right
  rw [wEqn_res A B C p hp q hq inf_le_left hA hB hAk hBl,
    wEqn_res A B C p' hp' q' hq' inf_le_right hA hB hAk' hBl']
  have hu : IsUnit
      ((pullback.fst A.toSpecK B.toSpecK).appLE _ _ hA
        (A.scheme.presheaf.map (homOfLE hAk).op (A.ratioBy p' hp' p hp)) *
      (pullback.snd A.toSpecK B.toSpecK).appLE _ _ hB
        (B.scheme.presheaf.map (homOfLE hBl).op (B.ratioBy q' hq' q hq))) := by
    refine IsUnit.of_mul_eq_one
      ((pullback.fst A.toSpecK B.toSpecK).appLE _ _ hA
        (A.scheme.presheaf.map (homOfLE hAk').op (A.ratioBy p hp p' hp')) *
      (pullback.snd A.toSpecK B.toSpecK).appLE _ _ hB
        (B.scheme.presheaf.map (homOfLE hBl').op (B.ratioBy q hq q' hq'))) ?_
    rw [mul_mul_mul_comm, ← map_mul ((pullback.fst A.toSpecK B.toSpecK).appLE _ _ hA).hom,
      ← map_mul ((pullback.snd A.toSpecK B.toSpecK).appLE _ _ hB).hom,
      A.ratioBy_mul_ratioBy p hp p' hp', B.ratioBy_mul_ratioBy q hq q' hq', map_one, map_one,
      one_mul]
  refine Eq.trans ?_ (Ideal.span_singleton_mul_left_unit hu _)
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [A.ratioBy_mul _ _ p hp p' hp' hAk hAk', B.ratioBy_mul _ _ q hq q' hq' hBl hBl', map_mul,
    map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- On the overlap of two coordinate charts, the two local equations generate the same ideal. -/
private theorem span_vEqn_restrict (k l k' l' : Fin (Module.finrank K M)) :
    Ideal.span {(prodAB A B).presheaf.map (homOfLE inf_le_left).op (vEqn A B C k l)} =
      Ideal.span {(prodAB A B).presheaf.map (homOfLE inf_le_right).op (vEqn A B C k' l')} :=
  span_wEqn_restrict A B C ..

/-- On each chart, the ideal sheaf is generated by the local equation. -/
theorem sIdealSheaf_ideal_V (k l : Fin (Module.finrank K M)) :
    (sIdealSheaf A B C).ideal ⟨V A B k l, isAffineOpen_V A B k l⟩ =
      Ideal.span {vEqn A B C k l} := by
  apply le_antisymm
  · refine (iInf_le _ k).trans ((iInf_le _ l).trans ?_)
    intro x hx
    rw [Ideal.mem_comap] at hx
    have hle : V A B k l ≤ V A B k l ⊓ V A B k l := le_inf le_rfl le_rfl
    have hid : ∀ (i : V A B k l ⊓ V A B k l ⟶ V A B k l) (y : Γ(prodAB A B, V A B k l)),
        (prodAB A B).presheaf.map (homOfLE hle).op ((prodAB A B).presheaf.map i.op y) = y := by
      intro i y
      rw [← CommRingCat.comp_apply, ← Functor.map_comp,
        Subsingleton.elim (i.op ≫ (homOfLE hle).op) (𝟙 _), CategoryTheory.Functor.map_id]
      rfl
    have := Ideal.mem_map_of_mem ((prodAB A B).presheaf.map (homOfLE hle).op).hom hx
    rw [Ideal.map_span, Set.image_singleton] at this
    rwa [hid, hid] at this
  · refine le_iInf₂ fun k' l' ↦ ?_
    have := span_vEqn_restrict A B C k l k' l'
    rw [← this, ← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton]

/-- On any chart `W p q`, the ideal sheaf is generated by the local equation. -/
theorem sIdealSheaf_ideal_W (p : MvPolynomial (Fin (Module.finrank K M)) K)
    (hp : p.IsHomogeneous 1) (q : MvPolynomial (Fin (Module.finrank K M)) K)
    (hq : q.IsHomogeneous 1) :
    (sIdealSheaf A B C).ideal ⟨W A B p q, isAffineOpen_W A B p hp q hq⟩ =
      Ideal.span {wEqn A B C p hp q hq} := by
  rw [(isAffineOpen_W A B p hp q hq).ideal_ext_iff]
  intro x hx
  have : x ∈ ⨆ k, ⨆ l, V A B k l := by rw [iSup_V]; trivial
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp this
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hk
  have hD : IsAffineOpen (W A B p q ⊓ V A B k l) :=
    (isAffineOpen_W A B p hp q hq).inf (isAffineOpen_V A B k l)
  have e₁ := (sIdealSheaf A B C).map_ideal (U := ⟨_, hD⟩)
    (V := ⟨W A B p q, isAffineOpen_W A B p hp q hq⟩) (inf_le_left (b := V A B k l))
  have e₂ := (sIdealSheaf A B C).map_ideal (U := ⟨_, hD⟩)
    (V := ⟨V A B k l, isAffineOpen_V A B k l⟩) (inf_le_right (a := W A B p q))
  rw [sIdealSheaf_ideal_V, Ideal.map_span, Set.image_singleton] at e₂
  replace e₂ := (span_wEqn_restrict A B C p hp q hq (X k) (isHomogeneous_X K k) (X l)
    (isHomogeneous_X K l)).trans e₂
  have hg := (prodAB A B).presheaf.germ_res (homOfLE (inf_le_left :
    W A B p q ⊓ V A B k l ≤ W A B p q)) x ⟨hx, hl⟩
  rw [← hg, CommRingCat.hom_comp, ← Ideal.map_map, ← Ideal.map_map]
  refine congrArg (Ideal.map _) (e₁.trans (e₂.symm.trans ?_))
  rw [Ideal.map_span, Set.image_singleton]

/-- The swap `A × B ⟶ B × A`. -/
noncomputable abbrev prodSwap : prodAB A B ⟶ prodAB B A :=
  (pullbackSymmetry A.toSpecK B.toSpecK).hom

theorem prodSwap_preimage_W (p q : MvPolynomial (Fin (Module.finrank K M)) K) :
    prodSwap A B ⁻¹ᵁ W B A q p = W A B p q := by
  simp only [Scheme.Hom.preimage_inf, ← Scheme.Hom.comp_preimage, pullbackSymmetry_hom_comp_fst,
    pullbackSymmetry_hom_comp_snd]
  exact inf_comm _ _

instance : IsAffineHom (prodSwap A B) := inferInstance

/-- The swap is the base change of `𝟙 B` along `snd`, `fst`. -/
theorem isPullback_prodSwap :
    IsPullback (prodSwap A B) (pullback.snd A.toSpecK B.toSpecK)
      (pullback.fst B.toSpecK A.toSpecK) (𝟙 B.scheme) :=
  IsPullback.of_horiz_isIso ⟨by simp⟩

end ProductScheme
