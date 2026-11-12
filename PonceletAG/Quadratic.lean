module

public import PonceletAG.Polynomial

/-! # Conics as schemes

A quadratic form `Q` on a 3-dimensional space gives the conic `Proj K[x]/(Q)`. This file sets up
its coordinate ring and grading, the inclusion into `ℙ²` (`QuadraticForm.toZero`), the ratios
`q / p` of linear forms on the charts `D₊(p)`, and the chart rings `K[x]/(Q, p - 1)`. -/

@[expose] public section

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

open DirectSum in
noncomputable def DirectSum.mapAlgHom {ι R A B : Type*} [DecidableEq ι] [AddMonoid ι]
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    (f : A →ₐ[R] B) (hf : ∀ i, ∀ x ∈ 𝒜 i, f x ∈ ℬ i) :
    (⨁ i, 𝒜 i) →ₐ[R] ⨁ i, ℬ i :=
  DirectSum.toAlgebra R _ (fun i ↦ (lof R ι (fun i ↦ ℬ i) i).comp
      ((f.toLinearMap.comp (𝒜 i).subtype).codRestrict (ℬ i) fun x ↦ hf i x x.2))
    (by
      rw [DirectSum.one_def, ← lof_eq_of R]
      exact congrArg (lof R ι (fun i ↦ ℬ i) 0) (Subtype.ext (map_one f)))
    (by
      intro i j a b
      simp only [LinearMap.comp_apply, lof_eq_of, DirectSum.of_mul_of]
      exact congrArg _ (Subtype.ext (map_mul f (a : A) (b : A))))

set_option backward.isDefEq.respectTransparency false in
open DirectSum in
@[simp]
theorem DirectSum.mapAlgHom_apply {ι R A B : Type*} [DecidableEq ι] [AddMonoid ι]
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    (f : A →ₐ[R] B) (hf : ∀ i, ∀ x ∈ 𝒜 i, f x ∈ ℬ i)
    (x : ⨁ i, 𝒜 i) (i : ι) :
    mapAlgHom 𝒜 ℬ f hf x i = f (x i) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j y =>
    rw [mapAlgHom, toAlgebra_apply, toSemiring_of]
    by_cases h : j = i
    · subst h
      simp [lof_eq_of]
    · simp only [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, lof_eq_of]
      rw [of_eq_of_ne _ _ _ (Ne.symm h), of_eq_of_ne _ _ _ (Ne.symm h)]
      simp
  | add x y hx hy => simp [hx, hy]

open DirectSum in
@[simp]
theorem DirectSum.mapAlgHom_of {ι R A B : Type*} [DecidableEq ι] [AddMonoid ι]
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    (f : A →ₐ[R] B) (hf : ∀ i, ∀ x ∈ 𝒜 i, f x ∈ ℬ i) (i : ι) (x : 𝒜 i) :
    mapAlgHom 𝒜 ℬ f hf (of _ i x) = of _ i ⟨f x, hf i x x.2⟩ := by
  rw [mapAlgHom, toAlgebra_apply]
  erw [toSemiring_of]
  rfl

open DirectSum in
@[simp]
theorem DirectSum.coeAlgHom_comp_mapAlgHom {ι R A B : Type*} [DecidableEq ι] [AddMonoid ι]
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B)
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    (f : A →ₐ[R] B) (hf : ∀ i, ∀ x ∈ 𝒜 i, f x ∈ ℬ i) :
    (coeAlgHom ℬ).comp (mapAlgHom 𝒜 ℬ f hf) = f.comp (coeAlgHom 𝒜) := by
  apply algHom_ext
  intro i x
  simp

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible]
noncomputable def GradedAlgebra.quotient {ι R A : Type*} [DecidableEq ι]
    [AddMonoid ι] [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ι → Submodule R A)
    [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜) :
    GradedAlgebra (fun i ↦ (𝒜 i).map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap) := by
  let : SetLike.GradedMonoid (fun i ↦ (𝒜 i).map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap) := {
    one_mem := by
      rw [Submodule.mem_map]
      use 1
      simpa using SetLike.GradedOne.one_mem
    mul_mem i j gi gj hi hj := by
      rw [Submodule.mem_map] at ⊢ hi hj
      obtain ⟨a, ha, rfl⟩ := hi
      obtain ⟨b, hb, rfl⟩ := hj
      refine ⟨a * b, SetLike.GradedMul.mul_mem ha hb, ?_⟩
      simp_rw [AlgHom.toLinearMap_apply, ← map_mul]
  }
  refine GradedAlgebra.ofAlgHom _
    (Ideal.Quotient.liftₐ I.toIdeal
      ((DirectSum.mapAlgHom _ _ (Ideal.Quotient.mkₐ R I.toIdeal) ?_).comp
        (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom) ?_) ?_ ?_
  · intro i x hx
    rw [Submodule.mem_map]
    use x
    simpa using hx
  · intro x hx
    ext i
    suffices (DirectSum.decompose 𝒜 x i).val ∈ I by simpa [Ideal.Quotient.eq_zero_iff_mem]
    exact I.isHomogeneous i hx
  · ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨x, rfl⟩
    have := DFunLike.congr_fun (DirectSum.coeAlgHom_comp_mapAlgHom 𝒜
      (fun i ↦ (𝒜 i).map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap)
      (Ideal.Quotient.mkₐ R I.toIdeal) fun _ _ hx ↦ Submodule.mem_map_of_mem hx)
      (DirectSum.decompose 𝒜 x)
    have h2 : DirectSum.coeAlgHom 𝒜 (DirectSum.decompose 𝒜 x) = x :=
      DirectSum.Decomposition.left_inv x
    simp only [AlgHom.comp_apply, h2] at this
    simpa using this
  · intro i ⟨x, hx⟩
    rw [Submodule.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    ext j
    by_cases! h : i = j
    · subst h
      simp [DirectSum.decompose_of_mem_same _ hy]
    · simp [DirectSum.decompose_of_mem _ hy, DirectSum.of_eq_of_ne _ _ _ h.symm]

/-- The zero quadratic form on `M` over `K`. Its scheme is the whole projective space `ℙ(M)`. -/
notation "Q0(" K ", " M ")" => (0 : QuadraticForm K M)

set_option backward.isDefEq.respectTransparency.types false in
theorem AlgebraicGeometry.Proj.ΓSpecIso_inv_basicOpenToSpec_app_top {σ A : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) :
    (Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenToSpec 𝒜 f).app ⊤ =
      Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv := by
  rw [Proj.basicOpenToSpec_app_top]
  exact Iso.inv_hom_id_assoc _ _

namespace QuadraticForm

variable (Q : QuadraticForm K M)

/-- The upper triangular coefficients of a quadratic form `Q` with respect to the basis:
`Q (∑ i, x i • e i) = ∑ i, ∑ j, quadCoeff Q i j * x i * x j`. -/
noncomputable def quadCoeff (i j : Fin (Module.finrank K M)) : K :=
  if i = j then Q (Module.finBasis K M i)
  else if i < j then QuadraticMap.polar Q (Module.finBasis K M i) (Module.finBasis K M j)
  else 0

@[simp]
theorem quadCoeff_zero (i j : Fin (Module.finrank K M)) :
    Q0(K, M).quadCoeff i j = 0 := by
  simp [quadCoeff, QuadraticMap.polar]

noncomputable def eqn : MvPolynomial (Fin (Module.finrank K M)) K :=
  ∑ i, ∑ j, MvPolynomial.C (Q.quadCoeff i j) * X i * X j

@[simp]
theorem eqn_zero : Q0(K, M).eqn = 0 := by simp [eqn]

noncomputable def ideal : Ideal (MvPolynomial (Fin (Module.finrank K M)) K) :=
  Ideal.span {Q.eqn}

@[simp]
theorem ideal_zero : Q0(K, M).ideal = 0 := by simp [ideal]

theorem ideal_isHomogeneous :
    Q.ideal.IsHomogeneous (homogeneousSubmodule _ K) := by
  have hX := isHomogeneous_X (σ := Fin (Module.finrank K M)) K
  have hC := isHomogeneous_C (σ := Fin (Module.finrank K M)) (R := K)
  apply Ideal.homogeneous_span
  intro h rfl
  refine ⟨2, IsHomogeneous.sum _ _ _ fun i _ ↦
    IsHomogeneous.sum _ _ _ fun j _ ↦ ?_⟩
  simpa using ((hC _).mul (hX _)).mul (hX _)

abbrev Ring := MvPolynomial (Fin (Module.finrank K M)) K ⧸ Q.ideal

noncomputable def grading (d : ℕ) : Submodule K Q.Ring :=
  (homogeneousSubmodule _ K d).map (Ideal.Quotient.mkₐ K Q.ideal).toLinearMap

instance : SetLike.GradedMonoid Q.grading where
  one_mem := ⟨1, isHomogeneous_one _ _, by simp⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, ha.mul hb, by simp⟩

noncomputable
def homoIdeal : HomogeneousIdeal (homogeneousSubmodule (Fin (Module.finrank K M)) K) where
  __ := Q.ideal
  is_homogeneous' := Q.ideal_isHomogeneous

@[simp]
theorem toIdeal_homoIdeal : Q.homoIdeal.toIdeal = Q.ideal := rfl

noncomputable instance : GradedAlgebra Q.grading :=
  GradedAlgebra.quotient _ Q.homoIdeal

noncomputable abbrev scheme : Scheme :=
  Proj Q.grading

/-- The structure morphism of the conic to `Spec K`. -/
noncomputable abbrev toSpecK : Q.scheme ⟶ Spec ↧K :=
  Proj.toSpecZero Q.grading ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Q.grading 0)))

/-- The coordinate `x k` is homogeneous of degree 1 in the coordinate ring of a conic. -/
theorem X_mem_grading (k : Fin (Module.finrank K M)) :
    Ideal.Quotient.mk Q.ideal (X k) ∈ Q.grading 1 :=
  Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ K Q.ideal).toLinearMap)
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X K k))

/-- The coordinate `x k` as an element of the coordinate ring. -/
noncomputable abbrev coord (k : Fin (Module.finrank K M)) : Q.Ring := Ideal.Quotient.mk _ (X k)

theorem coord_mul_mem (k k' : Fin (Module.finrank K M)) :
    Q.coord k * Q.coord k' ∈ Q.grading 2 :=
  SetLike.mul_mem_graded (Q.X_mem_grading k) (Q.X_mem_grading k')

theorem lin_mem (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1) :
    (Ideal.Quotient.mk Q.ideal p) ∈ Q.grading 1 :=
  Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ K Q.ideal).toLinearMap)
    ((mem_homogeneousSubmodule _ _).mpr hp)

/-- The coordinates generate the coordinate ring over its degree-0 part. -/
theorem adjoin_coord : Algebra.adjoin (Q.grading 0) (Set.range Q.coord) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk Q.ideal (MvPolynomial.C a) ∈ Q.grading 0 :=
      Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ K Q.ideal).toLinearMap)
        ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_C _ a))
    exact Subalgebra.algebraMap_mem _ (⟨_, this⟩ : Q.grading 0)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p k hp =>
    rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)

instance : Algebra.FiniteType (Q.grading 0) Q.Ring := by
  classical
  exact ⟨⟨Finset.univ.image Q.coord,
    by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Q.adjoin_coord]⟩⟩

/-- The charts `D₊(x k)` cover the conic. -/
theorem iSup_basicOpen_coord : ⨆ k, Proj.basicOpen Q.grading (Q.coord k) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun k ↦ ⟨1, Q.X_mem_grading k⟩) Q.adjoin_coord

/-- The degree-0 part of the coordinate ring is just `K`. -/
theorem algebraMap_grading_zero_surjective :
    Function.Surjective (algebraMap K (Q.grading 0)) := by
  rintro ⟨_, p, hp, rfl⟩
  rw [SetLike.mem_coe, homogeneousSubmodule_zero, Submodule.mem_one] at hp
  obtain ⟨r, rfl⟩ := hp
  exact ⟨r, Subtype.ext (Ideal.Quotient.mk_algebraMap ..).symm⟩

/-- `Spec` of the degree-0 part is a closed point of `Spec K`; with this, `Q.toSpecK` is proper
by instance search. -/
instance : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap K (Q.grading 0)))) :=
  IsClosedImmersion.spec_of_surjective _ Q.algebraMap_grading_zero_surjective

example : IsProper Q.toSpecK := inferInstance
example : IsSeparated Q.toSpecK := inferInstance

/-- For linear forms `q` and `p`, the function `q / p` on the chart `D₊(p)` of a conic. -/
noncomputable def ratioBy (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1) :
    Γ(Q.scheme, Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p)) :=
  Proj.awayToSection Q.grading _
    (Away.mk Q.grading (Q.lin_mem p hp) 1 (Ideal.Quotient.mk Q.ideal q)
      (by rw [one_smul]; exact Q.lin_mem q hq))

/-- For a linear form `p`, the function `p / x k` on the chart `D₊(x k)` of a conic. -/
noncomputable abbrev ratio (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (k : Fin (Module.finrank K M)) :
    Γ(Q.scheme, Proj.basicOpen Q.grading (Ideal.Quotient.mk _ (X k))) :=
  Q.ratioBy p hp (X k) (isHomogeneous_X K k)

theorem lin_mul_mem (p p' : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (hp' : p'.IsHomogeneous 1) :
    Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p' ∈ Q.grading 2 :=
  SetLike.mul_mem_graded (Q.lin_mem p hp) (Q.lin_mem p' hp')

/-- Restricting `q / p` to `D₊(p * p')` gives `(q * p') / (p * p')`. -/
theorem ratioBy_restrict (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (p' : MvPolynomial (Fin (Module.finrank K M)) K) (hp' : p'.IsHomogeneous 1) (h) :
    Q.scheme.presheaf.map (homOfLE h).op (Q.ratioBy q hq p hp) =
      Proj.awayToSection Q.grading (Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p')
        (Away.mk Q.grading (Q.lin_mul_mem p p' hp hp') 1
          (Ideal.Quotient.mk _ q * Ideal.Quotient.mk _ p')
          (by simpa using Q.lin_mul_mem q p' hq hp')) := by
  have := congr($(Proj.awayMap_awayToSection Q.grading (Q.lin_mem p' hp')
    (x := Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p') rfl).hom
    (Away.mk Q.grading (Q.lin_mem p hp) 1 (Ideal.Quotient.mk _ q) (by
      rw [one_smul]; exact Q.lin_mem q hq)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  rw [ratioBy, ← this, awayMap_mk]
  simp

/-- Restricting `q / p'` to `D₊(p * p')` gives `(q * p) / (p * p')`. -/
theorem ratioBy_restrict' (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (p' : MvPolynomial (Fin (Module.finrank K M)) K) (hp' : p'.IsHomogeneous 1) (h) :
    Q.scheme.presheaf.map (homOfLE h).op (Q.ratioBy q hq p' hp') =
      Proj.awayToSection Q.grading (Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p')
        (Away.mk Q.grading (Q.lin_mul_mem p p' hp hp') 1
          (Ideal.Quotient.mk _ q * Ideal.Quotient.mk _ p)
          (by simpa using Q.lin_mul_mem q p hq hp)) := by
  have := congr($(Proj.awayMap_awayToSection Q.grading (Q.lin_mem p hp)
    (x := Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p') (mul_comm _ _)).hom
    (Away.mk Q.grading (Q.lin_mem p' hp') 1 (Ideal.Quotient.mk _ q) (by
      rw [one_smul]; exact Q.lin_mem q hq)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  rw [ratioBy, ← this, awayMap_mk]
  simp

theorem away_mul_eq {u u' : Q.Ring} (hu : u * u' ∈ Q.grading 2) (a : Q.Ring) (ha ha' h) :
    Away.mk Q.grading hu 1 (a * u') ha =
      Away.mk Q.grading hu 1 (u' * u') h * Away.mk Q.grading hu 1 (a * u) ha' := by
  ext
  simp only [Away.val_mk, val_mul, Localization.mk_mul, pow_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

theorem away_unit {u u' : Q.Ring} (hu : u * u' ∈ Q.grading 2) (h h') :
    Away.mk Q.grading hu 1 (u' * u') h * Away.mk Q.grading hu 1 (u * u) h' = 1 := by
  ext
  simp only [Away.val_mk, val_mul, val_one, Localization.mk_mul, pow_one, ← Localization.mk_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

/-- On `D₊(p * p')`: `q / p = (p' / p) * (q / p')`. -/
theorem ratioBy_mul (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (p' : MvPolynomial (Fin (Module.finrank K M)) K) (hp' : p'.IsHomogeneous 1)
    (h : Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p') ≤
      Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p))
    (h' : Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p') ≤
      Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p')) :
    Q.scheme.presheaf.map (homOfLE h).op (Q.ratioBy q hq p hp) =
      Q.scheme.presheaf.map (homOfLE h).op (Q.ratioBy p' hp' p hp) *
      Q.scheme.presheaf.map (homOfLE h').op (Q.ratioBy q hq p' hp') := by
  rw [ratioBy_restrict (hp' := hp'), ratioBy_restrict (hp' := hp'), ratioBy_restrict' (hp := hp)]
  exact (congrArg _ (Q.away_mul_eq _ _ _ _ _)).trans (map_mul _ _ _)

/-- On `D₊(p * p')`: `(p' / p) * (p / p') = 1`. -/
theorem ratioBy_mul_ratioBy
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)
    (p' : MvPolynomial (Fin (Module.finrank K M)) K) (hp' : p'.IsHomogeneous 1)
    (h : Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p') ≤
      Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p))
    (h' : Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p * Ideal.Quotient.mk Q.ideal p') ≤
      Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p')) :
    Q.scheme.presheaf.map (homOfLE h).op (Q.ratioBy p' hp' p hp) *
      Q.scheme.presheaf.map (homOfLE h').op (Q.ratioBy p hp p' hp') = 1 := by
  rw [ratioBy_restrict (hp' := hp'), ratioBy_restrict' (hp := hp)]
  exact (map_mul _ _ _).symm.trans ((congrArg _ (Q.away_unit _ _ _)).trans (map_one _))

noncomputable def ringFromZero : Q0(K, M).grading →+*ᵍ Q.grading where
  __ := Ideal.quotientMap _ (RingHom.id _) (by simp)
  map_mem {i x} hx := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    unfold grading at hx ⊢
    simp only [Submodule.mem_map, mem_homogeneousSubmodule, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk] at hx
    obtain ⟨y, hy, h⟩ := hx
    simp only [Ideal.quotientMap_mk, RingHom.id_apply, Submodule.mem_map, mem_homogeneousSubmodule,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
    refine ⟨y, hy, ?_⟩
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ⊢ h
    exact mem_of_le_of_mem (by simp) h

theorem irrelevant_le_map_ringFromZero :
    HomogeneousIdeal.irrelevant Q.grading ≤
      (HomogeneousIdeal.irrelevant Q0(K, M).grading).map Q.ringFromZero := by
  rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map,
    HomogeneousIdeal.toIdeal_irrelevant_le]
  rintro i hi _ ⟨y, hy, rfl⟩
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem
    Q0(K, M).grading hi ⟨y, hy, rfl⟩)

/-- The inclusion of the conic `Q` into the projective space `Q0(K, M).scheme`. -/
noncomputable def toZero : Q.scheme ⟶ Q0(K, M).scheme :=
  Proj.map Q.ringFromZero Q.irrelevant_le_map_ringFromZero

@[simp]
theorem ringFromZero_mk (p : MvPolynomial (Fin (Module.finrank K M)) K) :
    Q.ringFromZero (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p :=
  Ideal.quotientMap_mk (H := by simp) ..

theorem ringFromZero_algebraMap (x : K) :
    Q.ringFromZero (algebraMap K Q0(K, M).Ring x) = algebraMap K Q.Ring x := by
  rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap]
  exact Q.ringFromZero_mk _

set_option backward.isDefEq.respectTransparency false in
/-- `toZero` is a morphism over `Spec K`. -/
@[reassoc (attr := simp)]
theorem toZero_toSpecK : Q.toZero ≫ Q0(K, M).toSpecK = Q.toSpecK := by
  refine (Proj.mapAffineOpenCover _ Q.irrelevant_le_map_ringFromZero).openCover.hom_ext _ _
    fun s ↦ ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f, toZero]
  rw [Proj.awayι_comp_map_assoc _ _ _ _ s.2.2, Proj.awayι_toSpecZero_assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  exact congrArg HomogeneousLocalization.mk (NumDenSameDeg.ext _ rfl
    (Q.ringFromZero_algebraMap x) (map_one Q.ringFromZero))

/-- `toZero` maps `D₊(x k)` of `Q` into `D₊(x k)` of the projective space. -/
theorem toZero_preimage_basicOpen (k : Fin (Module.finrank K M)) :
    Q.toZero ⁻¹ᵁ Proj.basicOpen Q0(K, M).grading
      (Q0(K, M).coord k) = Proj.basicOpen Q.grading (Q.coord k) := by
  rw [toZero, Proj.map_preimage_basicOpen, ringFromZero_mk]

/-- `toZero` pulls `p / x k` back to `p / x k`. -/
theorem toZero_appLE_ratio (p : MvPolynomial (Fin (Module.finrank K M)) K)
    (hp : p.IsHomogeneous 1) (k : Fin (Module.finrank K M)) (e) :
    Q.toZero.appLE (Proj.basicOpen Q0(K, M).grading
        (Q0(K, M).coord k)) (Proj.basicOpen Q.grading (Q.coord k)) e
      (Q0(K, M).ratio p hp k) = Q.ratio p hp k := by
  have := congr($(Proj.awayToSection_comp_appLE Q.ringFromZero Q.irrelevant_le_map_ringFromZero
    (Q0(K, M).X_mem_grading k)).hom
    (Away.mk Q0(K, M).grading (Q0(K, M).X_mem_grading k) 1
      (Ideal.Quotient.mk _ p) (by rw [one_smul]; exact Q0(K, M).lin_mem p hp)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Away.map_mk] at this
  exact this

/-- `toZero` is affine: the preimage of each chart `D₊(x k)` is the affine chart `D₊(x k)`. -/
instance : IsAffineHom Q.toZero := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x ↦ ?_
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (by rw [Q0(K, M).iSup_basicOpen_coord]; trivial : x ∈ _)
  refine ⟨_, hk, Proj.isAffineOpen_basicOpen _ _ (Q0(K, M).X_mem_grading k) one_pos, ?_⟩
  rw [Q.toZero_preimage_basicOpen]
  exact Proj.isAffineOpen_basicOpen _ _ (Q.X_mem_grading k) one_pos

section ChartRing

/-! ### Affine charts of a conic

For a linear form `p`, the chart `D₊(p)` of the conic `Q` is `Spec` of the dehomogenized ring
`K[x]/(Q(x), p(x) - 1)` (`awayEquivChartRing`). -/

/-- The dehomogenized coordinate ring of the conic `Q` on the chart `p ≠ 0`, where `p` is a
linear form. -/
abbrev chartRing (p : MvPolynomial (Fin (Module.finrank K M)) K) : Type _ :=
  MvPolynomial (Fin (Module.finrank K M)) K ⧸ Ideal.span {Q.eqn, p - 1}

theorem eqn_isHomogeneous : Q.eqn.IsHomogeneous 2 := by
  have hX := isHomogeneous_X (σ := Fin (Module.finrank K M)) K
  have hC := isHomogeneous_C (σ := Fin (Module.finrank K M)) (R := K)
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  simpa using ((hC _).mul (hX _)).mul (hX _)

theorem mk_mem_grading {d : ℕ} {f : MvPolynomial (Fin (Module.finrank K M)) K}
    (hf : f.IsHomogeneous d) : Ideal.Quotient.mk Q.ideal f ∈ Q.grading d :=
  Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ K Q.ideal).toLinearMap)
    ((mem_homogeneousSubmodule _ _).mpr hf)

variable (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1)

theorem ideal_le_chartIdeal : Q.ideal ≤ Ideal.span {Q.eqn, p - 1} :=
  Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

theorem chartRing_mk_p : (Ideal.Quotient.mk (Ideal.span {Q.eqn, p - 1}) p) = 1 := by
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

/-- `a / pⁿ ↦ a`. -/
noncomputable def toChartRing : Away Q.grading (Ideal.Quotient.mk Q.ideal p) →+* Q.chartRing p :=
  (IsLocalization.Away.lift (Ideal.Quotient.mk Q.ideal p)
    (g := Ideal.Quotient.factor (Q.ideal_le_chartIdeal p)) (by
      rw [Ideal.Quotient.factor_mk, Q.chartRing_mk_p]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away (Ideal.Quotient.mk Q.ideal p)))

theorem toChartRing_mk (n : ℕ) (f : MvPolynomial (Fin (Module.finrank K M)) K) (hf) :
    Q.toChartRing p (Away.mk Q.grading (Q.lin_mem p hp) n (Ideal.Quotient.mk _ f) hf) =
      Ideal.Quotient.mk _ f := by
  rw [toChartRing, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [Ideal.Quotient.factor_mk, Q.chartRing_mk_p]

/-- `x i ↦ x i / p`. -/
noncomputable def ofChartPoly :
    MvPolynomial (Fin (Module.finrank K M)) K →+* Away Q.grading (Ideal.Quotient.mk Q.ideal p) :=
  eval₂Hom ((algebraMap (Q.grading 0) _).comp (algebraMap K (Q.grading 0)))
    fun i ↦ Away.mk Q.grading (Q.lin_mem p hp) 1 (Ideal.Quotient.mk _ (X i))
      (by rw [one_smul]; exact Q.X_mem_grading i)

/-- A homogeneous `f` of degree `d` is sent to `f / p ^ d`. -/
theorem ofChartPoly_of_isHomogeneous {d : ℕ} {f : MvPolynomial (Fin (Module.finrank K M)) K}
    (hf : f.IsHomogeneous d) :
    Q.ofChartPoly p hp f = Away.mk Q.grading (Q.lin_mem p hp) d (Ideal.Quotient.mk _ f)
      (by rw [smul_eq_mul, mul_one]; exact Q.mk_mem_grading hf) := by
  apply val_injective
  set L := Localization.Away (Ideal.Quotient.mk Q.ideal p)
  set u : L := IsLocalization.mk' L (1 : Q.Ring)
    (⟨Ideal.Quotient.mk Q.ideal p, 1, pow_one _⟩ : Submonoid.powers (Ideal.Quotient.mk Q.ideal p))
  have h1 : (algebraMap _ L).comp (Q.ofChartPoly p hp) =
      eval₂Hom (algebraMap K L) fun i ↦ algebraMap Q.Ring L (Ideal.Quotient.mk _ (X i)) * u := by
    rw [ofChartPoly, MvPolynomial.comp_eval₂Hom]
    congr 1
    ext i
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk',
      IsLocalization.mk'_eq_mul_mk'_one]
    simp only [pow_one, u]
    rfl
  have h2 : (algebraMap Q.Ring L).comp (Ideal.Quotient.mk Q.ideal) =
      eval₂Hom (algebraMap K L) fun i ↦ algebraMap Q.Ring L (Ideal.Quotient.mk _ (X i)) := by
    ext
    · simp only [RingHom.comp_apply, coe_eval₂Hom, eval₂_C,
        IsScalarTower.algebraMap_apply K Q.Ring L]
      rfl
    · simp
  have := congr($h1 f)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at this
  refine this.trans ?_
  rw [hf.eval₂_mul_const, ← coe_eval₂Hom, ← h2, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_mul_mk'_one]
  rw [RingHom.comp_apply]
  congr 1
  rw [← IsLocalization.mk'_pow, one_pow]
  rfl

theorem away_mk_self : Away.mk Q.grading (Q.lin_mem p hp) 1 (Ideal.Quotient.mk _ p)
    (by rw [one_smul]; exact Q.lin_mem p hp) = 1 := by
  ext
  simp [Away.val_mk]

/-- `K[x]/(Q(x), p(x) - 1) → Away`, induced by `x i ↦ x i / p`. -/
noncomputable def fromChartRing : Q.chartRing p →+* Away Q.grading (Ideal.Quotient.mk Q.ideal p) :=
  Ideal.Quotient.lift _ (Q.ofChartPoly p hp) fun a ha ↦ by
    refine (Ideal.span_le (I := RingHom.ker (Q.ofChartPoly p hp))).mpr ?_ ha
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker,
        Q.ofChartPoly_of_isHomogeneous p hp Q.eqn_isHomogeneous]
      ext
      rw [Away.val_mk, show Ideal.Quotient.mk Q.ideal Q.eqn = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), Localization.mk_zero]
      exact HomogeneousLocalization.val_zero.symm
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one,
        Q.ofChartPoly_of_isHomogeneous p hp hp, Q.away_mk_self p hp, sub_self]

theorem fromChartRing_mk (f : MvPolynomial (Fin (Module.finrank K M)) K) :
    Q.fromChartRing p hp (Ideal.Quotient.mk _ f) = Q.ofChartPoly p hp f :=
  Ideal.Quotient.lift_mk ..

/-- (1) Dehomogenization: the ring of the chart `D₊(p)` is `K[x]/(Q(x), p(x) - 1)`, via
`a / pⁿ ↦ a`. -/
noncomputable def awayEquivChartRing :
    Away Q.grading (Ideal.Quotient.mk Q.ideal p) ≃+* Q.chartRing p :=
  RingEquiv.ofRingHom (Q.toChartRing p) (Q.fromChartRing p hp)
    (by
      refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_))
      · simp [RingHom.comp_apply, RingHom.comp_apply, fromChartRing_mk,
          Q.ofChartPoly_of_isHomogeneous p hp (isHomogeneous_C _ a), Q.toChartRing_mk p hp]
      · simp [RingHom.comp_apply, RingHom.comp_apply, fromChartRing_mk,
          Q.ofChartPoly_of_isHomogeneous p hp (isHomogeneous_X K i), Q.toChartRing_mk p hp])
    (by
      ext1 x
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective Q.grading (Q.lin_mem p hp) x
      obtain ⟨f, hf', rfl⟩ : ∃ f, f.IsHomogeneous n ∧ Ideal.Quotient.mk Q.ideal f = a := by
        obtain ⟨f, hf, rfl⟩ := ha
        exact ⟨f, by simpa using (mem_homogeneousSubmodule _ _).mp hf, rfl⟩
      simp [RingHom.comp_apply, Q.toChartRing_mk p hp, fromChartRing_mk,
        Q.ofChartPoly_of_isHomogeneous p hp hf'] )

/-- `awayEquivChartRing` sends `f / pⁿ` to `f`. -/
@[simp]
theorem awayEquivChartRing_mk (n : ℕ) (f : MvPolynomial (Fin (Module.finrank K M)) K) (hf) :
    Q.awayEquivChartRing p hp (Away.mk Q.grading (Q.lin_mem p hp) n (Ideal.Quotient.mk _ f) hf) =
      Ideal.Quotient.mk _ f :=
  Q.toChartRing_mk p hp n f hf

/-- The inverse of `awayEquivChartRing` sends a homogeneous `f` of degree `d` to `f / p ^ d`. -/
@[simp]
theorem awayEquivChartRing_symm_mk {d : ℕ} {f : MvPolynomial (Fin (Module.finrank K M)) K}
    (hf : f.IsHomogeneous d) :
    (Q.awayEquivChartRing p hp).symm (Ideal.Quotient.mk _ f) =
      Away.mk Q.grading (Q.lin_mem p hp) d (Ideal.Quotient.mk _ f)
        (by rw [smul_eq_mul, mul_one]; exact Q.mk_mem_grading hf) :=
  (Q.fromChartRing_mk p hp f).trans (Q.ofChartPoly_of_isHomogeneous p hp hf)

/-- The chart `D₊(p)` of the conic is `Spec K[x]/(Q(x), p(x) - 1)`. -/
noncomputable def chartIsoSpec :
    (Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p)).toScheme ≅
      Spec (.of (Q.chartRing p)) :=
  Proj.basicOpenIsoSpec Q.grading _ (Q.lin_mem p hp) one_pos ≪≫
    (Scheme.Spec.mapIso (Q.awayEquivChartRing p hp).toCommRingCatIso.op).symm

theorem chartIsoSpec_hom :
    (Q.chartIsoSpec p hp).hom = Proj.basicOpenToSpec Q.grading _ ≫
      Spec.map (CommRingCat.ofHom (Q.awayEquivChartRing p hp).symm.toRingHom) := rfl

/-- `chartIsoSpec` pulls the function `q` on `Spec K[x]/(Q, p - 1)` back to `q / p`. -/
theorem chartIsoSpec_hom_appTop (q : MvPolynomial (Fin (Module.finrank K M)) K)
    (hq : q.IsHomogeneous 1) :
    (Q.chartIsoSpec p hp).hom.appTop ((Scheme.ΓSpecIso _).inv (Ideal.Quotient.mk _ q)) =
      (Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p)).topIso.inv
        (Q.ratioBy q hq p hp) := by
  rw [chartIsoSpec_hom, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    ← CommRingCat.comp_apply (Scheme.ΓSpecIso _).inv, ← Scheme.ΓSpecIso_inv_naturality,
    CommRingCat.comp_apply, CommRingCat.ofHom_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  simp only [Q.awayEquivChartRing_symm_mk p hp hq]
  exact ConcreteCategory.congr_hom
    (Proj.ΓSpecIso_inv_basicOpenToSpec_app_top Q.grading (Ideal.Quotient.mk Q.ideal p)) _

theorem chartIsoSpec_inv :
    (Q.chartIsoSpec p hp).inv = Spec.map (CommRingCat.ofHom (Q.awayEquivChartRing p hp).toRingHom) ≫
      (Proj.basicOpenIsoSpec Q.grading _ (Q.lin_mem p hp) one_pos).inv := rfl

theorem awayEquivChartRing_algebraMap (a : K) :
    Q.awayEquivChartRing p hp (algebraMap (Q.grading 0) _ (algebraMap K (Q.grading 0) a)) =
      algebraMap K (Q.chartRing p) a := by
  have : algebraMap (Q.grading 0) (Away Q.grading (Ideal.Quotient.mk Q.ideal p))
      (algebraMap K (Q.grading 0) a) = Away.mk Q.grading (Q.lin_mem p hp) 0
        (Ideal.Quotient.mk _ (MvPolynomial.C a))
        (by rw [smul_eq_mul, mul_one]; exact Q.mk_mem_grading (isHomogeneous_C _ a)) := by
    apply val_injective
    rw [Away.val_mk, ← HomogeneousLocalization.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (Q.grading 0) Q.Ring, ← Localization.mk_one_eq_algebraMap]
    congr 1
  rw [this, awayEquivChartRing_mk]
  rfl

/-- On the chart `D₊(p) ≅ Spec K[x]/(Q, p - 1)`, the structure map to `Spec K` is `Spec` of the
algebra map. -/
theorem chartIsoSpec_inv_ι_toSpecK :
    (Q.chartIsoSpec p hp).inv ≫ (Proj.basicOpen Q.grading _).ι ≫ Q.toSpecK =
      Spec.map (CommRingCat.ofHom (algebraMap K (Q.chartRing p))) := by
  rw [chartIsoSpec_inv, Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc, toSpecK,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact Q.awayEquivChartRing_algebraMap p hp a

/-- On the chart `D₊(p) ≅ Spec K[x]/(Q, p - 1)`, the open `D₊(q)` is the basic open of `q`. -/
theorem mem_basicOpen_iff_chartIsoSpec (q : MvPolynomial (Fin (Module.finrank K M)) K)
    (hq : q.IsHomogeneous 1)
    (x : (Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p)).toScheme) :
    (Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p)).ι x ∈
        Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal q) ↔
      Ideal.Quotient.mk _ q ∉ ((Q.chartIsoSpec p hp).hom x).asIdeal := by
  set u := (Proj.basicOpenIsoSpec Q.grading _ (Q.lin_mem p hp) one_pos).hom x
  have hx : (Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p)).ι x =
      Proj.awayι Q.grading _ (Q.lin_mem p hp) one_pos u := by
    rw [Proj.awayι, Scheme.Hom.comp_apply, Scheme.hom_inv_apply]
  have h₁ := Proj.awayι_preimage_basicOpen Q.grading (Q.lin_mem p hp) one_pos (Q.lin_mem q hq)
    one_pos
  rw [hx, ← Scheme.Hom.mem_preimage, h₁]
  have h₂ : ((Q.chartIsoSpec p hp).hom x).asIdeal =
      Ideal.comap (Q.awayEquivChartRing p hp).symm.toRingHom u.asIdeal := by
    rw [chartIsoSpec_hom, Scheme.Hom.comp_apply, Spec.map_apply]
    rfl
  have h₃ : Away.isLocalizationElem (Q.lin_mem p hp) (Q.lin_mem q hq) =
      (Q.awayEquivChartRing p hp).symm (Ideal.Quotient.mk _ q) := by
    rw [Q.awayEquivChartRing_symm_mk p hp hq]
    ext
    simp [Away.val_mk]
  rw [h₃, h₂]
  exact Iff.rfl

end ChartRing

section Polar

/-! ### The polar form in coordinates -/

/-- The Gram matrix of the polar form of `B` in the basis `Module.finBasis K M`. -/
noncomputable abbrev polarMatrix : Matrix (Fin (Module.finrank K M)) (Fin (Module.finrank K M)) K :=
  LinearMap.BilinForm.toMatrix (Module.finBasis K M) Q.polarBilin

theorem polarMatrix_eq (i j : Fin (Module.finrank K M)) :
    Q.polarMatrix i j = Q.quadCoeff i j + Q.quadCoeff j i := by
  rw [polarMatrix, LinearMap.BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [quadCoeff, h, h.ne, h.not_gt, h.ne']
  · simp [quadCoeff, QuadraticMap.polar_self, two_smul]
  · simp [quadCoeff, h, h.ne, h.not_gt, h.ne', QuadraticMap.polar_comm]

/-- Evaluating `Q.eqn` at `y`, doubled, is the polar form at `(y, y)`. -/
theorem toBilin'_polarMatrix_self {L : Type*} [Field L] [Algebra K L]
    (y : Fin (Module.finrank K M) → L) :
    Matrix.toBilin' (Q.polarMatrix.map (algebraMap K L)) y y = 2 * aeval y Q.eqn := by
  rw [Matrix.toBilin'_apply, eqn]
  simp only [Matrix.map_apply, polarMatrix_eq, map_add, map_sum, map_mul, aeval_C, aeval_X]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ y i * algebraMap K L (Q.quadCoeff j i) * y j), two_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem toBilin'_polarMatrix_comm {L : Type*} [Field L] [Algebra K L]
    (u v : Fin (Module.finrank K M) → L) :
    Matrix.toBilin' (Q.polarMatrix.map (algebraMap K L)) u v =
      Matrix.toBilin' (Q.polarMatrix.map (algebraMap K L)) v u := by
  simp only [Matrix.toBilin'_apply, Matrix.map_apply, polarMatrix_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [add_comm (Q.quadCoeff i j)]; ring

/-- Over any field `L` extending `K`, a nondegenerate conic in the plane does not vanish on a
whole line: for any linear form `∑ a j y j`, some `y` on it has `Q y ≠ 0`. -/
theorem exists_aeval_eqn_ne_zero [NeZero (2 : K)] (hM : Module.finrank K M = 3)
    (hQ : Q.polarBilin.Nondegenerate) (L : Type*) [Field L] [Algebra K L]
    (a : Fin (Module.finrank K M) → L) :
    ∃ y : Fin (Module.finrank K M) → L, ∑ j, a j * y j = 0 ∧ aeval y Q.eqn ≠ 0 := by
  by_contra! h
  set β := Matrix.toBilin' (Q.polarMatrix.map (algebraMap K L))
  have hdet : (Q.polarMatrix.map (algebraMap K L)).det ≠ 0 := by
    rw [show (Q.polarMatrix.map (algebraMap K L)).det = algebraMap K L Q.polarMatrix.det from
      (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).mpr
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Module.finBasis K M)).mp hQ)
  have hβ : β.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet
  have h2 : (2 : L) ≠ 0 := by
    have := (map_ne_zero (algebraMap K L)).mpr (NeZero.ne (2 : K))
    rwa [map_ofNat] at this
  let ℓ : (Fin (Module.finrank K M) → L) →ₗ[L] L := ∑ j, a j • LinearMap.proj j
  have hℓ (y) : ℓ y = ∑ j, a j * y j := by simp [ℓ]
  have hW (y) (hy : y ∈ LinearMap.ker ℓ) : β y y = 0 := by
    rw [Q.toBilin'_polarMatrix_self, h y (by rwa [← hℓ, ← LinearMap.mem_ker]), mul_zero]
  have hWW (u) (hu : u ∈ LinearMap.ker ℓ) (v) (hv : v ∈ LinearMap.ker ℓ) : β u v = 0 := by
    have := hW (u + v) (add_mem hu hv)
    simp only [map_add, LinearMap.add_apply, hW u hu, hW v hv] at this
    have hc : β v u = β u v := Q.toBilin'_polarMatrix_comm v u
    have : (2 : L) * β u v = 0 := by linear_combination this - hc
    exact (mul_eq_zero.mp this).resolve_left h2
  have hle : LinearMap.ker ℓ ≤ β.orthogonal (LinearMap.ker ℓ) :=
    fun v hv ↦ (LinearMap.BilinForm.mem_orthogonal_iff).mpr fun w hw ↦ hWW w hw v hv
  have h₁ := LinearMap.finrank_range_add_finrank_ker ℓ
  have h₂ : Module.finrank L (LinearMap.range ℓ) ≤ 1 :=
    (Submodule.finrank_le _).trans (Module.finrank_self L).le
  have h₃ := LinearMap.BilinForm.finrank_orthogonal hβ (LinearMap.ker ℓ)
  have h₄ := Submodule.finrank_mono hle
  have h₅ : Module.finrank L (Fin (Module.finrank K M) → L) = 3 := by
    rw [Module.finrank_fin_fun, hM]
  rw [h₅] at h₁ h₃
  lia

end Polar

section Line

/-- Substituting the line `α + s β` into `Q`: the `s²` coefficient is `Q(β)`. -/
theorem coeff_aeval_line_two {T : Type*} [CommRing T] [Algebra K T] (Q : QuadraticForm K M)
    (α β : Fin (Module.finrank K M) → T) :
    (aeval (fun j ↦ Polynomial.C (α j) + Polynomial.C (β j) * Polynomial.X) Q.eqn).coeff 2 =
      aeval β Q.eqn := by
  simp only [eqn, map_sum, map_mul, aeval_C, aeval_X, Polynomial.finsetSum_coeff,
    Polynomial.algebraMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have : Polynomial.C (algebraMap K T (Q.quadCoeff i j)) *
      (Polynomial.C (α i) + Polynomial.C (β i) * Polynomial.X) *
      (Polynomial.C (α j) + Polynomial.C (β j) * Polynomial.X) =
      Polynomial.C (algebraMap K T (Q.quadCoeff i j) * α i * α j) +
      Polynomial.C (algebraMap K T (Q.quadCoeff i j) * (α i * β j + β i * α j)) * Polynomial.X +
      Polynomial.C (algebraMap K T (Q.quadCoeff i j) * β i * β j) * Polynomial.X ^ 2 := by
    simp only [map_mul, map_add]; ring
  rw [this, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow]
  simp

theorem natDegree_aeval_line_le {T : Type*} [CommRing T] [Algebra K T] (Q : QuadraticForm K M)
    (α β : Fin (Module.finrank K M) → T) :
    (aeval (fun j ↦ Polynomial.C (α j) + Polynomial.C (β j) * Polynomial.X) Q.eqn).natDegree ≤
      2 := by
  have hdeg : Q.eqn.totalDegree ≤ 2 := Q.eqn_isHomogeneous.totalDegree_le
  refine MvPolynomial.natDegree_aeval_le_of_totalDegree_le hdeg _ fun j ↦ ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [Polynomial.natDegree_C]
    exact zero_le_one
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

end Line

end QuadraticForm
