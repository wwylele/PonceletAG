module

public import Mathlib
public import PonceletAG.Points

open EuclideanGeometry Real RealInnerProductSpace
open scoped LinearAlgebra.Projectivization

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

private instance {V : Type*} [AddCommGroup V] [Module ℝ V]
  [hrank : Fact (Module.finrank ℝ V = 2)] : Nontrivial V := by
  apply (Module.finrank_pos_iff_of_free ℝ _).mp
  simp [hrank.out]

-- by Aristotle

lemma exists_norm_eq_and_inner_eq_of_le_norm (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hV : Module.finrank ℝ V ≠ 1) {u : V} {r : ℝ} (hr : 0 < r) (hu : r ≤ ‖u‖) :
    ∃ v : V, ‖v‖ = r ∧ ⟪v, u⟫ = r ^ 2 := by
  have h : u ≠ 0 := fun h ↦ by simpa [h] using hr.trans_le hu
  have h' : ‖u‖ ≠ 0 := by simpa using h
  obtain ⟨w, hw1, hw2⟩ : ∃ w : V,
    w ∈ (Submodule.span ℝ {u})ᗮ ∧ ‖w‖ = √(r ^ 2 - r ^ 4 / ‖u‖ ^ 2) := by
    simp_rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    obtain ⟨w, hw⟩ : ∃ w : V, w ∈ (Submodule.span ℝ {u})ᗮ ∧ w ≠ 0 := by
      by_contra! hl
      rw [← Submodule.eq_bot_iff, Submodule.orthogonal_eq_bot_iff] at hl
      obtain hl := congr(Module.finrank ℝ $hl)
      rw [finrank_span_singleton h, finrank_top] at hl
      simp [← hl] at hV
    refine ⟨(√(r ^ 2 - r ^ 4 / ‖u‖ ^ 2) / ‖w‖) • w, ?_, ?_⟩
    · suffices ⟪u, w⟫ = 0 by simp [real_inner_smul_right, this]
      simpa using hw.1 u (Submodule.mem_span_singleton_self u)
    · simp_all [norm_smul]
  refine ⟨(r ^ 2 / ‖u‖ ^ 2) • u + w, ?_, ?_⟩
  · have h_norm_sq : ‖(r ^ 2 / ‖u‖ ^ 2) • u + w‖ ^ 2 = ‖(r ^ 2 / ‖u‖ ^ 2) • u‖^ 2 + ‖w‖ ^ 2 := by
      rw [@norm_add_sq ℝ]
      aesop
    rw [← sq_eq_sq₀ ( norm_nonneg _ ) hr.le, h_norm_sq, hw2]
    rw [Real.sq_sqrt]
    · rw [norm_smul, norm_div]
      norm_num
      field
    · rw [sub_nonneg]
      rw [div_le_iff₀ (by simpa [sq_pos_iff] using h)]
      nlinarith [pow_le_pow_left₀ hr.le hu 2]
  · rw [Submodule.mem_orthogonal'] at hw1
    rw [inner_add_left, real_inner_smul_left, hw1 u (by simp)]
    rw [real_inner_self_eq_norm_sq, add_zero]
    rw [div_mul_cancel₀ _ ?_]
    rw [sq_eq_zero_iff.ne]
    exact (hr.trans_le hu).ne.symm

-- by Aristotle
theorem exists_IsTangent {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [hrank : Fact (Module.finrank ℝ V = 2)]
    {i : Sphere P} (hi : 0 < i.radius)
    {p : P} (hp : i.radius ≤ dist p i.center) :
    ∃ l : AffineSubspace ℝ P, Module.finrank ℝ l.direction = 1 ∧ p ∈ l ∧ i.IsTangent l := by
  obtain ⟨v, hv1, hv2⟩ : ∃ v : P, dist v i.center = i.radius ∧
      inner ℝ (v -ᵥ i.center) (p -ᵥ i.center) = i.radius ^ 2 := by
    have := exists_norm_eq_and_inner_eq_of_le_norm V (by simp [hrank.out])
      hi (by simpa [ dist_eq_norm_vsub ] using hp)
    obtain ⟨ v, hv₁, hv₂ ⟩ := this
    use v +ᵥ i.center
    simp_all [dist_eq_norm_vsub]
  refine ⟨EuclideanGeometry.Sphere.orthRadius i v, ?_, ?_, ?_⟩;
  · have h_orthogonal_complement :
        ∀ (u : V), u ≠ 0 → Module.finrank ℝ (Submodule.span ℝ {u} : Submodule ℝ V)ᗮ = 1 :=
      fun u a ↦ Submodule.finrank_orthogonal_span_singleton a
    convert h_orthogonal_complement ( v -ᵥ i.center ) _ using 1;
    · rw [EuclideanGeometry.Sphere.orthRadius, AffineSubspace.direction_mk']
    · suffices dist v i.center ≠ 0 by simpa
      rw [hv1]
      exact hi.ne.symm
  · rw [dist_eq_norm_vsub] at hv1 hp
    rw [EuclideanGeometry.Sphere.orthRadius, AffineSubspace.mem_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [show p -ᵥ v = (p -ᵥ i.center) - (v -ᵥ i.center) by rw [vsub_sub_vsub_cancel_right],
        inner_sub_right, hv2]
    rw [real_inner_self_eq_norm_sq, hv1, sub_self]
  · exact ⟨v, by aesop⟩


-- by Aristotle
lemma exists_dist_eq_dist_add_radius {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Nontrivial V]
    (s : EuclideanGeometry.Sphere P) (c : P) (hs : 0 < s.radius) :
    ∃ p ∈ s, dist p c = s.radius + dist s.center c := by
  simp_rw [EuclideanGeometry.mem_sphere, dist_eq_norm_vsub]
  obtain ⟨x, hx1, hx2⟩ : ∃ x : V, ‖x‖ = s.radius ∧ ‖x + (s.center -ᵥ c)‖ =
      s.radius + ‖s.center -ᵥ c‖ := by
    by_cases h : s.center = c
    · obtain ⟨x, hx⟩ := exists_ne (0 : V)
      use ‖s.radius / ‖x‖‖ • x
      simp [h, norm_smul, abs_of_pos hs, hx]
    · refine ⟨(s.radius / ‖s.center -ᵥ c‖) • (s.center -ᵥ c), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.le (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (vsub_ne_zero.mpr h))]
      · have h' : (s.radius / ‖s.center -ᵥ c‖) • (s.center -ᵥ c) + (s.center -ᵥ c) =
            (s.radius / ‖s.center -ᵥ c‖ + 1) • (s.center -ᵥ c) := by
          rw [add_smul, one_smul]
        rw [h', norm_smul,
          Real.norm_of_nonneg (add_nonneg (div_nonneg hs.le (norm_nonneg _)) zero_le_one)]
        have : ‖s.center -ᵥ c‖ ≠ 0 := by simpa using h
        field
  use x +ᵥ s.center
  simp [hx1, hx2, vadd_vsub_assoc]

-- by Aristotle
theorem radius_lt_of_inside' {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Nontrivial V]
    (i o : Sphere P) (hi : 0 < i.radius)
    (hinside : ∀ p ∈ i, dist p o.center < o.radius)
    {p : P} (hp : p ∈ o) :
    i.radius < dist p i.center := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_dist_eq_dist_add_radius i o.center hi
  linarith [mem_sphere.mp hp, hinside q hq₁, dist_triangle p i.center o.center]


-- by Aristotle
theorem radius_lt_of_inside'' {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Nontrivial V]
    {i o : Sphere P} (hi : 0 < i.radius)
    (hinside : ∀ p ∈ i, dist p o.center < o.radius) :
    i.radius < |dist o.center i.center - o.radius| := by
  have h : ∃ p ∈ i, dist p o.center = dist o.center i.center + i.radius := by
    simp_rw [←  EuclideanGeometry.Sphere.mem_coe']
    have h : ∃ q : V, ‖q‖ = i.radius ∧
        ‖q - (o.center -ᵥ i.center)‖ = ‖o.center -ᵥ i.center‖ + i.radius := by
      by_cases h : o.center -ᵥ i.center = 0
      · rw [vsub_eq_zero_iff_eq] at h
        suffices ∃ q, ‖q‖ = i.radius by simpa [h]
        obtain ⟨q, hq⟩ := exists_ne (0 : V)
        use (i.radius / ‖q‖) • q
        simp [norm_smul, hq, hi.le]
      · rw [vsub_eq_zero_iff_eq] at h
        refine ⟨-(i.radius / ‖o.center -ᵥ i.center‖) • (o.center -ᵥ i.center), ?_, ?_⟩
        · simp [norm_smul, abs_of_pos hi, h]
        have h_simp : -(i.radius / ‖o.center -ᵥ i.center‖) •
          (o.center -ᵥ i.center) - (o.center -ᵥ i.center) =
            (-(i.radius / ‖o.center -ᵥ i.center‖) - 1) • (o.center -ᵥ i.center) := by
          simp [sub_smul, neg_smul];
        rw [h_simp, norm_smul, Real.norm_eq_abs, abs_of_nonpos ?_]
        · have : ‖o.center -ᵥ i.center‖ ≠ 0 := by simpa using h
          field
        rw [sub_nonpos, neg_le]
        trans 0
        · simp
        exact div_nonneg hi.le (by simp)
    obtain ⟨q, hq₁, hq₂⟩ := h;
    use q +ᵥ i.center
    simp_rw [dist_eq_norm_vsub] at ⊢ hinside
    rw [vadd_vsub]
    refine ⟨hq₁, ?_⟩
    convert! hq₂ using 2
    simp [vadd_vsub_assoc, sub_eq_add_neg]
  obtain ⟨p, h1, h2⟩ := h
  cases abs_cases (dist o.center i.center - o.radius) <;>
    linarith [hinside _ h1]

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [hrank : Fact (Module.finrank ℝ V = 2)]

public def IsProperPolygon
    {n : ℕ} [NeZero n] (a : Fin n → P) :=
  ∀ i, a i ≠ a (i + 1) ∧ line[ℝ, a i, a (i + 1)] ≠ line[ℝ, a (i + 1), a (i + 2)]

public def Inscribe {n : ℕ} [NeZero n] (a : Fin n → P) (s : Sphere P) :=
  ∀ i, a i ∈ s

public def Circumscribe {n : ℕ} [NeZero n] (a : Fin n → P) (s : Sphere P) :=
  ∀ i, s.IsTangent (line[ℝ, a i, a (i + 1)])

omit [Fact (Module.finrank ℝ V = 2)] in
theorem finrank_direction_affineSpan_eq_two {p q : P} (h : p ≠ q) :
    Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
  simpa using h

omit [Fact (Module.finrank ℝ V = 2)] in
theorem eq_affineSpan_of_finrank_eq_one {p q : P} (h : p ≠ q)
    {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1)
    (hp : p ∈ l) (hq : q ∈ l) :
    line[ℝ, p, q] = l := by
  have := Module.finite_of_finrank_eq_succ hl
  have hle : line[ℝ, p, q] ≤ l :=
    affineSpan_le.mpr (Set.insert_subset_iff.mpr ⟨hp, Set.singleton_subset_iff.mpr hq⟩)
  have hdir : (line[ℝ, p, q]).direction ≤ l.direction :=
    AffineSubspace.direction_le hle
  have hrank : Module.finrank ℝ (line[ℝ, p, q]).direction =
      Module.finrank ℝ l.direction := by
    rw [finrank_direction_affineSpan_eq_two h, hl]
  have hdir : (line[ℝ, p, q]).direction = l.direction := by
    apply_rules [Submodule.eq_of_le_of_finrank_eq]
  exact AffineSubspace.ext_of_direction_eq hdir ⟨p, mem_affineSpan ℝ (Set.mem_insert _ _), hp⟩


theorem basis_two {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (h : ⟪x, y⟫ = 0)
    (v : V) :  ∃ a b : ℝ, v = a • x + b • y := by
  have hli : LinearIndependent ℝ ![x, y] := by
    rw [LinearIndependent.pair_iff' hx]
    intro a ha
    simpa [h, inner_smul_left, hy] using congr(⟪$ha, y⟫).symm
  have hrangexy : {x, y} = Set.range ![x, y] := by aesop
  have hr : Module.finrank ℝ (Submodule.span ℝ {x, y}) = 2 := by
    convert! finrank_span_eq_card hli
  have hspan : Submodule.span ℝ {x, y} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hr, hrank.1]
  have := hspan.ge (Submodule.mem_top : v ∈ ⊤)
  rw [Submodule.mem_span_pair] at this
  tauto

theorem basis_two' {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (h : ⟪x, y⟫ = 0)
    (v : V) : v = (⟪v, x⟫ / ‖x‖ ^ 2) • x + (⟪v, y⟫ / ‖y‖ ^ 2) • y := by
  have h' : ⟪y, x⟫ = 0 := real_inner_comm x y ▸ h
  obtain ⟨a, b, hab⟩ := basis_two hx hy h v
  rw [hab]
  have hx' : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
  have hy' : ‖y‖ ^ 2 ≠ 0 := by simpa using hy
  simp [inner_add_left, real_inner_smul_left, h, h', hx', hy']

theorem proj_two {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (h : ⟪x, y⟫ = 0) (v : V) :
    ⟪v, x⟫ ^ 2 / ‖x‖ ^ 2 + ⟪v, y⟫ ^ 2 / ‖y‖ ^ 2 = ‖v‖ ^ 2 := by
  obtain ⟨a, b, hv⟩ := basis_two hx hy h v
  have h' : ⟪y, x⟫ = 0 := by
    rw [real_inner_comm]
    exact h
  simp [hv, h, h',
    inner_add_left, inner_smul_left, inner_smul_right, norm_add_sq_real, norm_smul, mul_pow, field]

/-! ### Coordinates -/

variable (V) in
/-- An orthonormal frame of the plane. -/
noncomputable def planeFrame : OrthonormalBasis (Fin 2) ℝ V :=
  (stdOrthonormalBasis ℝ V).reindex (finCongr hrank.out)

theorem inner_eq_repr (u v : V) : ⟪u, v⟫ = (planeFrame V).repr u 0 * (planeFrame V).repr v 0 +
    (planeFrame V).repr u 1 * (planeFrame V).repr v 1 := by
  rw [← (planeFrame V).repr.inner_map_map u v, PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

theorem eq_of_repr_eq {u v : V} (h0 : (planeFrame V).repr u 0 = (planeFrame V).repr v 0)
    (h1 : (planeFrame V).repr u 1 = (planeFrame V).repr v 1) : u = v := by
  apply (planeFrame V).repr.injective
  ext k
  fin_cases k
  · exact h0
  · exact h1

/-- Two vectors are parallel iff the cross product of their coordinates vanishes. -/
theorem exists_smul_eq_iff_repr {d v : V} (hd : d ≠ 0) :
    (∃ m : ℝ, m • d = v) ↔ (planeFrame V).repr d 0 * (planeFrame V).repr v 1 =
      (planeFrame V).repr d 1 * (planeFrame V).repr v 0 := by
  set e := planeFrame V
  constructor
  · rintro ⟨m, rfl⟩
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  intro h
  have hd' : e.repr d 0 ≠ 0 ∨ e.repr d 1 ≠ 0 := by
    by_contra! h'
    exact hd (eq_of_repr_eq (by simpa using h'.1) (by simpa using h'.2))
  rcases hd' with h0 | h1
  · refine ⟨e.repr v 0 / e.repr d 0, eq_of_repr_eq ?_ ?_⟩
    · simp [field]
    · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -h
  · refine ⟨e.repr v 1 / e.repr d 1, eq_of_repr_eq ?_ ?_⟩
    · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h
    · simp [field]

/-- A point of an affine subspace (arbitrary if it is empty). -/
noncomputable def linePoint (l : AffineSubspace ℝ P) : P := Classical.epsilon (· ∈ l)

/-- A nonzero direction vector of an affine subspace (arbitrary if there is none). -/
noncomputable def lineDir (l : AffineSubspace ℝ P) : V :=
  Classical.epsilon fun v ↦ v ∈ l.direction ∧ v ≠ 0

omit hrank in
theorem linePoint_mem {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1) :
    linePoint l ∈ l := by
  refine Classical.epsilon_spec (p := (· ∈ l)) ((AffineSubspace.nonempty_iff_ne_bot l).mpr ?_)
  rintro rfl
  rw [AffineSubspace.direction_bot] at hl
  simp at hl

theorem lineDir_spec {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1) :
    lineDir l ∈ l.direction ∧ lineDir l ≠ 0 := by
  refine Classical.epsilon_spec (p := fun v ↦ v ∈ l.direction ∧ v ≠ 0) ?_
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ l.direction by simp [hl])
  exact ⟨v, hv, by simpa using hv0⟩

omit hrank in
theorem exists_smul_eq_of_mem_direction {l : AffineSubspace ℝ P}
    (hl : Module.finrank ℝ l.direction = 1) {d v : V} (hd : d ∈ l.direction) (hd0 : d ≠ 0)
    (hv : v ∈ l.direction) : ∃ m : ℝ, m • d = v := by
  obtain ⟨m, hm⟩ := exists_smul_eq_of_finrank_eq_one hl (x := ⟨d, hd⟩) (by simpa using hd0) ⟨v, hv⟩
  exact ⟨m, by simpa using congrArg Subtype.val hm⟩

/-! ### The conics -/

/-- The conic `x² + y² - z² = 0`: the inner circle, and also its tangent lines. -/
noncomputable def formB : QuadraticForm ℂ (Fin 3 → ℂ) :=
  QuadraticMap.sq.comp (LinearMap.proj 0) + QuadraticMap.sq.comp (LinearMap.proj 1) -
    QuadraticMap.sq.comp (LinearMap.proj 2)

theorem formB_apply (v : Fin 3 → ℂ) : formB v = v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 := by
  simp [formB, sq]

/-- The incidence form `x₀ y₀ + x₁ y₁ + x₂ y₂`. -/
noncomputable def formC : LinearMap.BilinForm ℂ (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ x 0 * y 0 + x 1 * y 1 + x 2 * y 2)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem formC_apply (x y : Fin 3 → ℂ) : formC x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := rfl

theorem QuadraticMap.polarBilin_isRefl {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Q : QuadraticForm ℂ M) : Q.polarBilin.IsRefl := fun x y h ↦ by
  rwa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
    ← QuadraticMap.polarBilin_apply_apply]

theorem formB_nondegenerate : formB.polarBilin.Nondegenerate := by
  rw [(QuadraticMap.polarBilin_isRefl _).nondegenerate_iff_separatingLeft]
  intro x hx
  have h (k : Fin 3) := hx (Pi.single k 1)
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, formB_apply,
    Pi.add_apply] at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp at h0 h1 h2
  funext k
  fin_cases k
  · simpa using (mul_eq_zero.mp (show (2 : ℂ) * x 0 = 0 by linear_combination h0)).resolve_left
      two_ne_zero
  · simpa using (mul_eq_zero.mp (show (2 : ℂ) * x 1 = 0 by linear_combination h1)).resolve_left
      two_ne_zero
  · simpa using (mul_eq_zero.mp (show (2 : ℂ) * x 2 = 0 by linear_combination -h2)).resolve_left
      two_ne_zero

theorem formC_nondegenerate : formC.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (fun x y h ↦ by
    rw [formC_apply] at h ⊢; linear_combination h)).mpr ?_
  intro x hx
  funext k
  have := hx (Pi.single k 1)
  fin_cases k <;> simpa [formC_apply] using this

/-! ### The configuration -/

variable (P) in
/-- Two circles, one strictly inside the other, with distinct centres. -/
structure EuConfig where
  o : Sphere P
  i : Sphere P
  o_pos : 0 < o.radius
  i_pos : 0 < i.radius
  inside : ∀ p ∈ i, dist p o.center < o.radius
  center : o.center ≠ i.center

namespace EuConfig

variable (cf : EuConfig P)

/-- Coordinates of a vector, in units of the inner radius. -/
noncomputable def crd (v : V) (k : Fin 2) : ℝ := (planeFrame V).repr v k / cf.i.radius

omit [NormedAddTorsor V P] in
theorem inner_eq_crd (u v : V) :
    ⟪u, v⟫ = cf.i.radius ^ 2 * (cf.crd u 0 * cf.crd v 0 + cf.crd u 1 * cf.crd v 1) := by
  have := cf.i_pos.ne'
  rw [inner_eq_repr]
  simp only [crd]
  field_simp

omit [NormedAddTorsor V P] in
theorem norm_sq_eq_crd (v : V) :
    ‖v‖ ^ 2 = cf.i.radius ^ 2 * (cf.crd v 0 ^ 2 + cf.crd v 1 ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, cf.inner_eq_crd]
  ring

omit [NormedAddTorsor V P] in
theorem crd_sub (u v : V) (k : Fin 2) : cf.crd (u - v) k = cf.crd u k - cf.crd v k := by
  simp [crd, sub_div]

omit [NormedAddTorsor V P] in
theorem crd_add (u v : V) (k : Fin 2) : cf.crd (u + v) k = cf.crd u k + cf.crd v k := by
  simp [crd, add_div]

omit [NormedAddTorsor V P] in
theorem crd_smul (a : ℝ) (v : V) (k : Fin 2) : cf.crd (a • v) k = a * cf.crd v k := by
  simp [crd, mul_div_assoc]

omit [NormedAddTorsor V P] in
theorem eq_of_crd_eq {u v : V} (h0 : cf.crd u 0 = cf.crd v 0) (h1 : cf.crd u 1 = cf.crd v 1) :
    u = v := by
  have := cf.i_pos.ne'
  exact eq_of_repr_eq (by simpa [crd, this] using h0) (by simpa [crd, this] using h1)

omit [NormedAddTorsor V P] in
theorem exists_smul_eq_iff_crd {d v : V} (hd : d ≠ 0) :
    (∃ m : ℝ, m • d = v) ↔ cf.crd d 0 * cf.crd v 1 = cf.crd d 1 * cf.crd v 0 := by
  have : cf.i.radius ^ 2 ≠ 0 := pow_ne_zero 2 cf.i_pos.ne'
  rw [exists_smul_eq_iff_repr hd]
  simp only [crd, div_mul_div_comm, ← sq]
  rw [div_left_inj' this]

/-- The centre of the outer circle, in coordinates. -/
noncomputable def ctr (k : Fin 2) : ℝ := cf.crd (cf.o.center -ᵥ cf.i.center) k

/-- The radius of the outer circle, in units of the inner radius. -/
noncomputable def rad : ℝ := cf.o.radius / cf.i.radius

theorem rad_ne_zero : cf.rad ≠ 0 := div_ne_zero cf.o_pos.ne' cf.i_pos.ne'

/-- The conic `(x - a z)² + (y - b z)² - r² z² = 0` of the outer circle. -/
noncomputable def formA : QuadraticForm ℂ (Fin 3 → ℂ) :=
  QuadraticMap.sq.comp (LinearMap.proj 0 - (cf.ctr 0 : ℂ) • LinearMap.proj 2) +
    QuadraticMap.sq.comp (LinearMap.proj 1 - (cf.ctr 1 : ℂ) • LinearMap.proj 2) -
    ((cf.rad : ℂ) ^ 2) • QuadraticMap.sq.comp (LinearMap.proj 2)

theorem formA_apply (v : Fin 3 → ℂ) : cf.formA v =
    (v 0 - cf.ctr 0 * v 2) ^ 2 + (v 1 - cf.ctr 1 * v 2) ^ 2 - cf.rad ^ 2 * v 2 ^ 2 := by
  simp [formA, sq]

theorem formA_nondegenerate : cf.formA.polarBilin.Nondegenerate := by
  rw [(QuadraticMap.polarBilin_isRefl _).nondegenerate_iff_separatingLeft]
  intro x hx
  have h (k : Fin 3) := hx (Pi.single k 1)
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, formA_apply,
    Pi.add_apply] at h
  have h0 : x 0 - cf.ctr 0 * x 2 = 0 := by
    have := h 0
    simp at this
    linear_combination this / 2
  have h1 : x 1 - cf.ctr 1 * x 2 = 0 := by
    have := h 1
    simp at this
    linear_combination this / 2
  have hr : (cf.rad : ℂ) ≠ 0 := by exact_mod_cast cf.rad_ne_zero
  have hx2 : x 2 = 0 := by
    have : (cf.rad ^ 2 : ℂ) * x 2 = 0 := by
      have := h 2
      simp at this
      linear_combination (-this - 2 * cf.ctr 0 * h0 - 2 * cf.ctr 1 * h1) / 2
    simpa [hr] using this
  have hx0 : x 0 = 0 := by simpa [hx2] using h0
  have hx1 : x 1 = 0 := by simpa [hx2] using h1
  funext k
  fin_cases k
  · exact hx0
  · exact hx1
  · exact hx2

/-! ### Points and lines as projective points -/

/-- Homogeneous coordinates of a point. -/
noncomputable def ptVec (p : P) : Fin 3 → ℂ :=
  ![(cf.crd (p -ᵥ cf.i.center) 0 : ℂ), (cf.crd (p -ᵥ cf.i.center) 1 : ℂ), 1]

theorem ptVec_ne_zero (p : P) : cf.ptVec p ≠ 0 := fun h ↦ by
  simpa [ptVec] using congrFun h 2

/-- A point of the plane as a projective point. -/
noncomputable def sendPoint (p : P) : ℙ ℂ (Fin 3 → ℂ) := .mk ℂ (cf.ptVec p) (cf.ptVec_ne_zero p)

/-- Homogeneous coordinates `(n₀, n₁, c)` of the line `n ⬝ x + c = 0` through `q` with direction
`d`, where `n = (-d₁, d₀)`. -/
noncomputable def lineVec (q : P) (d : V) : Fin 3 → ℂ :=
  ![(-cf.crd d 1 : ℂ), (cf.crd d 0 : ℂ),
    ((cf.crd d 1 * cf.crd (q -ᵥ cf.i.center) 0 - cf.crd d 0 * cf.crd (q -ᵥ cf.i.center) 1 : ℝ) :
      ℂ)]

theorem lineVec_ne_zero (q : P) {d : V} (hd : d ≠ 0) : cf.lineVec q d ≠ 0 := by
  intro h
  have h0 : cf.crd d 1 = 0 := by simpa [lineVec] using congrFun h 0
  have h1 : cf.crd d 0 = 0 := by simpa [lineVec] using congrFun h 1
  exact hd (cf.eq_of_crd_eq (by rw [h1]; simp [crd]) (by rw [h0]; simp [crd]))

/-- A line of the plane as a projective point. -/
noncomputable def sendLine (l : AffineSubspace ℝ P) : ℙ ℂ (Fin 3 → ℂ) :=
  if hl : Module.finrank ℝ l.direction = 1 then
    .mk ℂ (cf.lineVec (linePoint l) (lineDir l)) (cf.lineVec_ne_zero _ (lineDir_spec hl).2)
  else .mk ℂ (cf.ptVec (linePoint l)) (cf.ptVec_ne_zero _)

/-- The homogeneous coordinates of a line may be computed from any point and direction. -/
theorem sendLine_eq {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1) {q : P}
    (hq : q ∈ l) {d : V} (hd : d ∈ l.direction) (hd0 : d ≠ 0) :
    cf.sendLine l = .mk ℂ (cf.lineVec q d) (cf.lineVec_ne_zero q hd0) := by
  rw [sendLine, dite_eq_left_of_eq_true (eq_true hl), Projectivization.mk_eq_mk_iff']
  obtain ⟨m, hm⟩ := exists_smul_eq_of_mem_direction hl hd hd0 (lineDir_spec hl).1
  obtain ⟨t, ht⟩ := exists_smul_eq_of_mem_direction hl hd hd0
    (AffineSubspace.vsub_mem_direction (linePoint_mem hl) hq)
  have hq' : linePoint l -ᵥ cf.i.center = t • d + (q -ᵥ cf.i.center) := by
    rw [ht, vsub_add_vsub_cancel]
  refine ⟨(m : ℂ), ?_⟩
  funext k
  fin_cases k
  · simp [lineVec, ← hm, crd_smul]
  · simp [lineVec, ← hm, crd_smul]
  · simp only [lineVec, ← hm, hq', crd_smul, crd_add, Fin.reduceFinMk, Pi.smul_apply,
      Matrix.cons_val, smul_eq_mul]
    push_cast
    ring

theorem formA_ptVec (p : P) : cf.formA (cf.ptVec p) =
    (((dist p cf.o.center) ^ 2 - cf.o.radius ^ 2) / cf.i.radius ^ 2 : ℝ) := by
  have hρ : (cf.i.radius : ℂ) ≠ 0 := by exact_mod_cast cf.i_pos.ne'
  have h := cf.norm_sq_eq_crd (p -ᵥ cf.o.center)
  rw [← vsub_sub_vsub_cancel_right p cf.o.center cf.i.center, cf.crd_sub, cf.crd_sub,
    vsub_sub_vsub_cancel_right] at h
  rw [dist_eq_norm_vsub V, h, formA_apply]
  simp only [ptVec, ctr, rad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  field_simp

theorem formB_lineVec {t : P} {d : V} (ht : t ∈ cf.i) (hd : ⟪d, t -ᵥ cf.i.center⟫ = 0) :
    formB (cf.lineVec t d) = 0 := by
  have hρ : cf.i.radius ^ 2 ≠ 0 := pow_ne_zero 2 cf.i_pos.ne'
  have h1 : cf.crd (t -ᵥ cf.i.center) 0 ^ 2 + cf.crd (t -ᵥ cf.i.center) 1 ^ 2 = 1 := by
    have h := cf.norm_sq_eq_crd (t -ᵥ cf.i.center)
    rw [← dist_eq_norm_vsub V, mem_sphere.mp ht] at h
    exact mul_left_cancel₀ hρ (by linear_combination -h)
  have h2 : cf.crd d 0 * cf.crd (t -ᵥ cf.i.center) 0 + cf.crd d 1 * cf.crd (t -ᵥ cf.i.center) 1
      = 0 := by
    rw [cf.inner_eq_crd] at hd
    simpa [hρ] using hd
  have key : (-cf.crd d 1) ^ 2 + cf.crd d 0 ^ 2 - (cf.crd d 1 * cf.crd (t -ᵥ cf.i.center) 0 -
      cf.crd d 0 * cf.crd (t -ᵥ cf.i.center) 1) ^ 2 = 0 := by
    linear_combination (cf.crd d 0 ^ 2 + cf.crd d 1 ^ 2) * (-h1) +
      (cf.crd d 0 * cf.crd (t -ᵥ cf.i.center) 0 + cf.crd d 1 * cf.crd (t -ᵥ cf.i.center) 1) * h2
  rw [formB_apply]
  simp only [lineVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact_mod_cast key

theorem formC_ptVec_lineVec (p q : P) (d : V) : formC (cf.ptVec p) (cf.lineVec q d) =
    ((cf.crd d 0 * cf.crd (p -ᵥ q) 1 - cf.crd d 1 * cf.crd (p -ᵥ q) 0 : ℝ) : ℂ) := by
  rw [← vsub_sub_vsub_cancel_right p q cf.i.center, cf.crd_sub, cf.crd_sub, formC_apply]
  simp only [ptVec, lineVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

theorem mem_iff_crd {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1) {q : P}
    (hq : q ∈ l) {d : V} (hd : d ∈ l.direction) (hd0 : d ≠ 0) (p : P) :
    p ∈ l ↔ cf.crd d 0 * cf.crd (p -ᵥ q) 1 = cf.crd d 1 * cf.crd (p -ᵥ q) 0 := by
  rw [← cf.exists_smul_eq_iff_crd hd0]
  constructor
  · intro hp
    exact exists_smul_eq_of_mem_direction hl hd hd0 (AffineSubspace.vsub_mem_direction hp hq)
  · rintro ⟨m, hm⟩
    rw [← vsub_vadd p q, ← hm]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ hd) hq

theorem pass_formA_iff (p : P) : cf.formA.pass (cf.sendPoint p) ↔ p ∈ cf.o := by
  have hρ : cf.i.radius ^ 2 ≠ 0 := pow_ne_zero 2 cf.i_pos.ne'
  rw [sendPoint, QuadraticForm.pass_mk, formA_ptVec, Complex.ofReal_eq_zero, div_eq_zero_iff,
    or_iff_left hρ, sub_eq_zero, mem_sphere, sq_eq_sq₀ dist_nonneg cf.o_pos.le]

theorem pass_formB_of_isTangent {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1)
    (hi : cf.i.IsTangent l) : formB.pass (cf.sendLine l) := by
  obtain ⟨t, ht⟩ := hi
  have hd := lineDir_spec hl
  rw [cf.sendLine_eq hl ht.mem_space hd.1 hd.2, QuadraticForm.pass_mk]
  refine cf.formB_lineVec ht.mem_sphere ?_
  have := ht.inner_left_eq_zero_of_mem
    (AffineSubspace.vadd_mem_of_mem_direction hd.1 ht.mem_space)
  simpa using this

theorem pass_formC_iff {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1) (p : P) :
    formC.pass (cf.sendPoint p) (cf.sendLine l) ↔ p ∈ l := by
  have hd := lineDir_spec hl
  rw [cf.sendLine_eq hl (linePoint_mem hl) hd.1 hd.2, sendPoint, LinearMap.BilinMap.pass_mk,
    formC_ptVec_lineVec, Complex.ofReal_eq_zero, sub_eq_zero,
    cf.mem_iff_crd hl (linePoint_mem hl) hd.1 hd.2]

theorem sendPoint_injective : Function.Injective cf.sendPoint := by
  intro p q h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have ha1 : a = 1 := by simpa [ptVec] using congrFun ha 2
  subst ha1
  have h0 : cf.crd (q -ᵥ cf.i.center) 0 = cf.crd (p -ᵥ cf.i.center) 0 := by
    simpa [ptVec] using congrFun ha 0
  have h1 : cf.crd (q -ᵥ cf.i.center) 1 = cf.crd (p -ᵥ cf.i.center) 1 := by
    simpa [ptVec] using congrFun ha 1
  exact (vsub_left_cancel (cf.eq_of_crd_eq h0 h1)).symm

theorem sendLine_injective {l l' : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1)
    (hl' : Module.finrank ℝ l'.direction = 1) (h : cf.sendLine l = cf.sendLine l') : l = l' := by
  have key {l l' : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1)
      (hl' : Module.finrank ℝ l'.direction = 1) (h : cf.sendLine l = cf.sendLine l') :
      l ≤ l' := fun p hp ↦ by
    rw [← cf.pass_formC_iff hl', ← h]
    exact (cf.pass_formC_iff hl p).mpr hp
  exact le_antisymm (key hl hl' h) (key hl' hl h.symm)

/-! ### Pairs of a vertex and an edge -/

/-- A vertex on the outer circle together with an edge through it tangent to the inner circle. -/
structure ValidPair (pq : P × AffineSubspace ℝ P) : Prop where
  hq : Module.finrank ℝ pq.2.direction = 1
  ho : pq.1 ∈ cf.o
  hi : cf.i.IsTangent pq.2
  hpq : pq.1 ∈ pq.2

theorem send_mem {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    (cf.sendPoint pq.1, cf.sendLine pq.2) ∈ s cf.formA formB formC :=
  ⟨(cf.pass_formA_iff _).mpr h.ho, cf.pass_formB_of_isTangent h.hq h.hi,
    (cf.pass_formC_iff h.hq _).mpr h.hpq⟩

/-- A valid pair as a point of `s`. -/
noncomputable def sendS (pq : P × AffineSubspace ℝ P) (h : cf.ValidPair pq) :
    s cf.formA formB formC :=
  ⟨_, cf.send_mem h⟩

/-- `(X, Y) ↦ (X', Y)` on the pairs of the two circles. -/
noncomputable abbrev fA : s cf.formA formB formC → s cf.formA formB formC :=
  Poncelet.flipAPair cf.formA formB formC

/-- `(X, Y) ↦ (X, Y')` on the pairs of the two circles. -/
noncomputable abbrev fB : s cf.formA formB formC → s cf.formA formB formC :=
  Poncelet.flipBPair cf.formA formB formC

theorem flipAPair_sendS {z z' : P × AffineSubspace ℝ P} (h : cf.ValidPair z)
    (h' : cf.ValidPair z') (h2 : z'.2 = z.2) (hne : z'.1 ≠ z.1) :
    cf.fA (cf.sendS z h) = cf.sendS z' h' :=
  Poncelet.flipAPair_eq _ _ _ (Module.finrank_fin_fun ℂ) cf.formA_nondegenerate
    formC_nondegenerate (by simp [sendS, h2])
    (fun e ↦ hne (cf.sendPoint_injective (congrArg (fun z ↦ z.1.1) e)))

theorem flipBPair_sendS {z z' : P × AffineSubspace ℝ P} (h : cf.ValidPair z)
    (h' : cf.ValidPair z') (h1 : z'.1 = z.1) (hne : z'.2 ≠ z.2) :
    cf.fB (cf.sendS z h) = cf.sendS z' h' :=
  Poncelet.flipBPair_eq _ _ _ (Module.finrank_fin_fun ℂ) formB_nondegenerate
    formC_nondegenerate (by simp [sendS, h1])
    (fun e ↦ hne (cf.sendLine_injective h'.hq h.hq (congrArg (fun z ↦ z.1.2) e)))

/-! ### The next vertex and edge -/

/-- The other intersection of the edge with the outer circle. -/
noncomputable def nextPoint (pq : P × AffineSubspace ℝ P) : P :=
  cf.o.secondInter pq.1 (lineDir pq.2)

/-- The other tangent to the inner circle through `p`. -/
noncomputable def nextLine (p : P) (l : AffineSubspace ℝ P) : AffineSubspace ℝ P :=
  Classical.epsilon fun l' ↦ l' ∈ cf.i.tangentsFrom p ∧ l' ≠ l

/-- The next pair of vertex and edge on a Poncelet polygon. -/
noncomputable def euNext (pq : P × AffineSubspace ℝ P) : P × AffineSubspace ℝ P :=
  (cf.nextPoint pq, cf.nextLine (cf.nextPoint pq) pq.2)

theorem nextPoint_mem_o {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    cf.nextPoint pq ∈ cf.o :=
  (Sphere.secondInter_mem _).mpr h.ho

theorem nextPoint_mem {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    cf.nextPoint pq ∈ pq.2 :=
  AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ _ (lineDir_spec h.hq).1) h.hpq

theorem nextPoint_ne {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    cf.nextPoint pq ≠ pq.1 := by
  intro heq
  rw [nextPoint, Sphere.secondInter_eq_self_iff] at heq
  obtain ⟨t, ht⟩ := h.hi
  obtain ⟨m, hm⟩ := exists_smul_eq_of_mem_direction h.hq (lineDir_spec h.hq).1
    (lineDir_spec h.hq).2 (AffineSubspace.vsub_mem_direction ht.mem_space h.hpq)
  have hlt := cf.inside t ht.mem_sphere
  have hp : dist pq.1 cf.o.center = cf.o.radius := mem_sphere.mp h.ho
  rw [dist_eq_norm_vsub V] at hp hlt
  have hsum : t -ᵥ cf.o.center = m • lineDir pq.2 + (pq.1 -ᵥ cf.o.center) := by
    rw [hm, vsub_add_vsub_cancel]
  have : cf.o.radius ^ 2 ≤ ‖t -ᵥ cf.o.center‖ ^ 2 := by
    rw [hsum, norm_add_sq_real, real_inner_smul_left, heq, hp]
    nlinarith [sq_nonneg ‖m • lineDir pq.2‖]
  have := (sq_le_sq₀ cf.o_pos.le (norm_nonneg _)).mp this
  linarith

theorem mem_tangentsFrom {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1)
    (hi : cf.i.IsTangent l) {p : P} (hp : p ∈ l) : l ∈ cf.i.tangentsFrom p := by
  obtain ⟨t, ht⟩ := hi
  refine ⟨⟨t, ht.mem_sphere, ?_⟩, hp⟩
  exact (ht.eq_orthRadius_of_finrank_add_one_eq cf.i_pos.ne' (by rw [hl, hrank.out])).symm

theorem finrank_of_mem_tangentSet {l : AffineSubspace ℝ P} (hl : l ∈ cf.i.tangentSet) :
    Module.finrank ℝ l.direction = 1 := by
  obtain ⟨t, ht, rfl⟩ := hl
  have hne : t ≠ cf.i.center := by
    rintro rfl
    have := mem_sphere.mp ht
    rw [dist_self] at this
    exact cf.i_pos.ne this
  have := Sphere.finrank_orthRadius (s := cf.i) hne
  rw [hrank.out] at this
  omega

theorem nextLine_spec {l : AffineSubspace ℝ P} (hl : Module.finrank ℝ l.direction = 1)
    (hi : cf.i.IsTangent l) {p : P} (hp : p ∈ l) (hpo : p ∈ cf.o) :
    cf.nextLine p l ∈ cf.i.tangentsFrom p ∧ cf.nextLine p l ≠ l := by
  refine Classical.epsilon_spec (p := fun l' ↦ l' ∈ cf.i.tangentsFrom p ∧ l' ≠ l) ?_
  have hmem := cf.mem_tangentsFrom hl hi hp
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp
    (Sphere.ncard_tangentsFrom_eq_two_of_radius_lt_dist cf.i_pos
      (radius_lt_of_inside' cf.i cf.o cf.i_pos cf.inside hpo))
  rw [hset] at hmem ⊢
  rcases hmem with hx | hy
  · exact ⟨y, by simp, by rw [hx]; exact hxy.symm⟩
  · exact ⟨x, by simp, by rw [Set.mem_singleton_iff.mp hy]; exact hxy⟩

theorem validPair_nextPoint {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    cf.ValidPair (cf.nextPoint pq, pq.2) :=
  ⟨h.hq, cf.nextPoint_mem_o h, h.hi, cf.nextPoint_mem h⟩

theorem validPair_euNext {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    cf.ValidPair (cf.euNext pq) := by
  have hs := (cf.nextLine_spec h.hq h.hi (cf.nextPoint_mem h) (cf.nextPoint_mem_o h)).1
  exact ⟨cf.finrank_of_mem_tangentSet hs.1, cf.nextPoint_mem_o h,
    Sphere.isTangent_of_mem_tangentsFrom hs, Sphere.mem_of_mem_tangentsFrom hs⟩

theorem euNext_mem_prev {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    (cf.euNext pq).1 ∈ pq.2 :=
  cf.nextPoint_mem h

theorem euNext_fst_ne {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    (cf.euNext pq).1 ≠ pq.1 :=
  cf.nextPoint_ne h

theorem euNext_snd_ne {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    (cf.euNext pq).2 ≠ pq.2 :=
  (cf.nextLine_spec h.hq h.hi (cf.nextPoint_mem h) (cf.nextPoint_mem_o h)).2

/-- One step of the polygon is `flipBPair ∘ flipAPair` on `s`. -/
theorem flip_sendS {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) :
    cf.fB (cf.fA
      (cf.sendS pq h)) = cf.sendS (cf.euNext pq) (cf.validPair_euNext h) := by
  rw [cf.flipAPair_sendS h (cf.validPair_nextPoint h) rfl (cf.nextPoint_ne h)]
  exact cf.flipBPair_sendS _ _ rfl (cf.euNext_snd_ne h)

theorem validPair_iterate_euNext {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) (i : ℕ) :
    cf.ValidPair (cf.euNext^[i] pq) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact cf.validPair_euNext ih


theorem iterate_euNext_mem_prev {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) (i : ℕ) :
    (cf.euNext^[i + 1] pq).1 ∈ (cf.euNext^[i] pq).2 := by
  rw [Function.iterate_succ_apply']
  exact cf.euNext_mem_prev (cf.validPair_iterate_euNext h _)

theorem iterate_euNext_fst_ne {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) (i : ℕ) :
    (cf.euNext^[i + 1] pq).1 ≠ (cf.euNext^[i] pq).1 := by
  rw [Function.iterate_succ_apply']
  exact cf.euNext_fst_ne (cf.validPair_iterate_euNext h _)

theorem iterate_euNext_snd_ne {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) (i : ℕ) :
    (cf.euNext^[i + 1] pq).2 ≠ (cf.euNext^[i] pq).2 := by
  rw [Function.iterate_succ_apply']
  exact cf.euNext_snd_ne (cf.validPair_iterate_euNext h _)

noncomputable
def polygon (pq : P × AffineSubspace ℝ P) (n : ℕ) (i : Fin n) : P := (cf.euNext^[i] pq).1

theorem inscribe_polygon {pq : P × AffineSubspace ℝ P}
    (h : cf.ValidPair pq)
    (n : ℕ) [NeZero n] :
    Inscribe (cf.polygon pq n) cf.o := by
  intro i
  exact (cf.validPair_iterate_euNext h i).ho

theorem circumscribe_polygon {pq : P × AffineSubspace ℝ P}
    (h : cf.ValidPair pq)
    {n : ℕ} [NeZero n] (hclose : cf.euNext^[n] pq = pq) :
    Circumscribe (cf.polygon pq n) cf.i := by
  rintro ⟨i, hin⟩
  have hclose' : cf.polygon pq n (⟨i, hin⟩ + 1) = (cf.euNext^[i + 1] pq).1 := by
    unfold polygon
    by_cases hin' : i + 1 < n
    · congrm (cf.euNext^[?_] pq).1
      rw [Fin.val_add_one_of_lt' hin']
    · have hieq : i + 1 = n := le_antisymm (Nat.add_one_le_iff.mpr hin) (not_lt.mp hin')
      rw [hieq, hclose]
      trans (cf.euNext^[0] pq).1
      · congrm (cf.euNext^[?_] pq).1
        rw [Fin.val_eq_zero_iff,← Fin.val_eq_val, Fin.val_add]
        simp [hieq]
      · simp
  convert (cf.validPair_iterate_euNext h i).hi
  refine eq_affineSpan_of_finrank_eq_one ?_ (cf.validPair_iterate_euNext h i).hq
    (cf.validPair_iterate_euNext h i).hpq ?_
  · rw [hclose']
    exact (cf.iterate_euNext_fst_ne h i).symm
  · rw [hclose']
    exact cf.iterate_euNext_mem_prev h i

theorem isProperPolygon_polygon {pq : P × AffineSubspace ℝ P}
    (h : cf.ValidPair pq)
    {n : ℕ} [NeZero n] (hclose : cf.euNext^[n] pq = pq) :
    IsProperPolygon (cf.polygon pq n) := by
  have hclose' (i : ℕ) (hin : i < n) :
      (cf.euNext^[(⟨i, hin⟩ + 1 : Fin n)] pq) = (cf.euNext^[i + 1] pq) := by
    by_cases hin' : i + 1 < n
    · congrm (cf.euNext^[?_] pq)
      rw [Fin.val_add_one_of_lt' hin']
    · have hieq : i + 1 = n := le_antisymm (Nat.add_one_le_iff.mpr hin) (not_lt.mp hin')
      rw [hieq, hclose]
      trans (cf.euNext^[0] pq)
      · congrm (cf.euNext^[?_] pq)
        rw [Fin.val_eq_zero_iff, ← Fin.val_eq_val, Fin.val_add]
        simp [hieq]
      · simp
  have hclose1 (i : ℕ) (hin : i < n) :
      cf.polygon pq n (⟨i, hin⟩ + 1) = (cf.euNext^[i + 1] pq).1 :=
    congr($(hclose' i hin).1)
  have hclose2 (i : ℕ) (hin : i < n) :
      cf.polygon pq n (⟨i, hin⟩ + 2) = (cf.euNext^[i + 2] pq).1 := by
    trans cf.polygon pq n (⟨i, hin⟩ + 1 + 1)
    · rw [add_assoc]
      congr 2
      grind -- why do we need grind for 2 = 1 + 1
    rw [polygon, hclose']
    rw [Function.iterate_succ_apply']
    rw [hclose']
    rw [← Function.iterate_succ_apply' cf.euNext]
  rintro ⟨i, hin⟩
  constructor
  · rw [hclose1]
    exact (cf.iterate_euNext_fst_ne h i).symm
  · rw [hclose1, hclose2]
    unfold polygon
    simp only
    rw [eq_affineSpan_of_finrank_eq_one (cf.iterate_euNext_fst_ne h i).symm
      (cf.validPair_iterate_euNext h i).hq (cf.validPair_iterate_euNext h i).hpq
      (cf.iterate_euNext_mem_prev h i)]
    rw [eq_affineSpan_of_finrank_eq_one (cf.iterate_euNext_fst_ne h (i + 1)).symm
      (cf.validPair_iterate_euNext h (i + 1)).hq
      (cf.validPair_iterate_euNext h (i + 1)).hpq
      (cf.iterate_euNext_mem_prev h (i + 1))]
    exact (cf.iterate_euNext_snd_ne h i).symm

theorem iterate_flip_sendS {pq : P × AffineSubspace ℝ P} (h : cf.ValidPair pq) (k : ℕ) :
    (cf.fB ∘ cf.fA)^[k]
      (cf.sendS pq h) = cf.sendS (cf.euNext^[k] pq) (cf.validPair_iterate_euNext h k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.comp_apply, cf.flip_sendS]
    congr 1
    rw [Function.iterate_succ_apply']

omit hrank in
/-- Two circles, one strictly inside the other, are not tangent: in units of the inner radius, with
`d` the distance of the centres and `r` the outer radius, `d ≠ |r - 1|` and `d ≠ r + 1`. -/
theorem sq_sub_sq_ne {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) (h : 1 < |d - r|) :
    (d ^ 2 - 1 - r ^ 2) ^ 2 ≠ 4 * r ^ 2 := by
  intro heq
  have hfac : (d - r - 1) * (d - r + 1) * ((d + r + 1) * (d + r - 1)) = 0 := by
    linear_combination heq
  have h1 : 0 < (d - r - 1) * (d - r + 1) := by
    have : 1 < (d - r) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (d - r)]
    nlinarith
  have h3 : 0 < d + r - 1 := by
    by_contra! hle
    have : |d - r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have h2 : 0 < (d + r + 1) * (d + r - 1) := mul_pos (by linarith) h3
  exact (mul_pos h1 h2).ne' hfac

/-- **The two circles meet transversally** in the complex projective plane: the outer circle `A`
and the inner circle (which is its own dual conic for `B` and `C`) are not tangent anywhere, at
the circular points at infinity because the centres differ, and elsewhere because one circle is
strictly inside the other. -/
theorem transversal : Poncelet.Transversal cf.formA formB formC := by
  intro X Y hX hY hAX hBY α β h1 h2
  set a : ℂ := (cf.ctr 0 : ℂ)
  set b : ℂ := (cf.ctr 1 : ℂ)
  set r : ℂ := (cf.rad : ℂ)
  have hY0 : Y 0 = 2 * α * (X 0 - a * X 2) := by
    have := h1 (Pi.single 0 1)
    simp [QuadraticMap.polar, cf.formA_apply, formC_apply] at this
    linear_combination -this
  have hY1 : Y 1 = 2 * α * (X 1 - b * X 2) := by
    have := h1 (Pi.single 1 1)
    simp [QuadraticMap.polar, cf.formA_apply, formC_apply] at this
    linear_combination -this
  have hY2 : Y 2 = 2 * α * (-a * (X 0 - a * X 2) - b * (X 1 - b * X 2) - r ^ 2 * X 2) := by
    have := h1 (Pi.single 2 1)
    simp [QuadraticMap.polar, cf.formA_apply, formC_apply] at this
    linear_combination -this
  have hX0 : X 0 = 2 * β * Y 0 := by
    have := h2 (Pi.single 0 1)
    simp [QuadraticMap.polar, formB_apply, formC_apply] at this
    linear_combination -this
  have hX1 : X 1 = 2 * β * Y 1 := by
    have := h2 (Pi.single 1 1)
    simp [QuadraticMap.polar, formB_apply, formC_apply] at this
    linear_combination -this
  have hX2 : X 2 = -2 * β * Y 2 := by
    have := h2 (Pi.single 2 1)
    simp [QuadraticMap.polar, formB_apply, formC_apply] at this
    linear_combination -this
  -- the real geometry: distance of the centres and non-tangency
  set d : ℝ := dist cf.o.center cf.i.center / cf.i.radius
  have hρ := cf.i_pos
  have hd0 : 0 ≤ d := div_nonneg dist_nonneg hρ.le
  have hdne : d ≠ 0 := div_ne_zero (dist_ne_zero.mpr cf.center) hρ.ne'
  have hu : cf.ctr 0 ^ 2 + cf.ctr 1 ^ 2 = d ^ 2 := by
    have h := cf.norm_sq_eq_crd (cf.o.center -ᵥ cf.i.center)
    rw [← dist_eq_norm_vsub V] at h
    simp only [d, ctr, div_pow]
    field_simp
    linear_combination -h
  have hineq : 1 < |d - cf.rad| := by
    have h := radius_lt_of_inside'' cf.i_pos cf.inside
    have : d - cf.rad = (dist cf.o.center cf.i.center - cf.o.radius) / cf.i.radius := by
      simp only [d, rad]; ring
    rw [this, abs_div, abs_of_pos hρ, one_lt_div hρ]
    exact h
  have hu' : a ^ 2 + b ^ 2 = ((d ^ 2 : ℝ) : ℂ) := by
    simp only [a, b]; exact_mod_cast hu
  -- the equations of the common tangency
  set μ := 4 * α * β
  have E1 : X 0 = μ * (X 0 - a * X 2) := by linear_combination hX0 + 2 * β * hY0
  have E2 : X 1 = μ * (X 1 - b * X 2) := by linear_combination hX1 + 2 * β * hY1
  have E3 : X 2 = μ * (a * (X 0 - a * X 2) + b * (X 1 - b * X 2) + r ^ 2 * X 2) := by
    linear_combination hX2 - 2 * β * hY2
  have E4 : (X 0 - a * X 2) ^ 2 + (X 1 - b * X 2) ^ 2 - r ^ 2 * X 2 ^ 2 = 0 := by
    rw [cf.formA_apply] at hAX; exact hAX
  have E5 : X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 = 0 := by
    rw [formB_apply] at hBY
    linear_combination (X 0 + 2 * β * Y 0) * hX0 + (X 1 + 2 * β * Y 1) * hX1 -
      (X 2 - 2 * β * Y 2) * hX2 + 4 * β ^ 2 * hBY
  by_cases hz : X 2 = 0
  · -- at infinity: the circular points, where the circles are tangent only if concentric
    rw [hz] at E1 E2 E3 E5
    have hX0ne : X 0 ≠ 0 := by
      intro h0
      apply hX
      have h1' : X 1 = 0 := by
        rw [h0] at E5
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linear_combination E5)
      funext i
      fin_cases i
      · exact h0
      · exact h1'
      · exact hz
    have hμ : μ = 1 := by
      have : (μ - 1) * X 0 = 0 := by linear_combination -E1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hX0ne)
    have h3 : a * X 0 + b * X 1 = 0 := by
      rw [hμ] at E3
      linear_combination -E3
    have h4 : (a ^ 2 + b ^ 2) * X 0 ^ 2 = 0 := by
      linear_combination (a * X 0 - b * X 1) * h3 + b ^ 2 * E5
    have h5 : a ^ 2 + b ^ 2 = 0 := (mul_eq_zero.mp h4).resolve_right (pow_ne_zero 2 hX0ne)
    rw [hu'] at h5
    have : d ^ 2 = 0 := by exact_mod_cast h5
    exact hdne (pow_eq_zero_iff two_ne_zero |>.mp this)
  · -- a finite point: the circles would be tangent
    have hPa : (μ - 1) * (X 0 - a * X 2) = a * X 2 := by linear_combination -E1
    have hQb : (μ - 1) * (X 1 - b * X 2) = b * X 2 := by linear_combination -E2
    have hμr : μ ^ 2 * r ^ 2 = 1 := by
      have : (μ ^ 2 * r ^ 2 - 1) * X 2 ^ 2 = 0 := by
        linear_combination E5 - (X 0 + μ * (X 0 - a * X 2)) * E1 -
          (X 1 + μ * (X 1 - b * X 2)) * E2 - μ ^ 2 * E4
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hz))
    have hkey : μ * (a ^ 2 + b ^ 2) = (μ - 1) * (1 - μ * r ^ 2) := by
      have : (μ * (a ^ 2 + b ^ 2) - (μ - 1) * (1 - μ * r ^ 2)) * X 2 = 0 := by
        linear_combination -(μ - 1) * E3 - μ * a * hPa - μ * b * hQb
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hz)
    set u := a ^ 2 + b ^ 2
    have h1' : μ * (u - 1 - r ^ 2) = -2 := by linear_combination hkey - hμr
    have h2' : (u - 1 - r ^ 2) ^ 2 = 4 * r ^ 2 := by
      linear_combination -(u - 1 - r ^ 2) ^ 2 * hμr + r ^ 2 * (μ * (u - 1 - r ^ 2) - 2) * h1'
    rw [hu'] at h2'
    have h3 : (((d ^ 2 - 1 - cf.rad ^ 2) ^ 2 : ℝ) : ℂ) = ((4 * cf.rad ^ 2 : ℝ) : ℂ) := by
      push_cast at h2' ⊢
      exact h2'
    have : (d ^ 2 - 1 - cf.rad ^ 2) ^ 2 = 4 * cf.rad ^ 2 := Complex.ofReal_injective h3
    exact sq_sub_sq_ne hd0 (div_pos cf.o_pos hρ) hineq this

/-- **The closure**: if a Poncelet polygon exists, the polygon starting from any valid pair
closes up after `n` steps. -/
theorem iterate_euNext_eq_self {n : ℕ} [NeZero n] {a : Fin n → P} (hao : Inscribe a cf.o)
    (hai : Circumscribe a cf.i) (ha : IsProperPolygon a) {pq : P × AffineSubspace ℝ P}
    (h : cf.ValidPair pq) : cf.euNext^[n] pq = pq := by
  have hq (j : Fin n) : cf.ValidPair (a j, line[ℝ, a j, a (j + 1)]) :=
    ⟨finrank_direction_affineSpan_eq_two (ha j).1, hao j, hai j, mem_affineSpan ℝ (by simp)⟩
  have hstep (j : Fin n) : cf.fB (cf.fA (cf.sendS _ (hq j))) = cf.sendS _ (hq (j + 1)) := by
    have hmid : cf.ValidPair (a (j + 1), line[ℝ, a j, a (j + 1)]) :=
      ⟨(hq j).hq, hao (j + 1), hai j, mem_affineSpan ℝ (by simp)⟩
    rw [cf.flipAPair_sendS (hq j) hmid rfl (ha j).1.symm]
    refine cf.flipBPair_sendS hmid _ rfl ?_
    simp only
    have e : j + 1 + 1 = j + 2 := by grind
    rw [e]
    exact (ha j).2.symm
  have hfin0 : Fin.ofNat n 0 = 0 := by ext; simp
  have hsucc (k : ℕ) : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
    ext
    simp [Fin.val_add, Nat.add_mod]
  have hiter (k : ℕ) :
      (cf.fB ∘ cf.fA)^[k] (cf.sendS _ (hq 0)) = cf.sendS _ (hq (Fin.ofNat n k)) := by
    induction k with
    | zero => rw [hfin0]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply, hstep, hsucc]
  have hz0 : (cf.fB ∘ cf.fA)^[n] (cf.sendS _ (hq 0)) = cf.sendS _ (hq 0) := by
    rw [hiter, show Fin.ofNat n n = 0 by ext; simp]
  have hsemi : Function.Semiconj cf.fA (cf.fB ∘ cf.fA) (cf.fA ∘ cf.fB) := fun _ ↦ rfl
  have h0 : (cf.fA ∘ cf.fB)^[n] (cf.fA (cf.sendS _ (hq 0))) = cf.fA (cf.sendS _ (hq 0)) := by
    rw [← hsemi.iterate_right n, hz0]
  have hy := Poncelet.iterate_eq_of_iterate_eq_flipPair _ _ _ (Module.finrank_fin_fun ℂ)
    cf.formA_nondegenerate formB_nondegenerate formC_nondegenerate cf.transversal n _ h0
    (cf.fA (cf.sendS pq h))
  rw [← hsemi.iterate_right n] at hy
  have hy := Poncelet.flipAPair_injective _ _ _ (Module.finrank_fin_fun ℂ) cf.formA_nondegenerate
    formC_nondegenerate hy
  rw [cf.iterate_flip_sendS h] at hy
  ext1
  · exact cf.sendPoint_injective (congrArg (fun z ↦ z.1.1) hy)
  · exact cf.sendLine_injective (cf.validPair_iterate_euNext h n).hq h.hq
      (congrArg (fun z ↦ z.1.2) hy)

end EuConfig

theorem EuclideanGeometry.poncelet_of_center_ne {o i : Sphere P}
    (ho : 0 < o.radius) (hi : 0 < i.radius) (hinside : ∀ p ∈ i, dist p o.center < o.radius)
    (hcenter : o.center ≠ i.center)
    {n : ℕ} [NeZero n] {a : Fin n → P}
    (hao : Inscribe a o) (hai : Circumscribe a i) (ha : IsProperPolygon a)
    {p : P} (hp : p ∈ o) :
    ∃ b : Fin n → P, b 0 = p ∧ Inscribe b o ∧ Circumscribe b i ∧ IsProperPolygon b := by
  let cf : EuConfig P := {
    o := o
    i := i
    o_pos := ho
    i_pos := hi
    inside := hinside
    center := hcenter
  }
  have hpi : i.radius < dist p i.center := radius_lt_of_inside' _ _ hi hinside hp
  obtain ⟨l, hldim, hpmem, hl⟩ := exists_IsTangent hi hpi.le
  have hvalid : cf.ValidPair (p, l) := ⟨hldim, hp, hl, hpmem⟩
  have hclose := cf.iterate_euNext_eq_self hao hai ha hvalid
  exact ⟨cf.polygon (p, l) n, by simp [EuConfig.polygon], cf.inscribe_polygon hvalid n,
    cf.circumscribe_polygon hvalid hclose, cf.isProperPolygon_polygon hvalid hclose⟩

namespace Concentric

noncomputable
def send {x y : V} (hx0 : x ≠ 0) (hy0 : y ≠ 0) {r : ℝ} (hr : 0 < r)
    (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hxy : ⟪x, y⟫ = 0) : V ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (⟪v, x⟫, ⟪v, y⟫)
  map_add' a b := by ext <;> simp [inner_add_left]
  map_smul' m a := by ext <;> simp [real_inner_smul_left]
  invFun xy := (xy.1 / r ^ 2) • x + (xy.2 / r ^ 2) • y
  left_inv := by
    intro v
    simp only
    suffices (⟪v, x⟫ / ‖x‖ ^ 2) • x +
        (⟪v, y⟫ / ‖y‖ ^ 2) • y = v by
      simpa [hx, hy]
    rw [← basis_two' hx0 hy0 hxy]
  right_inv := by
    have ho20 : r ^ 2 ≠ 0 := by simpa using hr.ne.symm
    have hyx : ⟪y, x⟫ = 0 := real_inner_comm x _ ▸ hxy
    intro x
    ext
    · simp [inner_add_left, real_inner_smul_left, hyx, hx, ho20]
    · simp [inner_add_left, real_inner_smul_left, hxy, hy, ho20]

theorem send_orth {x y : V} (hx0 : x ≠ 0) (hy0 : y ≠ 0) {r : ℝ} (hr : 0 < r)
    (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hxy : ⟪x, y⟫ = 0)
    (u v : V) : ⟪u, v⟫ = 0 ↔
    (send hx0 hy0 hr hx hy hxy u).1 * (send hx0 hy0 hr hx hy hxy v).1 +
    (send hx0 hy0 hr hx hy hxy u).2 * (send hx0 hy0 hr hx hy hxy v).2 = 0 := by
  have ho20 : r ^ 2 ≠ 0 := by simpa using hr.ne.symm
  have hyx : ⟪y, x⟫ = 0 := real_inner_comm x _ ▸ hxy
  obtain ⟨a, b, hu⟩ := basis_two hx0 hy0 hxy u
  obtain ⟨c, d, hv⟩ := basis_two hx0 hy0 hxy v
  unfold send
  suffices c * (a * r ^ 2) + d * (b * r ^ 2) = 0 ↔
    a * r ^ 2 * (c * r ^ 2) + b * r ^ 2 * (d * r ^ 2) = 0 by
    simpa [hu, hv, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hxy, hyx, hx, hy]
  conv_lhs => rw [← mul_left_inj' ho20]
  constructor <;> intro h <;> linear_combination h

theorem send_orth' {x y : V} (hx0 : x ≠ 0) (hy0 : y ≠ 0) {r : ℝ} (hr : 0 < r)
    (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hxy : ⟪x, y⟫ = 0)
    (u v : ℝ × ℝ) : ⟪(send hx0 hy0 hr hx hy hxy).symm u, (send hx0 hy0 hr hx hy hxy).symm v⟫ = 0 ↔
      u.1 * v.1 + u.2 * v.2 = 0 := by
  simp [Concentric.send_orth hx0 hy0 hr hx hy hxy]

theorem send_norm {x y : V} (hx0 : x ≠ 0) (hy0 : y ≠ 0) {r : ℝ} (hr : 0 < r)
    (hx : ‖x‖ = r) (hy : ‖y‖ = r)
    (hxy : ⟪x, y⟫ = 0)
    (v : ℝ × ℝ) : ‖(send hx0 hy0 hr hx hy hxy).symm v‖ ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / r ^ 2 := by
    have hyx : ⟪y, x⟫ = 0 := real_inner_comm x _ ▸ hxy
    simp only [LinearEquiv.coe_symm_mk', send]
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hxy, hyx]
    simp [hx, hy, field]

noncomputable
def rotate {sin cos : ℝ} {r : ℝ} (hr : 0 < r) (hsincos : sin ^ 2 + cos ^ 2 = r ^ 4) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun xy := ((cos * xy.1 - sin * xy.2) / r ^ 2,
      (sin * xy.1 + cos * xy.2) / r ^ 2)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' m a := by ext <;> simp <;> ring
  invFun xy := ((cos * xy.1 + sin * xy.2) / r ^ 2,
      (-sin * xy.1 + cos * xy.2) / r ^ 2)
  left_inv := by
    intro x
    ext
    · simp only
      suffices (sin ^ 2 + cos ^ 2) / r ^ 4 * x.1 = x.1 by
        linear_combination this
      rw [hsincos]
      field
    · simp only
      suffices (sin ^ 2 + cos ^ 2) / r ^ 4 * x.2 = x.2 by
        linear_combination this
      rw [hsincos]
      field
  right_inv := by
    intro x
    ext
    · simp only
      suffices (sin ^ 2 + cos ^ 2) / r ^ 4 * x.1 = x.1 by
        linear_combination this
      rw [hsincos]
      field
    · simp only
      suffices (sin ^ 2 + cos ^ 2) / r ^ 4 * x.2 = x.2 by
        linear_combination this
      rw [hsincos]
      field

theorem rotate_orth {sin cos : ℝ} {r : ℝ} (hr : 0 < r) (hsincos : sin ^ 2 + cos ^ 2 = r ^ 4)
    (u v : ℝ × ℝ) : u.1 * v.1 + u.2 * v.2 = 0 ↔
    (rotate hr hsincos u).1 * (rotate hr hsincos v).1 +
    (rotate hr hsincos u).2 * (rotate hr hsincos v).2 = 0 := by
  suffices u.1 * v.1 + u.2 * v.2 = 0 ↔
    (cos * u.1 - sin * u.2) * (cos * v.1 - sin * v.2) +
    (sin * u.1 + cos * u.2) * (sin * v.1 + cos * v.2) = 0 by
    simpa [rotate, div_mul_div_comm, ← add_div, hr.ne.symm]
  trans (sin ^ 2 + cos ^ 2) * (u.1 * v.1 + u.2 * v.2) = 0
  · rw [hsincos]
    simp [hr.ne.symm]
  · congrm ?_ = 0
    ring

theorem rotate_norm {sin cos : ℝ} {r : ℝ} (hr : 0 < r) (hsincos : sin ^ 2 + cos ^ 2 = r ^ 4)
    (u : ℝ × ℝ) : (rotate hr hsincos u).1 ^ 2 + (rotate hr hsincos u).2 ^ 2 =
    u.1 ^ 2 + u.2 ^ 2 := by
  simp only [neg_mul, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, rotate]
  suffices (sin ^ 2 + cos ^ 2) * (u.1 ^ 2 + u.2 ^ 2) / r ^ 4 = u.1 ^ 2 + u.2 ^ 2 by
    linear_combination this
  rw [hsincos]
  field

end Concentric

theorem EuclideanGeometry.poncelet_of_center_eq {o i : Sphere P}
    (ho : 0 < o.radius)
    (hcenter : o.center = i.center)
    {n : ℕ} [NeZero n] {a : Fin n → P}
    (hao : Inscribe a o) (hai : Circumscribe a i) (ha : IsProperPolygon a)
    {p : P} (hp : p ∈ o) :
    ∃ b : Fin n → P, b 0 = p ∧ Inscribe b o ∧ Circumscribe b i ∧ IsProperPolygon b := by
  have ho20 : o.radius ^ 2 ≠ 0 := by simpa using ho.ne.symm
  have ha0 : dist (a 0) o.center = o.radius := by simpa using hao 0
  have hx : ‖(a 0) -ᵥ o.center‖ = o.radius := by simpa [dist_eq_norm_vsub] using ha0
  have hx0 : a 0 -ᵥ o.center ≠ 0 := by
    contrapose! hx
    rw [hx]
    simpa using ho.ne
  let xAxis := line[ℝ, o.center, a 0]
  have hxrank : Module.finrank ℝ xAxis.direction = 1 := by
    apply finrank_direction_affineSpan_eq_two
    obtain ha := hao 0
    rw [← Sphere.mem_coe'] at ha
    contrapose! ha
    simpa [ha] using ho.ne
  let yAxis := AffineSubspace.mk' o.center xAxis.directionᗮ
  have hyrank : Module.finrank ℝ yAxis.direction = 1 := by
    rw [← add_right_inj (Module.finrank ℝ xAxis.direction)]
    unfold yAxis
    rw [AffineSubspace.direction_mk', Submodule.finrank_add_finrank_orthogonal]
    simp [hxrank, hrank.out]
  have : Nontrivial yAxis.direction := by
    apply (Module.finrank_pos_iff_of_free ℝ _).mp
    simp [hyrank]
  obtain ⟨⟨y, hymem⟩, hy⟩ : ∃ y : yAxis.direction, ‖y‖ = o.radius := exists_norm_eq _ ho.le
  have hy : ‖y‖ = o.radius := by simpa using hy
  have hy0 : y ≠ 0 := fun hy0 ↦ by
    simp [hy0, ho.ne] at hy
  have hxy : ⟪a 0 -ᵥ o.center, y⟫ = 0 := by
    unfold yAxis at hymem
    simp_rw [AffineSubspace.direction_mk', Submodule.mem_orthogonal] at hymem
    apply hymem
    unfold xAxis
    apply AffineSubspace.vsub_mem_direction <;>
    · apply mem_affineSpan
      simp
  have hyx : ⟪y, a 0 -ᵥ o.center⟫ = 0 := real_inner_comm (a 0 -ᵥ o.center) _ ▸ hxy
  let cos := ⟪p -ᵥ o.center, a 0 -ᵥ o.center⟫
  let sin := ⟪p -ᵥ o.center, y⟫
  have hsincos : sin ^ 2 + cos ^ 2 = o.radius ^ 4 := by
    unfold sin cos
    suffices ⟪p -ᵥ o.center, a 0 -ᵥ o.center⟫ ^ 2 / ‖a 0 -ᵥ o.center‖ ^ 2
      + ⟪p -ᵥ o.center, y⟫ ^ 2 / ‖y‖ ^ 2 = o.radius ^ 2 by
      rw [hy, hx] at this
      field_simp at this
      linear_combination this
    rw [proj_two hx0 hy0 hxy]
    rw [← dist_eq_norm_vsub]
    congrm ?_ ^ 2
    simpa using hp
  let av (i : Fin n) := a i -ᵥ o.center
  let send : V ≃ₗ[ℝ] (ℝ × ℝ) := Concentric.send hx0 hy0 ho hx hy hxy
  let rotate : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := Concentric.rotate ho hsincos
  let full : P →ᵃ[ℝ] P := {
    toFun p := send.symm (rotate (send (p -ᵥ o.center))) +ᵥ o.center
    linear := send ≪≫ₗ rotate ≪≫ₗ send.symm
    map_vadd' p v := by simp [vadd_vadd, ← map_add, vadd_vsub_assoc]
  }
  have hfull (i : Fin n) : full (a i) = send.symm (rotate (send (av i))) +ᵥ o.center := rfl
  have hfl (v : V) : send.symm (rotate (send (v))) = full.linear v := rfl
  use fun i ↦ full (a i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only
    symm
    rw [hfull, eq_vadd_iff_vsub_eq]
    suffices p -ᵥ o.center =
        (⟪p -ᵥ o.center, a 0 -ᵥ o.center⟫ * o.radius ^ 2 / o.radius ^ 2 / o.radius ^ 2)
          • (a 0 -ᵥ o.center) +
        (⟪p -ᵥ o.center, y⟫ * o.radius ^ 2 / o.radius ^ 2 / o.radius ^ 2) • y by
      simpa [rotate, Concentric.rotate, send, Concentric.send, av, cos, sin,
        ← dist_eq_norm_vsub, ha0, hxy]
    suffices p -ᵥ o.center =
        (⟪p -ᵥ o.center, a 0 -ᵥ o.center⟫ / ‖a 0 -ᵥ o.center‖ ^ 2) • (a 0 -ᵥ o.center) +
        (⟪p -ᵥ o.center, y⟫ / ‖y‖ ^ 2) • y by
      rw [hy, hx] at this
      convert this using 3
      <;> field
    exact basis_two' hx0 hy0 hxy (p -ᵥ o.center)
  · intro i
    suffices ‖((rotate (send (av i))).1 / o.radius ^ 2) • (a 0 -ᵥ o.center) +
        ((rotate (send (av i))).2 / o.radius ^ 2) • y‖ = o.radius by
      simpa [hfull, ← Sphere.mem_coe']
    rw [← sq_eq_sq₀ (by simp) ho.le]
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hxy, hyx, ]
    suffices (rotate (send (av i))).1 / o.radius ^ 2 *
        ((rotate (send (av i))).1 / o.radius ^ 2 * o.radius ^ 2) +
        (rotate (send (av i))).2 / o.radius ^ 2 *
        ((rotate (send (av i))).2 / o.radius ^ 2 * o.radius ^ 2) =
        o.radius ^ 2 by
      simpa [hy, hx]
    suffices (rotate (send (av i))).1 ^ 2 + (rotate (send (av i))).2 ^ 2 = o.radius ^ 4 by
      field_simp
      linear_combination this
    unfold rotate
    suffices (sin ^ 2 + cos ^ 2) * ((send (av i)).1 ^ 2 + (send (av i)).2 ^ 2) = o.radius ^ 8 by
      simp [Concentric.rotate]
      field_simp
      linear_combination this
    suffices (send (av i)).1 ^ 2 + (send (av i)).2 ^ 2 = o.radius ^ 4 by
      rw [hsincos, this]
      ring
    unfold send av
    suffices ⟪a i -ᵥ o.center, a 0 -ᵥ o.center⟫ ^ 2 / ‖a 0 -ᵥ o.center‖ ^ 2
      + ⟪a i -ᵥ o.center, y⟫ ^ 2 / ‖y‖ ^ 2 = o.radius ^ 2 by
      rw [hy, hx] at this
      unfold Concentric.send
      field_simp at this
      linear_combination this
    rw [proj_two hx0 hy0 hxy]
    rw [← dist_eq_norm_vsub]
    congrm ?_ ^ 2
    simpa using hao i
  · intro n
    obtain h := hai n
    rw [← Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent, ← hcenter] at ⊢ h
    apply Eq.trans ?_ h
    simp only
    have horth : (orthogonalProjection
        (line[ℝ, full (a n), full (a (n + 1))]) o.center).val =
        send.symm (rotate (send ((orthogonalProjection (
        line[ℝ, a n, a (n + 1)]) o.center).val -ᵥ o.center))) +ᵥ o.center := by
      rw [EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
      constructor
      · rw [← Set.image_pair, ← AffineSubspace.map_span]
        rw [AffineSubspace.mem_map]
        use ((orthogonalProjection (line[ℝ, a n, a (n + 1)])) o.center)
        constructor
        · simp
        · rfl
      · rw [← Set.image_pair, ← AffineSubspace.map_span]
        rw [AffineSubspace.map_direction]
        rw [← neg_vsub_eq_vsub_rev, vadd_vsub, Submodule.neg_mem_iff]
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [Submodule.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        rw [← hfl]
        rw [Concentric.send_orth']
        rw [← Concentric.rotate_orth]
        rw [← Concentric.send_orth]
        revert v
        rw [← Submodule.mem_orthogonal]
        apply orthogonalProjection_vsub_mem_direction_orthogonal
    rw [horth]
    simp_rw [dist_eq_norm_vsub']
    rw [vadd_vsub]
    set v := (orthogonalProjection (line[ℝ, a n, a (n + 1)]) o.center).val -ᵥ o.center
    set u := send v
    have hv : v = send.symm u := by simp [u]
    rw [hv]
    rw [← sq_eq_sq₀ (by simp) (by simp)]
    rw [Concentric.send_norm hx0 hy0 ho hx hy hxy]
    rw [Concentric.send_norm hx0 hy0 ho hx hy hxy]
    rw [Concentric.rotate_norm]
  · intro i
    constructor
    · simpa [hfull, av] using (ha i).1
    · simp only
      intro h
      obtain h := congr(($h).direction)
      simp_rw [direction_affineSpan, vectorSpan_pair, hfull, vadd_vsub_vadd_cancel_right] at h
      simp_rw [← map_sub] at h
      simp_rw [← Set.image_singleton (f := send.symm)] at h
      simp_rw [← Set.image_singleton (f := rotate)] at h
      simp_rw [← Set.image_singleton (f := send)] at h
      simp_rw [Submodule.span_image_linearEquiv] at h
      rw [(Submodule.map_injective_of_injective (LinearEquiv.injective _)).eq_iff] at h
      rw [(Submodule.map_injective_of_injective (LinearEquiv.injective _)).eq_iff] at h
      rw [(Submodule.map_injective_of_injective (LinearEquiv.injective _)).eq_iff] at h
      obtain h' := (ha i).2
      contrapose h'
      have h1 : a (i + 1) ∈ line[ℝ, a i, a (i + 1)] := by
        apply mem_affineSpan
        simp
      have h2 : a (i + 1) ∈ line[ℝ, a (i + 1), a (i + 2)] := by
        apply mem_affineSpan
        simp
      rw [AffineSubspace.eq_iff_direction_eq_of_mem h1 h2]
      simpa [direction_affineSpan, vectorSpan_pair, av] using h

/--
**Poncelet's closure theorem** in Euclidean plane for two circles, one inside another.

Given a circle $I$ inside another circle $O$, if there exists a $n$-sided polygon
simutaneously inscribed in $O$ and circumscribed around $I$,
then from any point $P$ on $O$, one can draw another $n$-sided polygon
with the same properties.

We require involved polygons to be "proper" with two non-degeneracy properties
 - Two adjacent vertices must not coincide.
 - Two adjacent edges must not lie on the same line.
-/
public theorem EuclideanGeometry.poncelet {o i : Sphere P}
    (ho : 0 < o.radius) (hi : 0 < i.radius) (hinside : ∀ p ∈ i, dist p o.center < o.radius)
    {n : ℕ} [NeZero n] {a : Fin n → P}
    (hao : Inscribe a o) (hai : Circumscribe a i) (ha : IsProperPolygon a)
    {p : P} (hp : p ∈ o) :
    ∃ b : Fin n → P, b 0 = p ∧ Inscribe b o ∧ Circumscribe b i ∧ IsProperPolygon b := by
  by_cases hcenter : o.center = i.center
  · exact poncelet_of_center_eq ho hcenter hao hai ha hp
  · exact poncelet_of_center_ne ho hi hinside hcenter hao hai ha hp
