module

public import Mathlib
public import PonceletAG.Theorem

open EuclideanGeometry Real RealInnerProductSpace

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

private instance {V : Type*} [AddCommGroup V] [Module ℝ V]
  [hrank : Fact (Module.finrank ℝ V = 2)] : Nontrivial V := by
  apply (Module.finrank_pos_iff_of_free ℝ _).mp
  simp [hrank.out]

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

theorem EuclideanGeometry.poncelet_of_center_ne {o i : Sphere P}
    (ho : 0 < o.radius) (hi : 0 < i.radius) (hinside : ∀ p ∈ i, dist p o.center < o.radius)
    (hcenter : o.center ≠ i.center)
    {n : ℕ} [NeZero n] {a : Fin n → P}
    (hao : Inscribe a o) (hai : Circumscribe a i) (ha : IsProperPolygon a)
    {p : P} (hp : p ∈ o) :
    ∃ b : Fin n → P, b 0 = p ∧ Inscribe b o ∧ Circumscribe b i ∧ IsProperPolygon b := by
  sorry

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
