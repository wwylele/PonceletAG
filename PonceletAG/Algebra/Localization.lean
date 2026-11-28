module

public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! # Localization lemmas

Localization and ideal pullbacks, and small helper lemmas about `Localization.Away`. -/

@[expose] public section

/-- Pulling back an ideal commutes with localization.

Consider a commutative square of ring homs
```
R  --ρ-->  R'
|          |
S  --ρf--> S'
```
where `S` is the localization of `R` at a submonoid `M`, and `S'` is the localization of `R'`
at the image `M.map ρ`. Then for any ideal `J` of `R'`, localizing `J.comap ρ` gives the same
ideal of `S` as pulling back the localization of `J` along `ρf`. -/
theorem IsLocalization.map_comap_eq_comap_map
    {R R' S S' : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R' S'] (M : Submonoid R) (ρ : R →+* R') (ρf : S →+* S')
    [IsLocalization M S] [IsLocalization (M.map ρ) S']
    (h : ρf.comp (algebraMap R S) = (algebraMap R' S').comp ρ) (J : Ideal R') :
    (J.comap ρ).map (algebraMap R S) = (J.map (algebraMap R' S')).comap ρf := by
  have h' : ∀ x, ρf (algebraMap R S x) = algebraMap R' S' (ρ x) := fun x ↦ congr($h x)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, h, ← Ideal.comap_comap]
    exact Ideal.comap_mono Ideal.le_comap_map
  · intro s hs
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M s
    rw [Ideal.mem_comap] at hs
    have hρ : ρf (IsLocalization.mk' S a m) =
        IsLocalization.mk' S' (ρ a) (⟨ρ m, m, m.property, rfl⟩ : M.map ρ) := by
      rw [IsLocalization.eq_mk'_iff_mul_eq, ← h', ← map_mul, IsLocalization.mk'_spec, h']
    rw [hρ, IsLocalization.mk'_mem_map_algebraMap_iff] at hs
    obtain ⟨_, ⟨m', hm', rfl⟩, hm⟩ := hs
    rw [IsLocalization.mk'_mem_map_algebraMap_iff M]
    exact ⟨m', hm', by simpa using hm⟩

/-- `IsLocalization.map_comap_eq_comap_map` for localizations away from an element. -/
theorem IsLocalization.Away.map_comap_eq_comap_map
    {R R' S S' : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R' S'] (f : R) (ρ : R →+* R') (ρf : S →+* S')
    [IsLocalization.Away f S] [IsLocalization.Away (ρ f) S']
    (h : ρf.comp (algebraMap R S) = (algebraMap R' S').comp ρ) (J : Ideal R') :
    (J.comap ρ).map (algebraMap R S) = (J.map (algebraMap R' S')).comap ρf := by
  have : IsLocalization ((Submonoid.powers f).map ρ) S' := by
    rw [Submonoid.map_powers]; infer_instance
  exact IsLocalization.map_comap_eq_comap_map (Submonoid.powers f) ρ ρf h J

/-! The following are `map_sum`/`map_mul`/`map_add`/`map_zero` for `Localization.Away`, stated
for a generic ring: at the call sites in `PonceletAG.Scheme.LocalModel` the ring is a heavy quotient
(`chartRing`, `sChartRing`) and synthesizing `RingHomClass` there times out. -/

theorem algebraMap_away_sum {R ι : Type*} [CommRing R] (g : R) (s : Finset ι) (f : ι → R) :
    algebraMap R (Localization.Away g) (∑ i ∈ s, f i) = ∑ i ∈ s, algebraMap R _ (f i) :=
  map_sum _ f s

theorem algebraMap_away_mul {R : Type*} [CommRing R] (g x y : R) :
    algebraMap R (Localization.Away g) (x * y) = algebraMap R _ x * algebraMap R _ y :=
  map_mul _ x y

theorem algebraMap_away_add {R : Type*} [CommRing R] (g x y : R) :
    algebraMap R (Localization.Away g) (x + y) = algebraMap R _ x + algebraMap R _ y :=
  map_add _ x y

theorem algebraMap_away_zero {R : Type*} [CommRing R] (g : R) :
    algebraMap R (Localization.Away g) 0 = 0 :=
  map_zero _
