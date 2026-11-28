module

public import Mathlib.RingTheory.Localization.Away.Basic

/-! # Ring-theoretic lemmas

Localization and ideal pullbacks, and small helper lemmas about `Localization.Away`. -/

@[expose] public section

/-! The following are `map_sum`/`map_mul`/`map_add`/`map_zero` for `Localization.Away`, stated
for a generic ring: at the call sites in `RingModel.lean` the ring is a heavy quotient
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
