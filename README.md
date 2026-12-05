# PonceletAG

A scheme-theoretic approach to [Poncelet's closure theorem](https://en.wikipedia.org/wiki/Poncelet%27s_closure_theorem) in Lean 4, built on Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti).

This is an experiment of using Claude to generate Lean proof. I provided the proof sketch, initial definitions and reference to my non-scheme-theoretic project (https://github.com/wwylele/Poncelet), then let Claude generated most code on its own. I continuously provided instructions for overall project structure and best practices.

Doc: https://wwylele.github.io/PonceletAG/docs/

Main declarations:

```lean
-- Poncelete's closure theorem in Euclidean geometry with two circles, one inside another.
theorem EuclideanGeometry.poncelet 
    {V P : Type*} 
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] 
    [hrank : Fact (Module.finrank ℝ V = 2)] 
    {o i : Sphere P} (ho : 0 < o.radius) (hi : 0 < i.radius) 
    (hinside : ∀ p ∈ i, dist p o.center < o.radius) 
    {n : ℕ} [NeZero n] 
    {a : Fin n → P} (hao : Inscribe a o) (hai : Circumscribe a i) (ha : IsProperPolygon a) 
    {p : P} (hp : p ∈ o) :
    ∃ (b : Fin n → P), b 0 = p ∧ Inscribe b o ∧ Circumscribe b i ∧ IsProperPolygon b

-- Poncelete's closure theorem for two conics intersecting transversally.
-- `A` is the conic containing vertices. `B` is the *dual* conic of tangents. 
-- `C` is the point-line incidence form.
theorem Poncelet.iterate_eq_of_iterate_eq_flipPair 
    {K : Type*} [Field K] [NeZero (2 : K)] 
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M] 
    (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M) 
    (hM : Module.finrank K M = 3) 
    (hA : A.Nondegenerate) (hB : B.Nondegenerate) 
    (hC : LinearMap.Nondegenerate C) 
    [IsAlgClosed K] 
    (hT : Transversal A B C) (n : ℕ) 
    (z₀ : s A B C) (h₀ : (flipAPair A B C ∘ flipBPair A B C)^[n] z₀ = z₀) 
    (z : ↑(s A B C)) :
    (flipAPair A B C ∘ flipBPair A B C)^[n] z = z
```

## Building

```bash
scripts/get-cache.sh # download prebuilt Mathlib and TauCeti oleans
lake build
```
