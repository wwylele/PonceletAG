module

public import Mathlib.Geometry.Euclidean.Sphere.Tangent

/-! # Poncelet polygons: definitions

A polygon `a : Fin n → P` in a Euclidean plane is *proper* if consecutive vertices are distinct
and consecutive edges are not collinear; it is *inscribed* in a circle if all its vertices lie on
it, and *circumscribed* about a circle if all its edges are tangent to it. -/

@[expose] public section

open EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]

/-- A polygon is *proper*: consecutive vertices are distinct and consecutive edges lie on distinct
lines. -/
def IsProperPolygon {n : ℕ} [NeZero n] (a : Fin n → P) :=
  ∀ i, a i ≠ a (i + 1) ∧ line[ℝ, a i, a (i + 1)] ≠ line[ℝ, a (i + 1), a (i + 2)]

/-- The vertices of the polygon lie on the circle `s`. -/
def Inscribe {n : ℕ} [NeZero n] (a : Fin n → P) (s : Sphere P) :=
  ∀ i, a i ∈ s

/-- The edges of the polygon are tangent to the circle `s`. -/
def Circumscribe {n : ℕ} [NeZero n] (a : Fin n → P) (s : Sphere P) :=
  ∀ i, s.IsTangent (line[ℝ, a i, a (i + 1)])
