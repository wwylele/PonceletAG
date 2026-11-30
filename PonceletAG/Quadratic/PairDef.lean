module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Pairs of projective points and their flips: definitions

A projective point lies on a conic (`QuadraticForm.pass`), and two projective points are incident
for a bilinear form (`LinearMap.BilinMap.pass`). On the set `s A B C` of pairs `(X, Y)` of
projective points with `A X = 0`, `B Y = 0` and `C X Y = 0`, `flipBPair` swaps the (at most) two
pairs with the same point `X`, and `flipAPair` the (at most) two pairs with the same line `Y`. -/

@[expose] public section

universe u

open scoped LinearAlgebra.Projectivization

variable {K : Type u} [Field K]
variable {M : Type u} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
variable (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M)

/-! ### Passing through a projective point -/

/-- The projective point `x` lies on the conic `A = 0`. -/
def QuadraticForm.pass (A : QuadraticForm K M) (x : ℙ K M) : Prop :=
  Projectivization.lift (fun x ↦ A x.val = 0) (fun x x' t h ↦ by
    suffices t ≠ 0 by simp [h, QuadraticMap.map_smul, this]
    intro h'
    simp [h', x.prop] at h
  ) x

omit [FiniteDimensional K M] in
@[simp]
theorem QuadraticForm.pass_mk (A : QuadraticForm K M) {x : M} (h : x ≠ 0) :
    A.pass (.mk K x h) ↔ (A x = 0) :=
  Iff.rfl

/-- The projective points `x` and `y` are incident for `C`: `C x y = 0`. -/
def LinearMap.BilinMap.pass (C : LinearMap.BilinForm K M) (x y : ℙ K M) : Prop :=
  Projectivization.lift (fun x ↦ Projectivization.lift (fun y ↦ C x.val y.val = 0)
    (fun y y' t h ↦ by
      suffices t ≠ 0 by simp [h, this]
      intro h'
      simp [h', y.prop] at h
    ) y) (fun x x' t h ↦ by
      suffices t ≠ 0 by simp [h, this]
      intro h'
      simp [h', x.prop] at h
    ) x

omit [FiniteDimensional K M] in
@[simp]
theorem LinearMap.BilinMap.pass_mk (C : LinearMap.BilinForm K M) {x y : M}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    C.pass (.mk K x hx) (.mk K y hy) ↔ C x y = 0 := Iff.rfl

namespace Poncelet

/-- The curve `S` as a set of pairs `(X, Y)` of projective points with `A X = 0`, `B Y = 0` and
`C X Y = 0`. -/
def s (A B : QuadraticForm K M) (C : LinearMap.BilinForm K M) : Set (ℙ K M × ℙ K M) :=
  {z | A.pass z.1 ∧ B.pass z.2 ∧ C.pass z.1 z.2}

open Classical in
/-- `(X, Y) ↦ (X, Y')`: the other pair with the same point `X`, if any. -/
noncomputable def flipBPair (z : s A B C) : s A B C :=
  if h : ∃ w : s A B C, w.val.1 = z.val.1 ∧ w ≠ z then h.choose else z

open Classical in
/-- `(X, Y) ↦ (X', Y)`: the other pair with the same line `Y`, if any. -/
noncomputable def flipAPair (z : s A B C) : s A B C :=
  if h : ∃ w : s A B C, w.val.2 = z.val.2 ∧ w ≠ z then h.choose else z

end Poncelet
