module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-! # Conics as schemes: definitions

A quadratic form `Q` gives the conic `Q.scheme = Proj K[x]/(Q)` over `K`
(`QuadraticForm.toSpecK`), with its equation `Q.eqn`, the grading of its coordinate ring, and
the ratios `q / p` of linear forms on the charts `D₊(p)` (`QuadraticForm.ratioBy`). -/

@[expose] public section

open MvPolynomial
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- The zero quadratic form on `M` over `K`. Its scheme is the whole projective space `ℙ(M)`. -/
notation "Q0(" K ", " M ")" => (0 : QuadraticForm K M)

namespace QuadraticForm

variable (Q : QuadraticForm K M)

/-- The upper triangular coefficients of a quadratic form `Q` with respect to the basis:
`Q (∑ i, x i • e i) = ∑ i, ∑ j, quadCoeff Q i j * x i * x j`. -/
noncomputable def quadCoeff (i j : Fin (Module.finrank K M)) : K :=
  if i = j then Q (Module.finBasis K M i)
  else if i < j then QuadraticMap.polar Q (Module.finBasis K M i) (Module.finBasis K M j)
  else 0

noncomputable def eqn : MvPolynomial (Fin (Module.finrank K M)) K :=
  ∑ i, ∑ j, MvPolynomial.C (Q.quadCoeff i j) * X i * X j

noncomputable def ideal : Ideal (MvPolynomial (Fin (Module.finrank K M)) K) :=
  Ideal.span {Q.eqn}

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

noncomputable
def homoIdeal : HomogeneousIdeal (homogeneousSubmodule (Fin (Module.finrank K M)) K) where
  __ := Q.ideal
  is_homogeneous' := Q.ideal_isHomogeneous

/-- The grading of the coordinate ring `K[x]/(Q)`, induced from the grading by degree. -/
noncomputable def grading (d : ℕ) : Submodule K Q.Ring :=
  Q.homoIdeal.quotientGrading d

theorem mem_grading_iff {d : ℕ} {x : Q.Ring} :
    x ∈ Q.grading d ↔ ∃ a ∈ homogeneousSubmodule _ K d, Ideal.Quotient.mk Q.ideal a = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _

theorem mk_mem_grading {d : ℕ} {a : MvPolynomial (Fin (Module.finrank K M)) K}
    (ha : a.IsHomogeneous d) : Ideal.Quotient.mk Q.ideal a ∈ Q.grading d :=
  Q.mem_grading_iff.mpr ⟨a, (mem_homogeneousSubmodule _ _).mpr ha, rfl⟩

noncomputable instance : GradedAlgebra Q.grading :=
  inferInstanceAs (GradedAlgebra Q.homoIdeal.quotientGrading)

noncomputable abbrev scheme : Scheme :=
  Proj Q.grading

/-- The structure morphism of the conic to `Spec K`. -/
noncomputable abbrev toSpecK : Q.scheme ⟶ Spec ↧K :=
  Proj.toSpecZero Q.grading ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Q.grading 0)))

theorem lin_mem (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1) :
    (Ideal.Quotient.mk Q.ideal p) ∈ Q.grading 1 :=
  Q.mk_mem_grading hp

/-- For linear forms `q` and `p`, the function `q / p` on the chart `D₊(p)` of a conic. -/
noncomputable def ratioBy (q : MvPolynomial (Fin (Module.finrank K M)) K) (hq : q.IsHomogeneous 1)
    (p : MvPolynomial (Fin (Module.finrank K M)) K) (hp : p.IsHomogeneous 1) :
    Γ(Q.scheme, Proj.basicOpen Q.grading (Ideal.Quotient.mk Q.ideal p)) :=
  Proj.awayToSection Q.grading _
    (Away.mk Q.grading (Q.lin_mem p hp) 1 (Ideal.Quotient.mk Q.ideal q)
      (by rw [one_smul]; exact Q.lin_mem q hq))

end QuadraticForm
