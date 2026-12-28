import Proof.Geometry
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The reduced structure on the full ordered commuting locus

Polynomial functions on a family of points are precisely the quotient
of the ambient polynomial ring by the ideal of polynomials vanishing on
the family. In particular this ideal is radical. The same proof handles
the general linear locus and the traceless locus.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Points

variable {n : ℕ} {S : Type*}

/-- Variables for the two matrices and the two eigenvalue lists. -/
abbrev Ambient (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n ⊕ Fin n

/-- Coordinates of a point in the ambient affine space. -/
def entries (p : Point n) : Ambient n → ℂ
  | .inl (i,j) => p.A i j
  | .inr (.inl (i,j)) => p.B i j
  | .inr (.inr (.inl i)) => p.a i
  | .inr (.inr (.inr i)) => p.b i

variable (q : S → Point n)

/-- Simultaneous evaluation of ambient polynomials on a point family. -/
def evalMap : MvPolynomial (Ambient n) ℂ →ₐ[ℂ] (S → ℂ) :=
  aeval (fun i p => entries (q p) i)

lemma evalMap_apply (P : MvPolynomial (Ambient n) ℂ) (p : S) :
    evalMap q P p = eval (entries (q p)) P := by
  unfold evalMap
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i hp => simp [hp]

lemma evalMap_range : (evalMap q).range = polynomialFunctions q := by
  rw [evalMap,aeval_range,polynomialFunctions]
  congr 1
  ext f
  constructor
  · rintro ⟨(⟨i,j⟩|⟨i,j⟩|i|i),rfl⟩
    · exact .inl ⟨i,j,rfl⟩
    · exact .inr (.inl ⟨i,j,rfl⟩)
    · exact .inr (.inr (.inl ⟨i,rfl⟩))
    · exact .inr (.inr (.inr ⟨i,rfl⟩))
  rintro (⟨i,j,rfl⟩|⟨i,j,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨.inl (i,j),rfl⟩
  · exact ⟨.inr (.inl (i,j)),rfl⟩
  · exact ⟨.inr (.inr (.inl i)),rfl⟩
  · exact ⟨.inr (.inr (.inr i)),rfl⟩

/-- Ideal of polynomials vanishing on the given family of points. -/
def vanishingIdeal : Ideal (MvPolynomial (Ambient n) ℂ) := RingHom.ker (evalMap q).toRingHom

lemma mem_vanishingIdeal (P : MvPolynomial (Ambient n) ℂ) :
    P ∈ vanishingIdeal q ↔ ∀ p, eval (entries (q p)) P = 0 := by
  rw [vanishingIdeal,RingHom.mem_ker,funext_iff]
  simp [evalMap_apply]

lemma vanishingIdeal_radical : (vanishingIdeal q).IsRadical := by
  rintro P ⟨k,hk⟩
  rw [mem_vanishingIdeal] at hk ⊢
  intro p
  apply eq_zero_of_pow_eq_zero (n := k)
  rw [← map_pow]
  exact hk p

/-- Ambient quotient description of the polynomial function ring. -/
def reducedEquiv :
    (MvPolynomial (Ambient n) ℂ ⧸ vanishingIdeal q) ≃ₐ[ℂ] polynomialFunctions q :=
  (Ideal.quotientKerEquivRange (evalMap q)).trans (Subalgebra.equivOfEq _ _ (evalMap_range q))

lemma reducedEquiv_mk (P : MvPolynomial (Ambient n) ℂ) (p : S) :
    (reducedEquiv q (Ideal.Quotient.mk _ P)).val p = eval (entries (q p)) P := by
  exact evalMap_apply q P p

end IsoComm.Points
