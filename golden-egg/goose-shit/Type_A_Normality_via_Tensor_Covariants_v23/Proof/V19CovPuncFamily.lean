import Mathlib.Algebra.Algebra.Pi
import Proof.V19CovPuncInter
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Projective finite families and the Chinese remainder theorem
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function
open scoped Classical DirectSum
variable {R ι : Type*} [CommRing R] [Fintype ι]
    (T : Type*) [CommRing T] [Algebra T R] {v : ι → Ideal R}

set_option backward.isDefEq.respectTransparency.types false in
def crt (hv : Pairwise (IsCoprime on v)) :
    (R ⧸ (⨅ i, v i : Ideal R)) ≃ₐ[T] ∀ i, R ⧸ v i :=
  .ofCommutes (R:=T) (Ideal.quotientInfRingEquivPiQuotient v hv) fun _ => rfl

lemma crt_mk (hv : Pairwise (IsCoprime on v)) (p : R) (i : ι) :
    crt T hv (Ideal.Quotient.mk _ p) i = Ideal.Quotient.mk (v i) p := rfl

def direct (hv : Pairwise (IsCoprime on v)) :
    (R ⧸ (⨅ i, v i : Ideal R)) ≃ₗ[T] ⨁ i, R ⧸ v i :=
  (crt T hv).toLinearEquiv.trans (DirectSum.linearEquivFunOnFintype _ _ _).symm

def Family (I : Ideal R) : Prop :=
  Module.Finite T (R ⧸ I) ∧ Module.Projective T (R ⧸ I)

lemma family_iff (hv : Pairwise (IsCoprime on v)) :
    Family T (⨅ i, v i) ↔ ∀ i, Family T (v i) := by
  constructor
  · rintro ⟨hf,hp⟩ i
    have h : Module.Projective T (⨁ i, R ⧸ v i) := .of_equiv' (direct T hv)
    refine ⟨?_,Module.Projective.directSum_iff.mp h i⟩
    let f := Ideal.Quotient.factorₐ T (iInf_le v i)
    apply Module.Finite.of_surjective f.toLinearMap
    intro x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ p,rfl⟩
  · intro h
    have hp : Module.Projective T (⨁ i, R ⧸ v i) :=
      Module.Projective.directSum_iff.mpr fun i => (h i).2
    have hf (i : ι) : Module.Finite T (R ⧸ v i) := (h i).1
    exact ⟨Module.Finite.equiv (direct T hv).symm,Module.Projective.of_equiv' (direct T hv).symm⟩

end IsoComm.V19.Hilb.Punctual
