import Proof.V19CovReesCoord
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps

/-!
# Homogeneous presentation by the original generators

The multivariate polynomial ring, with all variables of weight one,
surjects onto the Rees algebra as a graded ring.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Rees
open MvPolynomial Graded
open scoped Classical
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R ι : Type} [CommRing R] {I : Ideal R} {x : ι → R}
    (h : Ideal.span (Set.range x) = I)

abbrev ambient (ι R : Type) [CommRing R] := homogeneousSubmodule ι R

def pres : MvPolynomial ι R →ₐ[R] ReesRing I := aeval (coord h)

lemma pres_X (i : ι) : pres h (X i) = coord h i := aeval_X _ _

lemma pres_one {p : MvPolynomial ι R} (hp : p ∈ ambient ι R 1) :
    pres h p ∈ piece I 1 := by
  rw [ambient,homogeneousSubmodule_one_eq_span_X] at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    rw [pres_X]
    exact coord_degree _ _
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add];exact add_mem hp hq
  | smul a p _ hp => rw [map_smul];exact (piece I 1).smul_mem a hp

lemma pres_degree (d : ℕ) {p : MvPolynomial ι R} (hp : p ∈ ambient ι R d) :
    pres h p ∈ piece I d := by
  induction d generalizing p with
  | zero =>
    have he : p = C (p.coeff 0) := by
      have hh := homogeneousComponent_of_mem (m:=0) (show p ∈ homogeneousSubmodule ι R 0 from hp)
      rw [← homogeneousComponent_zero]
      simpa using hh.symm
    rw [he,show pres h (C (p.coeff 0)) = algebraMap R (ReesRing I) (p.coeff 0) from
      (pres h).commutes _]
    exact scalar_mem _
  | succ d ih =>
    rw [ambient,← homogeneousSubmodule_one_pow,pow_succ,homogeneousSubmodule_one_pow] at hp
    exact Submodule.mul_induction_on hp (C:=fun q => pres h q ∈ piece I (d+1))
      (fun _ ha _ hb => by rw [map_mul];exact SetLike.mul_mem_graded (ih ha) (pres_one h hb))
      (fun _ _ ha hb => by rw [map_add]; exact add_mem ha hb)

def gradedPres : ambient ι R →+*ᵍ piece I where
  __ := (pres h).toRingHom
  map_mem := fun hd => pres_degree h _ hd

lemma graded_surjective : Function.Surjective (gradedPres h) := by
  have hle : Algebra.adjoin R (Set.range (coord h)) ≤ (pres h).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨X i,pres_X h i⟩
  rw [generates] at hle
  exact fun p => hle (show p ∈ (⊤ : Subalgebra R (ReesRing I)) from trivial)

lemma irrelevant_map :
    HomogeneousIdeal.irrelevant (piece I) ≤
      (HomogeneousIdeal.irrelevant (ambient ι R)).map (gradedPres h) := by
  change (HomogeneousIdeal.irrelevant (piece I)).toIdeal ≤
    (HomogeneousIdeal.irrelevant (ambient ι R)).toIdeal.map (gradedPres h).toRingHom
  refine (irrelevant h).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  rw [← pres_X h i]
  exact Ideal.mem_map_of_mem (gradedPres h).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem (ambient ι R) Nat.one_pos (isHomogeneous_X R i))

end IsoComm.V19.Hilb.Rees
