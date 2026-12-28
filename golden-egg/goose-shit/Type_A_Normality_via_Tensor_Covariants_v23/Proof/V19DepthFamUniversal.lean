import Proof.V19DepthFamQuotient

/-! # The universal closed subscheme and its generic section over each affine test -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

namespace Universal
set_option backward.isDefEq.respectTransparency.types false

abbrev scheme (m : ℕ) := (Iuniv m).subscheme
abbrev into (m : ℕ) : scheme m ⟶ Glued.base 1 m := (Iuniv m).subschemeι

def projection (m : ℕ) : scheme m ⟶ Glued.base 0 m := into m ≫ forget 1 m

variable (F : Points 0 m T)

abbrev ideal := (hilbert m T F).val

def extended : Families 1 m (Q (ideal F)) :=
  let P := (classify 0 m T F).val.push (coeffs (ideal F))
  ⟨⟨P.I,fun _ => variableAt (ideal F) 0,fun _ => variableAt (ideal F) 1⟩,
    (classify 0 m T F).property.push (coeffs (ideal F))⟩

def generic : Points 1 m (Q (ideal F)) := (classify 1 m _).symm (extended F)

lemma generic_value : classify 1 m _ (generic F) = extended F :=
  (classify 1 m _).apply_symm_apply _

lemma generic_forget : forgetPoint (generic F) = pull F (coeffs (ideal F)) := by
  apply (hilbert m _).injective
  apply Subtype.ext
  rw [forget_ideal,generic_value,hilbert_natural]
  rfl

lemma generic_on :
    (incidence m (0 : Fin 1)).atTest (.of (Q (ideal F))) (generic F).val = ⊥ := by
  change incidenceOn 0 _ (generic F).val = _
  rw [incidence_at,generic_value]
  apply (incident_iff (ideal F) (coeffs (ideal F)) _ rfl).mpr
  change ideal F ≤ RingHom.ker (atXY (coeffs (ideal F))
    (variableAt (ideal F) 0) (variableAt (ideal F) 1)).toRingHom
  rw [atXY_quot]
  exact (Ideal.mk_ker (I := ideal F)).ge

def toUniversal : aff (Q (ideal F)) ⟶ scheme m :=
  (incidence m (0 : Fin 1)).lift (generic F).val (generic_on F)

@[reassoc] lemma toUniversal_into : toUniversal F ≫ into m = (generic F).val :=
  (incidence m (0 : Fin 1)).lift_fac _ _

lemma toUniversal_projection :
    toUniversal F ≫ projection m = contramap (coeffs (ideal F)) ≫ F.val := by
  rw [projection,toUniversal_into_assoc]
  exact congrArg Subtype.val (generic_forget F)

end Universal
end Global
end IsoComm.V19.Hilb.Frame

