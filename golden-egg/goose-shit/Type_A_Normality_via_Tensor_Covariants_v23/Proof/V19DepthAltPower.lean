import Proof.V19DepthAltLine
import Proof.V19DepthIdealBase

/-! # Alternant powers with spectator variables -/

noncomputable section
namespace IsoComm.V19.Hilb
open MvPolynomial Chart.Row
variable {n m : ℕ}

def altIdeal (n m : ℕ) : Ideal (R n m) := Ideal.span (Set.range (delta (m:=m) n))

lemma delta_mem (n : ℕ) (b : Box m) : delta n b ∈ altIdeal n m :=
  Ideal.subset_span ⟨b,rfl⟩

lemma delta_minor (n : ℕ) (b : Box m) :
    delta n b = Alternant.minor (px n) (py n) b := by
  rw [delta,← Matrix.det_transpose]
  rfl

abbrev separate (n m : ℕ) :=
  (sumAlgEquiv ℂ (Fin n ⊕ Fin n) (Fin m ⊕ Fin m)).toRingEquiv

abbrev separateY (n m : ℕ) := (sumAlgEquiv ℂ (Fin n ⊕ Fin n) (Fin m)).toRingEquiv

lemma separate_delta (n : ℕ) (b : Box m) :
    separate n m (delta n b) = C (Alternant.minor first second b) := by
  rw [delta_minor,Alternant.minor,Alternant.minor]
  change (separate n m).toRingHom (Alternant.det _ _ _ _) = C _
  rw [Alternant.map_det,Alternant.map_det]
  simp [separate,px,py,first,second,sumAlgEquiv_X_inr]

lemma separate_alt (n m : ℕ) :
    (altIdeal n m).map (separate n m).toRingHom = (Alternant.J m).map C := by
  rw [altIdeal,Alternant.J,Alternant.alt,Ideal.map_span,Ideal.map_span,
    ← Set.range_comp,← Set.range_comp]
  congr 2
  funext b
  exact separate_delta n b

lemma separate_base (p : BZ n m) :
    separate n m (algebraMap (BZ n m) (R n m) p) =
      MvPolynomial.map (algebraMap (Y m) (Coeff m)) (separateY n m p) := by
  rw [bzAlgebra_apply]
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [separate,separateY,bzMap,sumAlgEquiv_C_inl]
    exact (rename_C Sum.inr c).symm
  | add _ _ hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X _ i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    congr 1
    rcases i with (i|i)|k <;>
      simp [separate,separateY,zx,zy,py,sumAlgEquiv_X_inl,sumAlgEquiv_X_inr]
    exact (bCoeff_X k).symm

theorem alt_pow_flat (n m d : ℕ) : Module.Flat (BZ n m) ↥(altIdeal n m ^ d) := by
  have := Alternant.line_flat m d
  apply Depth.flat_extension (separate n m) (separateY n m) separate_base
    (I:=Alternant.J m ^ d)
  rw [Ideal.map_pow,Ideal.map_pow,separate_alt]
  rfl

end IsoComm.V19.Hilb
