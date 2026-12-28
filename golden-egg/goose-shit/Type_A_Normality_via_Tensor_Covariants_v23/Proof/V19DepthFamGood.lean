import Proof.V19DepthFamValue
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-! # The rank and projectivity of a plane quotient descend along principal covers -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

variable {T : Type} [CommRing T] [Algebra ℂ T]
variable {P : Family n T}

lemma local_basis (w : Submonoid T) (a : ↥S) (f : A S →ₐ[ℂ] Localization w)
    (hf : P.push (IsScalarTower.toAlgHom ℂ T (Localization w)) = value a f) :
    Nonempty ((Fin m → Localization w) ≃ₗ[Localization w]
      LocalizedModule w (Plane T ⧸ P.I)) := by
  let e := quotientLoc w P.I
  have h : baseIdeal (Localization w) P.I = (point a f).1.val := congrArg Family.I hf
  suffices Nonempty ((Fin m → Localization w) ≃ₗ[Localization w]
      Plane (Localization w) ⧸ baseIdeal (Localization w) P.I) by
    exact ⟨this.some.trans e.symm⟩
  rw [h]
  exact ⟨pointBasis a f⟩

lemma Family.Locally.stalk (h : P.Locally m) (p : Ideal T) [p.IsPrime] :
    Nonempty ((Fin m → Localization.AtPrime p) ≃ₗ[Localization.AtPrime p]
      LocalizedModule p.primeCompl (Plane T ⧸ P.I)) := by
  obtain ⟨s,hs,hq⟩ := h
  have hex : ∃ i : s, i.val ∉ p := by
    by_contra! hh
    exact (inferInstance : p.IsPrime).ne_top
      (top_unique (hs.ge.trans (Ideal.span_le.mpr fun i hi => hh ⟨i,hi⟩)))
  obtain ⟨i,hi⟩ := hex
  obtain ⟨S,a,f,hf⟩ := hq i
  let g := IsScalarTower.toAlgHom ℂ T (Localization.AtPrime p)
  have hu : IsUnit (g i.val) := IsLocalization.map_units
    (Localization.AtPrime p) (⟨i.val,hi⟩ : p.primeCompl)
  apply local_basis p.primeCompl a ((extend g hu).comp f)
  rw [← value_push,← hf,Family.push_comp,extend_comp]

theorem Family.Locally.good (h : P.Locally m) : P.Good m := by
  have : Module.FinitePresentation T (Plane T ⧸ P.I) := by
    obtain ⟨s,hs,hq⟩ := h
    apply Module.FinitePresentation.of_localizationSpan s hs
    intro i
    obtain ⟨S,a,f,hf⟩ := hq i
    let e := (local_basis (Submonoid.powers i.val) a f hf).some
    have := Module.Finite.equiv e
    have := Module.Free.of_equiv e
    exact Module.finitePresentation_of_projective _ _
  refine ⟨inferInstance,?_,?_⟩
  · apply Module.projective_of_localization_maximal
    intro p hp
    have := Module.Free.of_equiv (h.stalk p).some
    infer_instance
  · intro p
    let e := (h.stalk p.asIdeal).some
    exact e.finrank_eq.symm.trans (by rw [Module.finrank_pi,Fintype.card_fin])

lemma Family.Good.push {P : Family n T} (h : P.Good m) {B : Type} [CommRing B]
    [Algebra ℂ B] (g : T →ₐ[ℂ] B) : (P.push g).Good m :=
  (h.locally.push g).good

end Global
end IsoComm.V19.Hilb.Frame

