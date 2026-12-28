import Proof.V23Tilde
import Mathlib.Algebra.Module.FinitePresentation

/-! # Finite presentations on the affine scheme -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

variable {R : CommRingCat.{0}}

theorem finite_sheaf (M : ModuleCat.{0} R) [h : Module.FinitePresentation R M] :
    (tilde M).IsFinitePresentation := by
  obtain ⟨s,hs,ht⟩ := h
  obtain ⟨t,ht⟩ := ht
  let p := presentationTilde M (s : Set M) hs (t : Set (↥s →₀ R)) ht
  refine ⟨p.quasicoherentData,?_⟩
  constructor
  intro U
  constructor
  · exact ⟨show Finite ↥s from inferInstance⟩
  · exact ⟨show Finite ↥t from inferInstance⟩

end IsoComm.V23.Affine
