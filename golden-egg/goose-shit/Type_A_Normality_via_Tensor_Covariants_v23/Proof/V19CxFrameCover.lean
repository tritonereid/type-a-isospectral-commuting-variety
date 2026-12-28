import Proof.V19CxFramePower
import Proof.V19CxFrameBasis
import Proof.V19CxFrameDelta
import Mathlib.RingTheory.LocalRing.Module

/-!
# All finite locally free plane families are locally on the determinant charts
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


theorem basis_of_free [IsLocalRing T] (I : Ideal (Plane T))
    [Module.Finite T (Plane T ⧸ I)] [Module.Free T (Plane T ⧸ I)]
    (h : Module.finrank T (Plane T ⧸ I) = m) :
    ∃ b : Box m, Function.Injective b ∧ BasisAt I b := by
  have := Module.finitePresentation_of_projective T (Plane T ⧸ I)
  obtain ⟨κ,u,B,hB⟩ := Module.exists_basis_of_span_of_flat _ (grid_span I h)
  have : Finite κ := Module.Finite.finite_basis B
  let _ : Fintype κ := Fintype.ofFinite κ
  let e : κ ≃ Fin m := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis B).symm.trans h)
  let b : Box m := u ∘ e.symm
  have hu : Function.Injective u := by
    intro i j hij
    apply B.injective
    rw [hB,hB,hij]
  refine ⟨b,hu.comp e.symm.injective,basis_iff.mpr ?_⟩
  let F := (B.reindex e).equivFun.symm
  have he : project I b = F.toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [project_eq]
    change Ideal.Quotient.mkₐ T I (∑ j, v j • mon (b j).1.val (b j).2.val) =
      (B.reindex e).equivFun.symm v
    simp only [map_sum,map_smul,Module.Basis.equivFun_symm_apply,Module.Basis.reindex_apply,hB]
    rfl
  rw [he]
  exact F.bijective

theorem cover_local (n : ℕ) [IsLocalRing T] (I : Ideal (Plane T))
    [Module.Finite T (Plane T ⧸ I)] [Module.Free T (Plane T ⧸ I)]
    (h : Module.finrank T (Plane T ⧸ I) = m) :
    ∃ i : Fin (count n m), BasisAt I (index n m i).val := by
  obtain ⟨b,hb,g⟩ := basis_of_free I h
  exact ⟨(index n m).symm ⟨b,delta_ne n hb⟩,by rw [Equiv.apply_symm_apply]; exact g⟩

end IsoComm.V19.Hilb.Frame

