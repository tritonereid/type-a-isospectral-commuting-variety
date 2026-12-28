import Proof.V23GeometricCoherent
import Proof.V23GeometricAffineWide

/-!
# Coherent sheaves on the Hilbert scheme form a wide subcategory
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules IsoComm.V19.Hilb.Affine Glued Smooth External Cx
open IsoComm.V23.McKay
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {n m : ℕ} {M N : (Glued.base n m).Modules}

lemma coherent_iff :
    coherent n m M ↔ ∀ (S : Finset (Fin (count n m))) (hS : S.Nonempty),
      affCoherent (CommRingCat.of (A S)) (M.restrict (baseMap S hS)) := by
  constructor
  · intro hM S hS
    have := hM.1
    exact ⟨inferInstance,hM.2 S hS⟩
  · intro h
    refine ⟨?_,fun S hS => (h S hS).2⟩
    apply qc_atlas (C:=bAtlas n m)
    intro S hS
    have := (h S hS).1
    exact ⟨_,⟨asIso (M.restrict (baseMap S hS)).fromTildeΓ⟩⟩

lemma coherent_iso (e : M ≅ N) (hM : coherent n m M) : coherent n m N :=
  coherent_iff.mpr fun S hS => affCoherent.of_iso
    ((restrictFunctor (baseMap S hS)).mapIso e) (coherent_iff.mp hM S hS)

lemma coherent_kernel (f : M ⟶ N) (hM : coherent n m M) (hN : coherent n m N) :
    coherent n m (kernel f) := by
  apply coherent_iff.mpr
  intro S hS
  have := Smooth.finite_type (⟨hS.choose,hS.choose_spec⟩ : ↥S)
  have : IsNoetherianRing (A S) := Algebra.FiniteType.isNoetherianRing ℂ (A S)
  let F := restrictFunctor (baseMap S hS)
  exact affCoherent.of_iso (PreservesKernel.iso F f).symm
    (affCoherent.ker (F.map f) (coherent_iff.mp hM S hS) (coherent_iff.mp hN S hS))

lemma coherent_cokernel (f : M ⟶ N) (hM : coherent n m M) (hN : coherent n m N) :
    coherent n m (cokernel f) := by
  apply coherent_iff.mpr
  intro S hS
  let F := restrictFunctor (baseMap S hS)
  have := (restrictAdjunction (baseMap S hS)).isLeftAdjoint
  exact affCoherent.of_iso (PreservesCokernel.iso F f).symm
    (affCoherent.coker (F.map f) (coherent_iff.mp hM S hS) (coherent_iff.mp hN S hS))

lemma coherent_extension {B : ShortComplex (Glued.base n m).Modules} (h : B.ShortExact)
    (h₁ : coherent n m B.X₁) (h₃ : coherent n m B.X₃) : coherent n m B.X₂ := by
  apply coherent_iff.mpr
  intro S hS
  have := (restrictAdjunction (baseMap S hS)).isLeftAdjoint
  exact affCoherent.extension (h.map_of_exact (restrictFunctor (baseMap S hS)))
    (coherent_iff.mp h₁ S hS) (coherent_iff.mp h₃ S hS)

instance coherent_wide (n m : ℕ) : Wide (coherent n m) where
  exists_zero := ⟨kernel (𝟙 (dualBundle n m)),isZero_kernel_of_mono _,
    coherent_kernel _ (dual_coherent n m) (dual_coherent n m)⟩
  of_iso e h := coherent_iso e h
  prop_X₂_of_shortExact h h₁ h₃ := coherent_extension h h₁ h₃
  kernel f := coherent_kernel f
  cokernel f := coherent_cokernel f

end IsoComm.V19.Hilb.Geometric
