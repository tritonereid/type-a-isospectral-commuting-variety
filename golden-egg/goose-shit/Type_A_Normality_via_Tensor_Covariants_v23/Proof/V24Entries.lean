import Proof.V23Pullback
import Proof.V23SymHom

/-!
# Lemma 1.3 for matrix entries of actual tensor intertwiners

The orbit and polarization argument in Proof.Orbit works for every
rational orbit with trivial central weight. Here it is applied to
the action on the integral closure.
-/

noncomputable section
namespace IsoComm.V23
open V19 Cov Tensors
open scoped TensorProduct
attribute [local instance] V19.normAlg V19.normMod Tensors.normGroup Tensors.normMonoid
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 410000
set_option synthInstance.maxHeartbeats 66000

def matrixEntries (n : ℕ) : Set (Norm n) :=
  { c | ∃ (m : ℕ) (f : TensorHom n m) (i j : Word n m),
    components n m (Norm n) (f.val (words n m j)) i = c }

theorem entries_eq (n : ℕ) : matrixEntries n = Cov.entries (rho n) := by
  ext c
  constructor
  · rintro ⟨m,f,i,j,rfl⟩
    exact ⟨m,matrixModel (rho n) m f,i,j,rfl⟩
  · rintro ⟨m,T,i,j,rfl⟩
    obtain ⟨f,rfl⟩ := (matrixModel (rho n) m).surjective T
    exact ⟨m,f,i,j,rfl⟩

theorem lemma13_tensor (n : ℕ) : Submodule.span ℂ (matrixEntries n) = ⊤ := by
  rw [entries_eq]
  exact Cov.entrySpanning_of_rational (fixed_center n) rational_orbit

end IsoComm.V23
