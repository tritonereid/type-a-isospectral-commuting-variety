import Proof.V19CxSectionCube
import Proof.V19CxLocalCube
import Proof.V19CxAffineRes

/-! Finite principal covers of an affine open compute exact augmented section complexes. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

variable {W : X.Opens} (r : Fin t → Γ(X, W)) (M : X.Modules)

abbrev basic (r : Fin t → Γ(X, W)) (i : Fin t) := X.basicOpen (r i)

lemma basic_insert (D : Finset (Fin t)) (j : Fin t) :
    face W (basic r) (insert j D) =
      X.basicOpen (faceRing (RingHom.id _) (basic r) D (r j)) := by
  rw [face_insert,inf_comm]
  exact (X.basicOpen_res (r j) (homOfLE (show face W (basic r) D ≤ W from inf_le_left)).op).symm

lemma basic_affine (hW : IsAffineOpen W) (D : Finset (Fin t)) :
    IsAffineOpen (face W (basic r) D) := by
  induction D using Finset.induction_on with
  | empty => rwa [face_empty]
  | insert _ _ _ ih => rw [basic_insert]; exact ih.basicOpen _

/-- Positive-degree exactness of the augmented section complex on all finite
principal covers of all affine opens. -/
def Good (M : X.Modules) : Prop :=
  ∀ (W : X.Opens), IsAffineOpen W → ∀ (t : ℕ) (r : Fin t → Γ(X, W)), W ≤ iSup (basic r) →
    Exact (cube (RingHom.id Γ(X, W)) (basic r) M)

theorem qc_good [M.IsQuasicoherent] : Good M := by
  intro W hW t r hr
  apply exact_local (r:=r)
  · apply hW.self_le_iSup_basicOpen_iff.mp
    exact hr.trans (iSup_le fun j => le_iSup_of_le ⟨r j,Set.mem_range_self _⟩ le_rfl)
  intro j D
  exact res_local M (basic_affine r hW D) (face_mono _ (Finset.subset_insert j D))
    (fun s => ringRes_ringRes _ _ s) (r j) (basic_insert r D j)

end IsoComm.V19.Cech.Direct

