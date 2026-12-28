import Proof.V19CxGlobalLift
import Proof.V19CxBasicCube
import Proof.V23Lifts

/-! Affine lifting and dimension shifting for flasque resolutions. -/

noncomputable section

namespace IsoComm.V19.Cech.Direct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

variable {X : Scheme.{0}} {t d : ℕ}

variable {S : ShortComplex X.Modules}

/-- Right exactness on affine opens for the presentation by a flasque sheaf. -/
theorem onto_affine (h : S.ShortExact) (hA : Good S.X₁) (hB : Flasque S.X₂)
    (W : X.Opens) (hW : IsAffineOpen W) : Function.Surjective (S.g.app W) := by
  intro x
  let := h.epi_g
  obtain ⟨t,r,hc,hl⟩ := local_lifts S.g W hW x
  exact global_lift _ _ h (hA W hW t r hc) hB (fun i => X.basicOpen_le (r i)) hc x hl

/-- The property required for dimension shifting passes to the cokernel. -/
theorem good_cokernel (h : S.ShortExact) (hA : Good S.X₁) (hB : Flasque S.X₂) :
    Good S.X₃ := by
  intro W hW t r hr
  let := h.mono_f
  apply exact_quotient (toCube (RingHom.id _) (basic r) S.f)
    (toCube _ _ S.g) (mono_cell _ _ S.f) (exact_cell _ _ h) _ (hA _ hW _ r hr)
      (flasque_exact _ _ hB)
  intro d x
  have aux (D : Cx.Cell t (d+1)) : ∃ y : (cube (RingHom.id Γ(X, W)) (basic r) S.X₂).obj D.val,
      (toCube (RingHom.id Γ(X, W)) (basic r) S.g).app D.val y = x D :=
    onto_affine h hA hB _ (basic_affine r hW D.val) (x D)
  choose y hy using aux
  exact ⟨y,funext hy⟩

end IsoComm.V19.Cech.Direct

