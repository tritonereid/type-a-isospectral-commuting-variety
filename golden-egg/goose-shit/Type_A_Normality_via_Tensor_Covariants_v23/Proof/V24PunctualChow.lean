import Proof.V24PunctualImmersion
import Proof.V24PunctualAssociativity

/-! # Reduced fibers of the Hilbert–Chow morphism

The punctual factors used here are defined from the Hilbert scheme and
its Hilbert–Chow morphism at the cycle r[p]. The comparison with the
ordered scheme uses the reduced fiber-product theorem.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 150000
variable {k : Type} [Field k]
variable {n m : ℕ} [Algebra ℂ k]

/-- A reduced Hilbert–Chow fiber at the image of an ordered configuration. -/
abbrev chowFiber (u : R n m →ₐ[ℂ] k) : OverK k :=
  fiberOver (Global.contramap u ≫ Glued.quotient n m) (Glued.hilbertChow n m)

/-- The reduced punctual Hilbert scheme at the length-r cycle supported at p. -/
abbrev punctualHilbert (p : Fin 2 → k) (r : ℕ) : OverK k :=
  chowFiber (constant p r)

/-- Forgetting the ordering identifies the two reduced fibers over the field. -/
def chowIso (u : R n m →ₐ[ℂ] k) : reduced u ≅ chowFiber u :=
  fiberCongr rfl (Glued.joint_snd n m).symm ≪≫
    fiberReplace (Global.contramap u) (Glued.joint n m) (pullback.snd _ _) ≪≫
    fiberAlongSnd (Global.contramap u) (Glued.hilbertChow n m) (Glued.quotient n m)

theorem punctualHilbert_reduced (p : Fin 2 → k) (r : ℕ) :
    AlgebraicGeometry.IsReduced (punctualHilbert p r).left :=
  reduction_reduced _

theorem punctualHilbert_dimension (p : Fin 2 → k) {r : ℕ} (hr : 0 < r) :
    topologicalKrullDim (punctualHilbert p r).left = (↑(r - 1) : WithBot ℕ∞) := by
  let e := (Over.forget _).mapIso (chowIso (constant p r))
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.inv.homeomorph.isHomeomorph).trans
    (punctual_dimension p hr)

end IsoComm.V19.Hilb.Punctual
