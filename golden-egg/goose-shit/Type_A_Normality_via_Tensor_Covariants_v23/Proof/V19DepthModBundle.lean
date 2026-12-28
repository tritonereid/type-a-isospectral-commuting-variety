import Proof.V19DepthModStep
import Proof.V19DepthOpenPB

/-! # From finite locally free sheaves to Hilbert chart diagrams -/

noncomputable section
namespace IsoComm.V19.Hilb.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open TensorProduct Smooth
variable {n m : ℕ} {S T V : Finset (Fin (count n m))}

variable (M : (Glued.base n m).Modules) [M.IsLocallyFree] [M.IsFiniteType]

/-- Actual finite locally free sheaves give the input bundles in the
tensor calculation. All charts are taken on the scheme with spectators. -/
def bundle : Bundle n m where
  obj := Diagram.obj (C:=Glued.bAtlas n m) M
  finite S := inferInstanceAs (Module.Finite ((Glued.bAtlas n m).B S)
    (Diagram.obj (C:=Glued.bAtlas n m) M S))
  projective S := inferInstanceAs (Module.Projective ((Glued.bAtlas n m).B S)
    (Diagram.obj (C:=Glued.bAtlas n m) M S))
  res h := Diagram.step (C:=Glued.bAtlas n m) M h
  refl x := Diagram.step_refl (C:=Glued.bAtlas n m) M x
  trans h k x := Diagram.step_trans (C:=Glued.bAtlas n m) M h k x

def bundleChart (hS : S.Nonempty) :
    (bundle M).obj S ≃ₗ[A S] Sec (Glued.baseMap S hS) M :=
  Diagram.ev (C:=Glued.bAtlas n m) M hS

theorem bundle_natural (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : (bundle M).obj S) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (Glued.bAtlas n m) h hS
    bundleChart M hT ((bundle M).res h x) =
      openStep M (Glued.baseMap_comp h hS hT) (bundleChart M hS x) :=
  Diagram.step_apply (C:=Glued.bAtlas n m) M h hS hT x

def bundleBaseChange (h : S ⊆ T) (hS : S.Nonempty) :
    letI := (inclBase h).toAlgebra
    (A T ⊗[A S] (bundle M).obj S) ≃ₗ[A T] (bundle M).obj T :=
  Diagram.scalarExtension (C:=Glued.bAtlas n m) M h hS

theorem bundleBaseChange_one (h : S ⊆ T) (hS : S.Nonempty) (x : (bundle M).obj S) :
    letI := (inclBase h).toAlgebra
    bundleBaseChange M h hS (1 ⊗ₜ[A S] x) = (bundle M).res h x :=
  Diagram.scalarExtension_one (C:=Glued.bAtlas n m) M h hS x

end IsoComm.V19.Hilb.Affine
