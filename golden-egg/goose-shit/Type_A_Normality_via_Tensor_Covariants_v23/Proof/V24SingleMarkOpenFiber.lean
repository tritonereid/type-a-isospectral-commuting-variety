import Proof.V24SingleMarkFiber
import Proof.V24SingleMarkLayer

/-!
# The fiber presentation on the open in Lemma 4.7

Over the actual open the middle and right terms are restrictions of
the ambient ring sheaf and the reduced diagonal quotient. The arrow
between these terms is induced by the original surjection of sheaves.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

open DerivedCategory CategoryTheory.Pretriangulated
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 530000


open Scheme.Modules

def RestrictionFiber {X : Scheme.{0}} (V : X.Opens) (S : ShortComplex X.Modules)
    (Y : DerivedCategory V.toScheme.Modules) : Prop :=
  Epi ((restrictFunctor V.ι).map S.g) ∧
    ∃ (f : Y ⟶ (singleFunctor _ 0).obj (S.X₂.restrict V.ι))
      (d : (singleFunctor _ 0).obj (S.X₃.restrict V.ι) ⟶ Y⟦(1 : ℤ)⟧),
      Triangle.mk f ((singleFunctor _ 0).map ((restrictFunctor V.ι).map S.g)) d ∈ distTriang _

theorem restrict_fiber {X : Scheme.{0}} {V : X.Opens} {S : ShortComplex X.Modules}
    {Y : DerivedCategory V.toScheme.Modules} (h : S.ShortExact)
    (e : Y ≅ (singleFunctor _ 0).obj (S.X₁.restrict V.ι)) : RestrictionFiber V S Y := by
  have hV := h.map_of_exact (restrictFunctor V.ι)
  exact ⟨hV.epi_g,_,_,fiber hV e.symm⟩

theorem first_open_fiber (n r : ℕ) (i : Fin m) :
    RestrictionFiber (firstLayer n r i) (firstRow n i) (firstAt n r i) :=
  restrict_fiber (first_exact n i) (firstCalculation n r i)

theorem second_open_fiber (n r : ℕ) (i : Fin m) :
    RestrictionFiber (secondLayer n r i) (target n i) (secondAt n r i) :=
  restrict_fiber (target_exact n i) (secondCalculation n r i)


end IsoComm.V23.SingleMark
