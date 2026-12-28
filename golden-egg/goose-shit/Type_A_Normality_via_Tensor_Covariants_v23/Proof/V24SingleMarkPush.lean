import Proof.V24SingleMarkUnmarked
import Proof.V24SingleMarkTriangle

/-!
# The actual transform of a single universal ideal

No vanishing bound on a stratum enters the proof. The exact sequence
on the ordered correspondence is taken to a distinguished triangle.
The zero and one marked cases and their restriction map identify the
third and second terms with those of the diagonal sequence.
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


abbrev push (n m : ℕ) :=
  (Scheme.Modules.pushforward (projection n m)).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.ι

abbrev productTransform (n : ℕ) (D : Finset (Fin m)) :=
  IsoComm.V23.Affine.push (projection n m) (productSheaf n D)

abbrev transformInclusion (n : ℕ) (i : Fin m) : productTransform n {i} ⟶ geometric n ∅ :=
  Cech.Balance.singleMap (Scheme.Modules.pushforward (projection n m)) (oneInclude n i)

abbrev idealTriangle (n : ℕ) (i : Fin m) :=
  (target_exact n i).singleTriangle

abbrev pushedTriangle (n : ℕ) (i : Fin m) :=
  TestPush.image (source_exact n i) (push n m)

theorem pushed_distinguished (n : ℕ) (i : Fin m) :
    pushedTriangle n i ∈ distTriang _ :=
  TestPush.image_distinguished (source_exact n i) (push n m)

def zeroPush (n m : ℕ) :
    (singleFunctor _ 0).obj (ambient n m) ≅ geometric n (∅ : Finset (Fin m)) :=
  (singleFunctor _ 0).mapIso (ambientIso n m) ≪≫ pushforward n ∅

theorem restriction_square (n : ℕ) (i : Fin m) :
    (singleFunctor _ 0).map (restrictDiagonal n i) ≫ (pushforward n {i}).hom =
      (zeroPush n m).hom ≫ geometricMap n (mark i) := by
  rw [← ambient_restriction,Functor.map_comp,Category.assoc,pushforward_natural]
  exact (Category.assoc _ _ _).symm

def onePush (n : ℕ) (i : Fin m) :
    (singleFunctor _ 0).obj (diagonalIdeal n i) ≅ productTransform n {i} :=
  compareFibers (S := idealTriangle n i) (T := pushedTriangle n i)
    (target_exact n i).singleTriangle_distinguished (pushed_distinguished n i)
    (zeroPush n m) (pushforward n {i}) (restriction_square n i)

theorem onePush_natural (n : ℕ) (i : Fin m) :
    (singleFunctor _ 0).map (diagonalInclusion n i) ≫ (zeroPush n m).hom =
      (onePush n i).hom ≫ transformInclusion n i :=
  inclusion (S := idealTriangle n i) (T := pushedTriangle n i)
    (target_exact n i).singleTriangle_distinguished (pushed_distinguished n i)
    (zeroPush n m) (pushforward n {i}) (restriction_square n i)


end IsoComm.V23.SingleMark
