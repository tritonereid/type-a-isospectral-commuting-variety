import Proof.V24PunctualReduction

/-! # Reduced pullbacks after a second base change -/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 20000
set_option maxHeartbeats 150000
variable {k : Type} [Field k]
variable {A X Y Z : Scheme.{0}}

/-- A reduced fiber product respects an equality of either defining morphism. -/
def fiberCongr {a a' : A ⟶ Z} {f f' : X ⟶ Z} (ha : a = a') (hf : f = f') :
    fiberOver a f ≅ fiberOver a' f' := by
  subst a' f'
  exact .refl _

/-- The reduction of an iterated pullback agrees with the reduction of the
direct pullback, as schemes over the new base. -/
def fiberAlongSnd (a : A ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    fiberOver a (pullback.snd f g) ≅ fiberOver (a ≫ g) f := by
  refine reduceOverIso
    (pullbackSymmetry _ _ ≪≫ pullbackLeftPullbackSndIso f g a ≪≫ pullbackSymmetry _ _) ?_
  simp only [Iso.trans_hom,Category.assoc,pullbackSymmetry_hom_comp_fst,
    pullbackLeftPullbackSndIso_hom_snd,pullbackSymmetry_hom_comp_snd]

/-- The same result with the other convention for the order of the legs. -/
def fiberAlongFst (a : A ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    fiberOver a (pullback.fst g f) ≅ fiberOver (a ≫ g) f :=
  reduceOverIso (pullbackRightPullbackFstIso g f a) (pullbackRightPullbackFstIso_hom_fst _ _ _)

end IsoComm.V19.Hilb.Punctual
