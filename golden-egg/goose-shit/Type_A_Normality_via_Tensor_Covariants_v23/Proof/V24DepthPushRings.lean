import Proof.V24ClosedDerived

/-!
# The morphism of ringed spaces on a support square

The rings on the two subspaces are inverse images of the ambient
structure sheaves. Restrict the ambient map of rings by the inverse
image adjunction. This gives a genuine pushforward of module sheaves
on the subspaces, compatible with the two ambient direct images.
-/

noncomputable section
namespace IsoComm.V23.DepthPush
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry Scheme.Modules TopologicalSpace
open V19.Cech.Direct Support
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 95000

variable {X Y Z T : Scheme.{0}} {f : X ⟶ Y} {i : Z ⟶ X} {j : T ⟶ Y}
    {g : Z ⟶ T} (w : i ≫ f = g ≫ j)

def baseSquare : Opens.map j.base ⋙ Opens.map g.base ≅ Opens.map f.base ⋙ Opens.map i.base :=
  Opens.mapIso (g ≫ j).base (i ≫ f).base (congrArg (fun u : Z ⟶ Y => u.base) w.symm)

local instance continuous {P Q R : TopCat.{0}} (a : P ⟶ Q) (b : Q ⟶ R) :
    (Opens.map b ⋙ Opens.map a).IsContinuous (Opens.grothendieckTopology R)
      (Opens.grothendieckTopology P) :=
  Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology Q) _

def alongSquare :
    Y.ringCatSheaf ⟶ (TopCat.Sheaf.pushforward RingCat j.base).obj
      ((TopCat.Sheaf.pushforward RingCat g.base).obj (Ringed.ring i)) :=
  SheafOfModules.pushforwardCompHom f.toRingCatSheafHom (Ringed.ringMap i.base X.ringCatSheaf) ≫
    (Functor.sheafPushforwardContinuousNatTrans (baseSquare w).hom _ _ _).app (Ringed.ring i)

def onRings : Ringed.ring j ⟶
    (TopCat.Sheaf.pushforward RingCat g.base).obj (Ringed.ring i) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat j.base).homEquiv _ _).symm
    (alongSquare w)

/-- Pushforward along the induced ringed-space map of the two subspaces. -/
abbrev onModules : Ringed.Modules i ⥤ Ringed.Modules j :=
  SheafOfModules.pushforward (F:=Opens.map g.base) (onRings w)

lemma satisfy :
    alongSquare w = SheafOfModules.pushforwardCompHom
      (Ringed.ringMap j.base Y.ringCatSheaf) (F:=Opens.map j.base) (G:=Opens.map g.base)
      (onRings w) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction RingCat j.base
  have he : a.homEquiv _ _ (onRings w) = alongSquare w :=
    (a.homEquiv _ _).apply_symm_apply _
  rw [Adjunction.homEquiv_unit] at he
  exact he.symm

def directSquare :
    Closed.direct i ⋙ pushforward f ≅ onModules w ⋙ Closed.direct j :=
  SheafOfModules.pushforwardCongr₂
    (SheafOfModules.pushforwardCompHom f.toRingCatSheafHom (Ringed.ringMap i.base X.ringCatSheaf))
      (ψ:=SheafOfModules.pushforwardCompHom
        (Ringed.ringMap j.base Y.ringCatSheaf) (G:=Opens.map g.base) (onRings w))
      (baseSquare w) (satisfy w)

end IsoComm.V23.DepthPush
