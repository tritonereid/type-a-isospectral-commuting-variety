import Proof.V24AdjMain

/-! # Derivation respects natural isomorphisms -/

noncomputable section
namespace IsoComm.V23.DerivedOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory Integral
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 490000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
    [EnoughInjectives C]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)

def onComplexes : F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus where
  hom := e.hom.mapCochainComplexPlus
  inv := e.inv.mapCochainComplexPlus
  hom_inv_id := by
    ext K i
    exact e.hom_inv_id_app (K.obj.X i)
  inv_hom_id := by
    ext K i
    exact e.inv_hom_id_app (K.obj.X i)

def changeIso : F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso _ _ F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C) (Functor.isoWhiskerRight (onComplexes e) _)

end IsoComm.V23.DerivedOpen
