import Proof.V24RingedSupport

/-!
# Reading stalks over the ordinary local ring

The module construction initially uses ring-valued sheaves. For a scheme
the ring of germs coincides canonically with the usual commutative local
ring. Restricting scalars through that isomorphism lets us compare the
support cohomology stalks in the category of modules over that local ring.
-/

noncomputable section
namespace IsoComm.V23.Ringed
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 115000
open TopCat TopologicalSpace Opposite

section
variable {X : TopCat.{0}} (R : X.Sheaf RingCat.{0}) (x : X)

/-- The stalk retaining its module structure over the stalk of the given ring. -/
def stalk : SheafOfModules.{0} R ⥤ ModuleCat.{0} (R.presheaf.stalk x) where
  obj M := ModuleCat.of _ ((under M).presheaf.stalk x)
  map {M N} a := ModuleCat.ofHom
    (X := ModuleCat.of (R.presheaf.stalk x) ((under M).presheaf.stalk x))
    (Y := ModuleCat.of (R.presheaf.stalk x) ((under N).presheaf.stalk x))
    { toFun := (Presheaf.stalkFunctor AddCommGrpCat x).map (underMap a).hom
      map_add' := fun u v =>
        ((Presheaf.stalkFunctor AddCommGrpCat x).map (underMap a).hom).hom.map_add u v
      map_smul' := stalk_smul a x }
  map_id M := by
    ext s
    exact congrArg (fun a => AddCommGrpCat.Hom.hom a s)
      ((SheafOfModules.toSheaf R ⋙ Upper.stalk x).map_id M)
  map_comp a b := by
    ext s
    exact congrArg (fun a => AddCommGrpCat.Hom.hom a s)
      ((SheafOfModules.toSheaf R ⋙ Upper.stalk x).map_comp a b)

end

variable {X Y : Scheme.{0}}

def ordinaryRing (y : Y) :
    Y.ringCatSheaf.presheaf.stalk y ≅
      (forget₂ CommRingCat RingCat).obj (Y.presheaf.stalk y) :=
  (preservesColimitIso (forget₂ CommRingCat RingCat)
    ((OpenNhds.inclusion y).op ⋙ Y.presheaf)).symm

def ordinaryEquiv (y : Y) : Y.ringCatSheaf.presheaf.stalk y ≃+* Y.presheaf.stalk y :=
  RingEquiv.ofBijective (ordinaryRing y).hom.hom
    (ConcreteCategory.bijective_of_isIso (ordinaryRing y).hom)

lemma ordinary_germ (y : Y) (V : Y.Opens) (h : y ∈ V) (r : Γ(Y,V)) :
    ordinaryEquiv y (Y.ringCatSheaf.presheaf.germ V y h r) = Y.presheaf.germ V y h r :=
  ConcreteCategory.congr_hom (ι_preservesColimitIso_inv (forget₂ CommRingCat RingCat)
    ((OpenNhds.inclusion y).op ⋙ Y.presheaf) (op ⟨V,h⟩)) r

lemma ordinary_smul (y : Y) (M : Y.Modules)
    (r : Y.ringCatSheaf.presheaf.stalk y) (s : (under (R:=Y.ringCatSheaf) M).presheaf.stalk y) :
    (show (Support.linearStalk y).obj M from r • s) =
      ordinaryEquiv y r • (show (Support.linearStalk y).obj M from s) := by
  obtain ⟨V, h, r, s, rfl, rfl⟩ := representatives (R:=Y.ringCatSheaf) M y r s
  rw [← germ_smul, ordinary_germ]
  exact PresheafOfModules.germ_smul (R := Y.presheaf) M.val y V h r s

variable (p : X ⟶ Y) (x : X)

def localRingEquiv : (ring p).presheaf.stalk x ≃+* Y.presheaf.stalk (p x) :=
  (ringStalk p.base x Y.ringCatSheaf).trans (ordinaryEquiv (p x))

/-- The stalk of a module on the inverse image ring, over the original local ring. -/
abbrev atPoint : Modules p ⥤ ModuleCat.{0} (Y.presheaf.stalk (p x)) :=
  stalk (ring p) x ⋙ ModuleCat.restrictScalars (localRingEquiv p x).symm.toRingHom

end IsoComm.V23.Ringed
