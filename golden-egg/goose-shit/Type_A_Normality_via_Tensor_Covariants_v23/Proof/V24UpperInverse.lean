import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Stalks of inverse images of sheaves of abelian groups

The isomorphisms are natural for endomorphisms of the sheaf. This allows
vanishing of the invariant groups to pass to an actual inverse image.
-/

noncomputable section
namespace IsoComm.V23.Upper
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000

abbrev AbSheaf (X : TopCat.{0}) := X.Sheaf AddCommGrpCat.{0}

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X)

abbrev stalk (x : X) : AbSheaf X ⥤ AddCommGrpCat.{0} :=
  TopCat.Sheaf.forget _ X ⋙ Presheaf.stalkFunctor _ x

abbrev inverse : AbSheaf Y ⥤ AbSheaf X := TopCat.Sheaf.pullback _ f

lemma stalkPullback_natural {P Q : Y.Presheaf AddCommGrpCat.{0}} (a : P ⟶ Q) :
    (Presheaf.stalkFunctor _ (f x)).map a ≫ Presheaf.stalkPullbackHom _ f Q x =
      Presheaf.stalkPullbackHom _ f P x ≫
        (Presheaf.stalkFunctor _ x).map ((Presheaf.pullback _ f).map a) := by
  apply Presheaf.stalk_hom_ext P
  intro U hU
  rw [Presheaf.stalkFunctor_map_germ_assoc,Presheaf.germ_stalkPullbackHom,
    Presheaf.germ_stalkPullbackHom_assoc,Presheaf.stalkFunctor_map_germ,
    ← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ _) (NatTrans.congr_app
    ((Presheaf.pullbackPushforwardAdjunction _ f).unit.naturality a) (op U))

def stalkSheafify (P : X.Presheaf AddCommGrpCat.{0}) :
    P.stalk x ≅ (stalk x).obj ((presheafToSheaf (Opens.grothendieckTopology X) _).obj P) := by
  have := Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P
  exact asIso ((Presheaf.stalkFunctor _ x).map
    (toSheafify (Opens.grothendieckTopology X) P))

lemma stalkSheafify_natural {P Q : X.Presheaf AddCommGrpCat.{0}} (a : P ⟶ Q) :
    (Presheaf.stalkFunctor _ x).map a ≫ (stalkSheafify x Q).hom =
      (stalkSheafify x P).hom ≫
        (stalk x).map ((presheafToSheaf (Opens.grothendieckTopology X) _).map a) := by
  have h := congrArg (Presheaf.stalkFunctor _ x).map
    (toSheafify_naturality (Opens.grothendieckTopology X) a)
  simp only [Functor.map_comp] at h
  exact h

abbrev raw (f : X ⟶ Y) : AbSheaf Y ⥤ X.Presheaf AddCommGrpCat.{0} :=
  TopCat.Sheaf.forget _ Y ⋙ Presheaf.pullback _ f

def rawStalk : stalk (f x) ≅ raw f ⋙ Presheaf.stalkFunctor _ x :=
  NatIso.ofComponents (fun F => Presheaf.stalkPullbackIso _ f F.obj x)
    (fun {_ _} a => stalkPullback_natural f x a.hom)

def rawToSheafStalk :
    raw f ⋙ Presheaf.stalkFunctor _ x ≅
      (raw f ⋙ presheafToSheaf (Opens.grothendieckTopology X) _) ⋙ stalk x :=
  NatIso.ofComponents (fun F => stalkSheafify x ((raw f).obj F))
    (fun {_ _} a => stalkSheafify_natural x ((raw f).map a))

/-- The inverse image on abelian sheaves preserves the original stalk at the image. -/
def stalkInverse : stalk (f x) ≅ inverse f ⋙ stalk x :=
  rawStalk f x ≪≫ rawToSheafStalk f x ≪≫
    Functor.isoWhiskerRight (TopCat.Sheaf.pullbackIso _ f).symm (stalk x)

theorem inverse_isZero (F : AbSheaf Y)
    (h : ∀ x : X, Subsingleton ↥((stalk (f x)).obj F)) :
    IsZero ((inverse f).obj F) := by
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro x
  have hz : IsZero ((stalk (f x)).obj F) :=
    (AddCommGrpCat.isZero_iff_subsingleton).mpr (h x)
  exact hz.of_iso ((stalkInverse f x).app F).symm

end IsoComm.V23.Upper
