import Proof.V24UpperDouble
import Proof.V23LocalSupportStalk
import Proof.V23Natural

/-! # Restriction of complexes and cohomology

Inverse image here acts on the underlying sheaves of abelian groups.
Its exactness identifies the cohomology of the restricted complex with
the restriction of the original cohomology sheaf.
-/

noncomputable section
namespace IsoComm.V23.Upper
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000
open AlgebraicGeometry DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {Z Y : TopCat.{0}}

lemma inverse_mono (g : Z ⟶ Y) {F G : AbSheaf Y} (a : F ⟶ G) [Mono a] :
    Mono ((inverse g).map a) := by
  apply (Presheaf.mono_iff_stalk_mono _).mpr
  intro z
  change Mono ((inverse g ⋙ stalk z).map a)
  let e := stalkInverse g z
  have h : (inverse g ⋙ stalk z).map a =
      e.inv.app F ≫ (stalk (g z)).map a ≫ e.hom.app G := by
    rw [e.hom.naturality,← Category.assoc,e.inv_hom_id_app,Category.id_comp]
  rw [h]
  have := Functor.map_mono (stalk (g z)) a
  infer_instance

lemma inverse_leftExact (g : Z ⟶ Y) : PreservesFiniteLimits (inverse g) := by
  have : (inverse g).PreservesMonomorphisms := ⟨fun a _ => inverse_mono g a⟩
  have : HasBinaryBiproducts (AbSheaf Y) := HasBinaryBiproducts.of_hasBinaryProducts
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (inverse g)
  have := Functor.additive_of_preservesBinaryBiproducts (inverse g)
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels (inverse g)
  exact Functor.preservesFiniteLimits_of_preservesHomology (inverse g)

variable (X : Scheme.{0}) (f : Y ⟶ X.toTopCat)

abbrev underlying : X.Modules ⥤ AbSheaf X.toTopCat :=
  SheafOfModules.toSheaf.{0} X.ringCatSheaf

abbrev restrictAb : X.Modules ⥤ AbSheaf Y := underlying X ⋙ inverse f

scoped instance restrictAb_left : PreservesFiniteLimits (restrictAb X f) := by
  have := inverse_leftExact f
  have : PreservesFiniteLimits (underlying X) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{0} X.ringCatSheaf))
  exact comp_preservesFiniteLimits (underlying X) (inverse f)

scoped instance restrictAb_right : PreservesFiniteColimits (restrictAb X f) := by
  have : (underlying X).Additive :=
    inferInstanceAs (SheafOfModules.toSheaf.{0} X.ringCatSheaf).Additive
  have : (underlying X).PreservesHomology := Support.exact_forget_sheaf X
  have := Functor.preservesFiniteColimits_of_preservesHomology (underlying X)
  exact comp_preservesFiniteColimits (underlying X) (inverse f)

scoped instance restrictAb_add : (restrictAb X f).Additive :=
  Functor.additive_of_preserves_binary_products _

variable (g : Z ⟶ Y) (a : ℤ)

/-- Inverse image of the cohomology sheaf of the restricted complex. -/
abbrev restrictedH : DerivedCategory X.Modules ⥤ AbSheaf Z :=
  ((restrictAb X f).mapDerivedCategory ⋙ homologyFunctor _ a) ⋙ inverse g

abbrev ambientH : DerivedCategory X.Modules ⥤ AbSheaf X.toTopCat :=
  homologyFunctor _ a ⋙ underlying X

def restrictIso :
    restrictedH X f g a ≅ ambientH X a ⋙ (inverse f ⋙ inverse g) :=
  Functor.isoWhiskerRight (Affine.derivedH (restrictAb X f) a) (inverse g)

/-- The stalk comparison is compatible with every morphism in the derived category. -/
def readStalk (z : Z) :
    ambientH X a ⋙ stalk (f (g z)) ≅ restrictedH X f g a ⋙ stalk z :=
  Functor.isoWhiskerLeft (ambientH X a) (stalkDouble f g z) ≪≫
    Functor.isoWhiskerRight (restrictIso X f g a).symm (stalk z)

end IsoComm.V23.Upper
