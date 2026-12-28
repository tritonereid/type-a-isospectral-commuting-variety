import Proof.V24UpperInverse

/-! # Successive inverse images along a locally closed immersion -/

noncomputable section
namespace IsoComm.V23.Upper
open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 100000

variable {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Z ⟶ X)

/-- Stalks after first restricting to an open and then taking an inverse image.
The formula holds for all continuous maps. -/
def stalkDouble (z : Z) : stalk (f (g z)) ≅ (inverse f ⋙ inverse g) ⋙ stalk z :=
  stalkInverse f (g z) ≪≫ Functor.isoWhiskerLeft (inverse f) (stalkInverse g z)

theorem double_isZero (F : AbSheaf Y)
    (h : ∀ z : Z, Subsingleton ↥((stalk (f (g z))).obj F)) :
    IsZero ((inverse f ⋙ inverse g).obj F) := by
  rw [TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero]
  intro z
  have hz : IsZero ((stalk (f (g z))).obj F) :=
    (AddCommGrpCat.isZero_iff_subsingleton).mpr (h z)
  exact hz.of_iso ((stalkDouble f g z).app F).symm

end IsoComm.V23.Upper
