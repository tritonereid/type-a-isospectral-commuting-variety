import Proof.V23AtlasAction
import Proof.V24TautOrdinary

/-!
# The ordinary complex of a cube and the derived sections of its nerve
-/

noncomputable section
namespace IsoComm.V23.Taut
open CategoryTheory V19.Cx V19.Cech.Direct V19.Cech.Nerve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] {t : ℕ} {X Y : Cube A t}

def nerveIso (X : Cube A t) : derivedSections (diagram X) ≅ ordinary X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (sectionEquiv X i).toModuleIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      rw [ordinary_d]
      exact (section_d X i f).symm)

theorem nerveIso_natural (f : X.Hom Y) :
    CommSq (mapDerived (sectionMap f)) (nerveIso X).hom (nerveIso Y).hom (ordinaryMap f) := by
  constructor
  ext i x
  rfl

end IsoComm.V23.Taut
