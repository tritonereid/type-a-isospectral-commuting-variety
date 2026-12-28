import Proof.V19CxNerveCochain
import Proof.V19CxNerveEnough
import Proof.V19CxModelIso

/-!
# Derived sections of the intersection diagram of the tensor Čech complexes
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


attribute [local instance] ext_small
variable {M : Type} [AddCommGroup M] [Module R M]

lemma ext_identification (F : Diagram R t) (i : ℕ) :
    Nonempty (ModuleCat.of R (Abelian.Ext (const R t) F i) ≅ (derivedSections F).homology i) :=
  ⟨(resolution R t).extIsoHomologyLinearYonedaObj F i⟩

variable {X : Cover R M t} (Y : Hilb.External.Model X)
def comparison :
    derivedSections (diagram Y.cube) ≅ Y.complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (sectionEquiv Y.cube i).toModuleIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      dsimp only [Hilb.External.Model.complex,CochainComplex.of]
      rw [CochainComplex.of_d]
      exact (section_d Y.cube i f).symm)

def comparisonExt (i : ℕ) :
    ModuleCat.of R (Abelian.Ext (const R t) (diagram Y.cube) i) ≅ Y.complex.homology i :=
  (resolution R t).extIsoHomologyLinearYonedaObj (diagram Y.cube) i ≪≫
    HomologicalComplex.homologyMapIso (comparison Y) i

end IsoComm.V19.Cech.Nerve

