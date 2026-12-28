import Proof.V19CxNerveResolution

/-!
# The Čech cochains compute derived sections of the intersection diagram
-/

noncomputable section
namespace IsoComm.V19.Cech.Nerve
open Cx CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 60000
variable {t d : ℕ} {R : Type} [CommRing R]


variable (X : Cube R t)

def diagram : Diagram R t where
  obj S := ModuleCat.of R (X.obj S.val)
  map e := ModuleCat.ofHom (X.map (leOfHom e))
  map_id _ := ModuleCat.hom_ext (LinearMap.ext X.refl)
  map_comp e f := ModuleCat.hom_ext (LinearMap.ext fun x => (X.trans (leOfHom e) (leOfHom f) x).symm)

def sectionEquiv (d : ℕ) :
    ((simplex R t).X d ⟶ diagram X) ≃ₗ[R] X.Term (d+1) :=
  readEquiv (diagram X) d

lemma section_d (d : ℕ) (f : (simplex R t).X d ⟶ diagram X) :
    sectionEquiv X (d+1) ((simplex R t).d (d+1) d ≫ f) =
      X.d (d+1) (sectionEquiv X d f) := by
  funext D
  dsimp only [simplex]
  rw [ChainComplex.of_d]
  change f.app (site D) (bd R (site D) (d+1) (gen R (topFace D))) = _
  erw [bd_gen,map_sum,X.d_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [map_smul]
  exact congrArg (sign R D.val k.val • ·) (read_apply (F:=diagram X) (d:=d) f (cut (topFace D) k)).symm

def derivedSections (F : Diagram R t) : CochainComplex (ModuleCat R) ℕ :=
  (resolution R t).complex.linearYonedaObj R F

end IsoComm.V19.Cech.Nerve

