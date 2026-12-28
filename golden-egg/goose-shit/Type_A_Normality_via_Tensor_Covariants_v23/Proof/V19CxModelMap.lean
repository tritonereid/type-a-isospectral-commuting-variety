import Proof.V19CxModelIso

/-!
# Induced input maps on tensor cochains and their local cohomology
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open Cx Cech CategoryTheory
open scoped Classical

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {t : ℕ}
  {X : Cover A M t} {S T : Finset (Fin t)}


namespace Model
variable (Y : Model X) (u : X.cube.Hom X.cube)

def map : Y.cube.Hom Y.cube where
  app S := (Y.backward.app S).comp ((u.app S).comp (Y.forward.app S))
  natural := by
    intro S T h x
    simp only [LinearMap.comp_apply,Y.backward.natural,u.natural,Y.forward.natural]

lemma fwd_map (S : Finset (Fin t)) (x : Y.cube.obj S) :
    Y.forward.app S ((Y.map u).app S x) = u.app S (Y.forward.app S x) :=
  (Y.atPart S).apply_symm_apply (u.app S (Y.forward.app S x))

lemma map_eval (hS : S.Nonempty) (x : Y.part S) (v : Y.obj S)
    (hv : (u.app S (Y.forward.app S x) : X.part S).val = (Y.iso hS v).val) :
    ((Y.map u).app S x : Y.part S) ⟨hS⟩ = v := by
  apply (Y.iso hS).injective
  apply Subtype.ext
  refine (Y.read_apply hS ((Y.map u).app S x)).symm.trans ?_
  exact (congrArg (fun z : X.part S => z.val) (Y.fwd_map u S x)).trans hv

lemma map_degree (i : ℕ) (x : Y.cube.Term i) :
    Y.atDegree i ((Y.map u).degree i x) = u.degree i (Y.atDegree i x) :=
  funext fun D => Y.fwd_map u D.val (x D)

lemma map_loc (W : Submonoid A) (i : ℕ) (x : Y.cube.Local W i) :
    Y.localizedIso W i ((Y.map u).loc W i x) = u.loc W i (Y.localizedIso W i x) := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    change Y.forward.loc W i ((Y.map u).loc W i _) = u.loc W i (Y.forward.loc W i _)
    rw [LocalizedModule.map_mk,LocalizedModule.map_mk,LocalizedModule.map_mk,LocalizedModule.map_mk]
    exact congrArg (fun y => LocalizedModule.mk y s) (Y.map_degree u i x)

lemma map_H (W : Submonoid A) (i : ℕ) (x : Y.cube.H W i) :
    Y.cohomologyIso W i ((Y.map u).onH W i x) = u.onH W i (Y.cohomologyIso W i x) := by
  change Y.forward.onH W i ((Y.map u).onH W i x) = u.onH W i (Y.forward.onH W i x)
  obtain ⟨z,rfl⟩ := Y.cube.cl_surjective W i x
  simp only [Cube.Hom.onH_cl]
  exact congrArg _ (Subtype.ext (Y.map_loc u W (i+1) z.val))


def chainEnd : Y.complex ⟶ Y.complex where
  f a := ModuleCat.ofHom ((Y.map u).degree (a+1))
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    dsimp only [complex,CochainComplex.of]
    rw [CochainComplex.of_d,← ModuleCat.ofHom_comp,← ModuleCat.ofHom_comp]
    exact congrArg ModuleCat.ofHom (LinearMap.ext ((Y.map u).comm (i+1)))

theorem chain_natural : Y.chainEnd u ≫ Y.chainIso.hom = Y.chainIso.hom ≫ cochainMap u := by
  ext a x
  exact Y.map_degree u (a+1) x

end Model

end IsoComm.V19.Hilb.External

