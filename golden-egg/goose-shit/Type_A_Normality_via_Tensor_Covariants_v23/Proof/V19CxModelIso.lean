import Proof.V19CxModel

/-!
# Comparison of Čech complexes before and after localization
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open Cx Cech CategoryTheory
open scoped Classical

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {t : ℕ}
  {X : Cover A M t}


namespace Model
variable (Y : Model X)

lemma back_fwd (a : ℕ) (x : Y.cube.Term a) :
    Y.backward.degree a (Y.forward.degree a x) = x :=
  funext fun D => (Y.atPart D.val).symm_apply_apply (x D)

lemma fwd_back (a : ℕ) (x : X.cube.Term a) :
    Y.forward.degree a (Y.backward.degree a x) = x :=
  funext fun D => (Y.atPart D.val).apply_symm_apply (x D)

def atDegree (a : ℕ) : Y.cube.Term a ≃ₗ[A] X.cube.Term a where
  toLinearMap := Y.forward.degree a
  invFun := Y.backward.degree a
  left_inv := Y.back_fwd a
  right_inv := Y.fwd_back a

def complex : CochainComplex (ModuleCat A) ℕ :=
  CochainComplex.of (fun a => ModuleCat.of A (Y.cube.Term (a+1))) (fun a =>
    ModuleCat.ofHom (Y.cube.d (a+1))) (fun a => by
      rw [← ModuleCat.ofHom_comp,show Y.cube.d (a+1+1) ∘ₗ Y.cube.d (a+1) = 0
        from LinearMap.ext (Y.cube.d_d _)]
      rfl)

def chainIso : Y.complex ≅ X.complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => (Y.atDegree (i+1)).toModuleIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      dsimp only [complex,Cover.complex,CochainComplex.of]
      rw [CochainComplex.of_d,CochainComplex.of_d]
      apply ModuleCat.hom_ext
      exact LinearMap.ext fun x => Y.forward.comm (i+1) x)

variable (W : Submonoid A) (a : ℕ)

lemma loc_back_fwd (x : Y.cube.Local W a) :
    Y.backward.loc W a (Y.forward.loc W a x) = x := by
  induction x using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk,LocalizedModule.map_mk,Y.back_fwd]

lemma loc_fwd_back (x : X.cube.Local W a) :
    Y.forward.loc W a (Y.backward.loc W a x) = x := by
  induction x using LocalizedModule.induction_on with
  | _ x s => rw [LocalizedModule.map_mk,LocalizedModule.map_mk,Y.fwd_back]

def localizedIso : Y.cube.Local W a ≃ₗ[Localization W] X.cube.Local W a where
  toLinearMap := Y.forward.loc W a
  invFun := Y.backward.loc W a
  left_inv := Y.loc_back_fwd W a
  right_inv := Y.loc_fwd_back W a

def cohomologyIso : Y.cube.H W a ≃ₗ[Localization W] X.H W a where
  toLinearMap := Y.forward.onH W a
  invFun := Y.backward.onH W a
  left_inv x := by
    change Y.backward.onH W a (Y.forward.onH W a x) = x
    obtain ⟨z,rfl⟩ := Y.cube.cl_surjective W a x
    rw [Cube.Hom.onH_cl,Cube.Hom.onH_cl]
    exact congrArg _ (Subtype.ext (Y.loc_back_fwd W (a+1) z.val))
  right_inv x := by
    change Y.forward.onH W a (Y.backward.onH W a x) = x
    obtain ⟨z,rfl⟩ := X.cube.cl_surjective W a x
    rw [Cube.Hom.onH_cl,Cube.Hom.onH_cl]
    exact congrArg _ (Subtype.ext (Y.loc_fwd_back W (a+1) z.val))

end Model

end IsoComm.V19.Hilb.External

