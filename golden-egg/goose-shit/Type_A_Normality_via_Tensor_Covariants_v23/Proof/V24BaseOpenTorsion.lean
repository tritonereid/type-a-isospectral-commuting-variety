import Proof.V24BaseOpenHomology
import Proof.V24PageChange
import Proof.V23GermRing

/-!
# Torsion-freeness at the actual local rings

For a torsion-free module over an integral affine base, every stalk
of its associated sheaf on any open is torsion-free over the local
ring of the open scheme. Both changes of local ring in this proof
are along ring isomorphisms.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
open scoped IsoComm.V23.Affine

section
variable {B D : Type} [CommRing B] [CommRing D]

lemma along_iso {M N : ModuleCat.{0} B} (e : M ≅ N)
    (h : Module.IsTorsionFree B N) : Module.IsTorsionFree B M :=
  Function.Injective.moduleIsTorsionFree e.hom e.toLinearEquiv.injective
    (fun r a => _root_.map_smul e.hom.hom r a)

lemma along_scalars (e : B ≃+* D) (M : ModuleCat.{0} D)
    (h : Module.IsTorsionFree B ((ModuleCat.restrictScalars e.toRingHom).obj M)) :
    Module.IsTorsionFree D M where
  isSMulRegular r hr := by
    obtain ⟨a,rfl⟩ := e.surjective r
    have ha : IsRegular a := by
      apply (Commute.isRegular_iff (Commute.all _)).mpr
      intro x y hxy
      apply e.injective
      apply hr.left
      exact (map_mul e a x).symm.trans ((congrArg e hxy).trans (map_mul e a y))
    exact h.isSMulRegular ha

end

def TorsionFree {X : Scheme.{0}} (M : X.Modules) : Prop :=
  ∀ x : X, Module.IsTorsionFree (X.presheaf.stalk x) ((Support.linearStalk x).obj M)

lemma transfer {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    (h : TorsionFree N) : TorsionFree M :=
  fun x => along_iso ((Support.linearStalk x).mapIso e) (h x)

variable {A : CommRingCat.{0}} [IsDomain A] (M : ModuleCat.{0} A)
    [Module.IsTorsionFree A M]

theorem on_torsion_free (V : (Spec A).Opens) : TorsionFree ((on V).obj M) := by
  intro x
  let p : PrimeSpectrum A := V.ι x
  let e := (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
  let g := (StructureSheaf.stalkIso A p).toRingEquiv
  apply along_scalars e
  apply along_scalars g
  apply along_iso ((Page.pointIso V.ι x).app (tilde M))
  apply along_iso (IsoComm.V23.Affine.localized p M).symm.toModuleIso
  exact inferInstanceAs
    (Module.IsTorsionFree (Localization p.asIdeal.primeCompl)
      (LocalizedModule p.asIdeal.primeCompl M))


end IsoComm.V23.BaseOpen
