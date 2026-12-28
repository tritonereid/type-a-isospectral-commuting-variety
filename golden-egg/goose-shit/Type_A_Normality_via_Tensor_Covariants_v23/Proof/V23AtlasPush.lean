import Proof.V23AtlasAction
import Proof.V23PushforwardMain

/-!
# From an affine chart presentation to the derived direct image

Both the isomorphism and its compatibility with operators are in the
derived category of modules on the target scheme.
-/
noncomputable section
namespace IsoComm.V19.Hilb.Glued.Atlas.Presentation
open AlgebraicGeometry CategoryTheory Cech Cech.Direct Hyper
open IsoComm.V23.Affine
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000

variable {d : ℕ} {R : CommRingCat.{0}} {C : Atlas d}
  {E : Type} [AddCommGroup E] [Module R E] {B : Cover R E d}
  {p : C.scheme ⟶ Spec R} {a : Over C p} {M : C.scheme.Modules} [M.IsQuasicoherent]
  {Y : External.Model B} (z : Presentation a M Y)

def compute : (applyTilde R).obj (image Y.complex) ≅ push p M :=
  (applyTilde R).mapIso ((imageFunctor R).mapIso z.toCech) ≪≫
    pushIso p C.opens (injectiveResolution M) C.covering C.affine_faces

theorem compute_natural {u : B.cube.Hom B.cube} {f : M ⟶ M} (h : z.Respects u f) :
    (applyTilde R).map (imageMap (Y.chainEnd u)) ≫ z.compute.hom =
      z.compute.hom ≫ Balance.singleMap (Scheme.Modules.pushforward p) f := by
  let φ : InjectiveResolution.Hom (injectiveResolution M) (injectiveResolution M) f :=
    { hom := InjectiveResolution.desc f _ _
      ι_f_zero_comp_hom_f_zero := by
        rw [InjectiveResolution.desc_commutes_zero]
        simp }
  have b := pushIso_natural p C.opens C.covering C.affine_faces φ
  exact (((applyTilde R).map_commSq ((imageFunctor R).map_commSq
    (z.toCech_natural h))).vert_comp b).w

end IsoComm.V19.Hilb.Glued.Atlas.Presentation
