import Proof.V23PushforwardBase
import Proof.V23Restriction

/-! # Sections of the direct image over a spectrum -/

noncomputable section
namespace IsoComm.V19.Cech.Direct
open AlgebraicGeometry CategoryTheory PrimeSpectrum Opposite
open IsoComm.V23.Affine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

variable {R : CommRingCat.{0}} {X : Scheme.{0}} (p : X ⟶ Spec R)
  (Z : (Spec R).Opens)

abbrev coeff : R →+* Γ(X, p ⁻¹ᵁ Z) :=
  ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map Z.leTop.op ≫ p.app Z).hom

lemma coeff_top (r : R) : coeff p ⊤ r = p.appTop ((Scheme.ΓSpecIso R).inv r) := by
  change p.appTop ((Spec R).presheaf.map (𝟙 _) ((Scheme.ΓSpecIso R).inv r)) = _
  rw [(Spec R).presheaf.map_id]
  rfl

lemma coeff_res (r : R) : ringRes (show p ⁻¹ᵁ Z ≤ p ⁻¹ᵁ ⊤ from le_top)
    (coeff p ⊤ r) = coeff p Z r := by
  rw [coeff_top]
  exact congr($((p.naturality Z.leTop.op).symm).hom ((Scheme.ΓSpecIso R).inv r))

lemma principal_preimage (r : R) :
    p ⁻¹ᵁ (basicOpen r) = X.basicOpen (coeff p ⊤ r) := by
  rw [coeff_top, ← basicOpen_eq_of_affine, Scheme.preimage_basicOpen]
  rfl

def pushSections (M : X.Modules) :
    space M (coeff p Z) ≃ₗ[R] (sec Z).obj ((Scheme.Modules.pushforward p).obj M) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pushSectionsIso :
    secFunctor (coeff p Z) ≅ Scheme.Modules.pushforward p ⋙ sec Z :=
  NatIso.ofComponents (fun M => (pushSections p Z M).toModuleIso) (fun _ => rfl)

variable (K : CochainComplex X.Modules ℕ)
abbrev pushK := ((Scheme.Modules.pushforward p).mapHomologicalComplex _).obj K

def pushSectionsComplex :
    ((secFunctor (coeff p Z)).mapHomologicalComplex _).obj K ≅ sectionsAt (pushK p K) Z :=
  (NatIso.mapHomologicalComplex (pushSectionsIso p Z) _).app K

lemma pushSections_res :
    CommSq ((NatTrans.mapHomologicalComplex
        (secMap _ _ (show p ⁻¹ᵁ Z ≤ p ⁻¹ᵁ ⊤ from le_top) (coeff_res p Z)) _).app K)
      (pushSectionsComplex p ⊤ K).hom (pushSectionsComplex p Z K).hom
      (restriction (pushK p K) (show Z ≤ ⊤ from le_top)) := by
  constructor
  ext i x
  rfl

end IsoComm.V19.Cech.Direct
