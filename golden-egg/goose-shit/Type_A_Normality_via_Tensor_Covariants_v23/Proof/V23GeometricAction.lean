import Proof.V23GeometricRigid
import Proof.V23GeometricSkew
import Proof.V23McKayCubeAction
import Proof.V23McKaySkew

/-! # Precomposition gives the scalar action on local Hom groups -/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open Scheme.Modules Cech.Direct Glued Cx
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Local
variable {X : Scheme.{0}} {T M : X.Modules} {U : X.Opens}

def pre (g : T ⟶ T) (f : Local T M U) : Local T M U :=
  ⟨fun V hV => (f.val V hV).comp (g.val.app (.op V)).hom, by
    intro V W hV h x
    exact (congrArg (app f (h.trans hV)) (raw_hom g h x).symm).trans
      (f.property hV h (g.app V x))⟩

variable {R : Type} [CommRing R] (σ : R →+* (CategoryTheory.End T)ᵐᵒᵖ)

@[instance_reducible] def actionModule (M : X.Modules) (U : X.Opens) : Module R (Local T M U) where
  smul r f := pre (σ r).unop.asHom f
  one_smul f := by change pre (σ 1).unop.asHom f = _; rw [map_one]; rfl
  mul_smul r s f := by
    change pre (σ (r*s)).unop.asHom f = pre (σ r).unop.asHom (pre (σ s).unop.asHom f)
    rw [map_mul]
    rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul r s f := by
    change pre (σ (r+s)).unop.asHom f = pre (σ r).unop.asHom f + pre (σ s).unop.asHom f
    rw [map_add]
    apply ext
    intro V hV x
    exact map_add (app f hV) ((σ r).unop.asHom.app V x) ((σ s).unop.asHom.app V x)
  zero_smul f := by
    change pre (σ 0).unop.asHom f = 0
    rw [map_zero]
    apply ext
    intro V hV x
    exact map_zero (app f hV)

def action {t : ℕ} (U : Fin t → X.Opens) (hc : ⊤ ≤ iSup U) :
    (homCube T U hc).Action σ where
  module M S := actionModule σ M (face ⊤ U S)
  res_smul := by intros; rfl
  map_smul := by intros; rfl
  empty_smul _ _ _ := rfl

end Local

attribute [local instance] Symmetric.actPoly

abbrev scalarAction (m : ℕ) : R 0 m →+* RightEnd m :=
  (ρ m).comp (IsoComm.V23.McKay.Skew.base (R 0 m) (Orderings m))

def procesiAction (m : ℕ) : (procesiCube 0 m).Action (scalarAction m) :=
  Local.action (scalarAction m) (bAtlas 0 m).opens (bAtlas 0 m).covering

lemma scalar_eq {m : ℕ} (p : R 0 m) :
    (scalarAction m p).unop.asHom = (dualPolynomial p).descend := ρ_polynomial p

end IsoComm.V19.Hilb.Geometric
