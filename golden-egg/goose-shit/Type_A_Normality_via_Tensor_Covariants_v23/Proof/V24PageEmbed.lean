import Proof.V24PageConcentrated

/-! # The natural injection of degree-r support into the actual stalk of the term -/

noncomputable section
namespace IsoComm.V23.Page.Layer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 110000

open V19 V19.Hilb V19.Hilb.Compare V19.Cx V19.Stratum Layers
open scoped IsoComm.V23.Sheaves
variable {n m r : ℕ} (w : closed n m r)

variable (hr : 0 < r) (hz : Distinct w)

abbrev target : ModuleCat.{0} (Sheaves.localRing (p w)) :=
  (Support.point (R:=Sheaves.ring n m) (p w)).obj (moduleAt n m r)

def arrow : Source w ⟶ target w :=
  Supports.toTerm (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (C n m) r
    (bounded w) (concentrated w hr hz) (prior w hr)

instance arrow_mono : Mono (arrow w hr hz) :=
  Supports.toTerm_mono (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (C n m) r
    (bounded w) (concentrated w hr hz) (prior w hr)

/-- The critical stalk is an input-stable submodule of the actual term stalk. -/
def embed : Source w →ₗ[Sheaves.localRing (p w)] Sheaves.atTerm (p w) r :=
  (arrow w hr hz).hom

lemma embed_injective : Function.Injective (embed w hr hz) :=
  (ModuleCat.mono_iff_injective (arrow w hr hz)).mp inferInstance

lemma arrow_nat (f : C n m ⟶ C n m) :
    (H w r).map (Local.imageMap (Affine.onChains (R:=Sheaves.ring n m) f)) ≫ arrow w hr hz =
      arrow w hr hz ≫ (Support.point (R:=Sheaves.ring n m) (p w)).map
        (tilde.map (R:=Sheaves.ring n m) (f.f r)) :=
  Supports.toTerm_nat (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (C n m) r
    (bounded w) (concentrated w hr hz) (prior w hr) f

set_option maxRecDepth 5500

lemma embed_s (τ : Orderings m) (x : Source w) :
    embed w hr hz (inputS w τ x) = Sheaves.sGerm (p w) r τ (embed w hr hz x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (arrow_nat w hr hz (permute n τ).map)) x

lemma embed_q (f : R n m) (x : Source w) :
    embed w hr hz (inputQ w f x) = Sheaves.qGerm (p w) r f (embed w hr hz x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (arrow_nat w hr hz (Cx.multiply f).map)) x

end IsoComm.V23.Page.Layer
