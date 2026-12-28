import Proof.V24PageSupport
import Proof.V24PageAssociated
import Proof.V23Germ410
import Proof.V24LayerMain

/-! # Support over the entire closed layer and its inputs -/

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

abbrev p := Layers.prime (inc n m r w)
abbrev base (n m r : ℕ) := (Parts.U n m r).ι
abbrev H (a : ℤ) :=
  Supports.H (R:=Sheaves.ring n m) (base n m r) (inc n m r) w a
abbrev M (b : ℤ) :=
  Supports.M (R:=Sheaves.ring n m) (base n m r) (inc n m r) w b

abbrev Source : ModuleCat.{0} (Sheaves.localRing (p w)) :=
  (H w r).obj (Comparison.covPlus n m)

abbrev inputS (τ : Orderings m) : Source w ⟶ Source w :=
  (H w r).map (Layers.covS n τ)

abbrev inputQ (f : R n m) : Source w ⟶ Source w :=
  (H w r).map (Layers.covQ f)

abbrev couple := Supports.couple (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (cov n m)

abbrev spectral : CohomologicalSpectralSequence (ModuleCat.{0} (Sheaves.localRing (p w))) 1 :=
  (couple w).spectral

lemma bounded : (couple w).Bounded m :=
  Supports.bounded (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (cov n m) m

def abutment (a : ℤ) : (couple w).D 0 a ≅ (H w a).obj (Comparison.covPlus n m) :=
  Supports.abutment (R:=Sheaves.ring n m) (base n m r) (inc n m r) w (cov n m) a

abbrev Distinct : Prop := Function.Injective (PrimeStratum (p w).asIdeal).z

lemma rank (hr : 0 < r) : (PrimeStratum (p w).asIdeal).rank = r :=
  (Layers.at_closed hr _).mp ⟨w,rfl⟩

end IsoComm.V23.Page.Layer
