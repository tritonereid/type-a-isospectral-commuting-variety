import Proof.V24RingedDepth
import Proof.V24PageAtTerm
import Proof.V24PageLayer

/-! # Transferring both depth estimates to the full closed layer -/

noncomputable section
namespace IsoComm.V23.Page.Layer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules DerivedCategory
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 110000

open V19 V19.Hilb V19.Hilb.Compare V19.Cx V19.Stratum Layers
open scoped IsoComm.V23.Sheaves
variable {n m r : ℕ} (w : closed n m r)

variable (hr : 0 < r)
  {α : Type} [DecidableEq α] (s : Stratum n m α)

lemma read_zero (Z : DerivedCategory.Plus (Parts.space n m).Modules) (a : ℤ)
    (h : IsZero ((Support.linearStalk (inc n m r w)).obj
        (Support.supportedSheaf (Ringed.complement (inc n m r)) (onStage r Z) a))) :
    IsZero ((H w a).obj Z) := by
  let S := localScalars (R:=Sheaves.ring n m) (base n m r) (inc n m r w)
  exact (S.map_isZero h).of_iso
    (S.mapIso ((Ringed.localCohomologyStalk (inc n m r) w a).app (onStage r Z)))

include hr in
lemma transfer (hs : s.rank = r) (hw : p w ∈ s.locus)
    (Z : DerivedCategory.Plus (Parts.space n m).Modules) (a : ℤ)
    (h : IsZero (Ringed.localSheaf s Z a)) : IsZero ((H w a).obj Z) := by
  subst r
  apply read_zero w
  obtain ⟨z,hz⟩ := Layers.in_range s (inc n m s.rank w) hw
  have h' : IsZero ((Support.linearStalk (inc n m s.rank w)).obj
      (Support.supportedSheaf (Ringed.complement (Parts.inclusion s)) (onStage s.rank Z) a)) := by
    rw [← hz]
    exact (Ringed.localCohomology_zero_iff (Parts.inclusion s) (onStage s.rank Z) a).mp h z
  refine Closed.stalk_transfer (Ringed.complement (inc n m s.rank))
    (Ringed.complement (Parts.inclusion s)) (around s) (onStage s.rank Z) a ?_
    (inc n m s.rank w) (mem_around s (inc n m s.rank w) hw) h'
  rw [Layers.compl,Ringed.stratum_complement]
  exact away_near s hr


end IsoComm.V23.Page.Layer
