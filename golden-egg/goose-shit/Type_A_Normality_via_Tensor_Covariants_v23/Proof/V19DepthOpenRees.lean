import Proof.V19DepthOpenIso
import Proof.V19DepthOpenSmooth
import Proof.V19CovReesProj

/-! # The ordered scheme is the projective spectrum of the alternating Rees algebra -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

lemma natProj (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    (uAtlas n m).incl h ≫ OrderedProj.chart S hS = OrderedProj.chart T hT :=
  OrderedProj.chart_comp h hS

def toProj (n m : ℕ) : ordered n m ⟶ OrderedProj.scheme n m :=
  (uAtlas n m).desc OrderedProj.chart natProj

@[reassoc] lemma toProj_app (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    orderedMap S hS ≫ toProj n m = OrderedProj.chart S hS :=
  (uAtlas n m).chart_desc _ natProj S hS

instance isIso_toProj (n m : ℕ) : IsIso (toProj n m) :=
  (uAtlas n m).desc_iso OrderedProj.chart natProj OrderedProj.chart_open
    OrderedProj.chart_cover OrderedProj.chart_inter

def projIso (n m : ℕ) : ordered n m ≅ OrderedProj.scheme n m := asIso (toProj n m)

theorem toProj_pr₂ (n m : ℕ) :
    toProj n m ≫ OrderedProj.pr₂ n m = pr₂ n m := by
  apply (uAtlas n m).hom_ext
  intro S hS
  change orderedMap S hS ≫ _ = orderedMap S hS ≫ _
  rw [toProj_app_assoc,OrderedProj.chart_pr₂,orderedMap_pr₂]
  rfl

theorem proper (n m : ℕ) : IsProper (pr₂ n m) := by
  rw [← toProj_pr₂]
  infer_instance

end IsoComm.V19.Hilb.Glued
