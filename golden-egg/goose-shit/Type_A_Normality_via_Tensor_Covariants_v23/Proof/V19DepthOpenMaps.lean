import Proof.V19DepthOpenDesc
import Proof.V19DepthOpenCharts
import Proof.V19DepthSmooth

/-! # The finite cover, the ordered projection and the structure maps -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

open Hilb.Smooth

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

abbrev forgetOrder (S : Finset (Fin (count n m))) :
    Spec (.of (U S)) ⟶ Spec (.of (A S)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (A S) (U S)))

lemma nat₁ (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    (uAtlas n m).incl h ≫ forgetOrder S ≫ baseMap S hS = forgetOrder T ≫ baseMap T hT := by
  have he : (uAtlas n m).incl h ≫ forgetOrder S =
      forgetOrder T ≫ (bAtlas n m).incl h := by
    erw [Atlas.incl,forgetOrder,forgetOrder,Atlas.incl,← Spec.map_comp,← Spec.map_comp]
    rfl
  erw [← Category.assoc,he,Category.assoc]
  exact congrArg (forgetOrder T ≫ ·) ((bAtlas n m).chart_comp h hS hT)

def pr₁ (n m : ℕ) : ordered n m ⟶ base n m :=
  (uAtlas n m).desc (fun S hS => forgetOrder S ≫ baseMap S hS) nat₁

@[reassoc] lemma orderedMap_pr₁ (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    orderedMap S hS ≫ pr₁ n m = forgetOrder S ≫ baseMap S hS :=
  (uAtlas n m).chart_desc _ nat₁ S hS

abbrev support (S : Finset (Fin (count n m))) :
    Spec (.of (U S)) ⟶ Spec (.of (R n m)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (R n m) (U S)))

lemma nat₂ (h : S ⊆ T) (_hS : S.Nonempty) (_hT : T.Nonempty) :
    (uAtlas n m).incl h ≫ support S = support T := by
  erw [Atlas.incl,support,support,← Spec.map_comp]
  rfl

def pr₂ (n m : ℕ) : ordered n m ⟶ Spec (.of (R n m)) :=
  (uAtlas n m).desc (fun S _ => support S) nat₂

@[reassoc] lemma orderedMap_pr₂ (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    orderedMap S hS ≫ pr₂ n m = support S :=
  (uAtlas n m).chart_desc _ nat₂ S hS

abbrev scalar (S : Finset (Fin (count n m))) :
    Spec (.of (A S)) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (A S)))

lemma natℂ (h : S ⊆ T) (_hS : S.Nonempty) (_hT : T.Nonempty) :
    (bAtlas n m).incl h ≫ scalar S = scalar T := by
  erw [Atlas.incl,scalar,scalar,← Spec.map_comp]
  rfl

def structureMap (n m : ℕ) : base n m ⟶ Spec (.of ℂ) :=
  (bAtlas n m).desc (fun S _ => scalar S) natℂ

@[reassoc] lemma baseMap_structureMap (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    baseMap S hS ≫ structureMap n m = scalar S :=
  (bAtlas n m).chart_desc _ natℂ S hS

end IsoComm.V19.Hilb.Glued
