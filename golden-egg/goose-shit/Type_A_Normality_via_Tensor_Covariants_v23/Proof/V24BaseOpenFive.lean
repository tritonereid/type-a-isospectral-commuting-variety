import Proof.V24BaseOpenDrop

/-!
# Removing inactive factors from (5)

The isomorphisms come from actual sheaf maps on the ordered
correspondence and therefore survive the derived direct image.
They apply on the full no-incidence open and on each mixed patch.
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
open AlgebraicGeometry
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
open V19.Hilb.Glued V19.Hilb.Geometric V19.Hilb.External V19.Hilb.Smooth
open V19.Hilb.Affine.Descent V19.Hilb.Affine Interpolation
open TensorProduct
open scoped TensorProduct
variable {n m : ℕ} {S : Finset (Fin (count n m))} {D E : Finset (Fin n)}
open Scheme.Modules

theorem dual_at_chart (hS : S.Nonempty) (h : D ⊆ E) (p : PrimeSpectrum (U S))
    (hp : Taut.projection m n (orderedMap S hS p) ∈ SingleMark.awayFromOthers m D) :
    IsIso ((SingleMark.stalk (orderedMap S hS p)).map (dropDual m h)) := by
  apply SingleMark.transport (restrictStalkNatIso (orderedMap S hS) p)
  have h₁ : ((restrictFunctor (orderedMap S hS)).obj (marked m E)).IsQuasicoherent := by
    have : (marked m E).IsQuasicoherent := orderedSheaf_qc _
    infer_instance
  have h₂ : ((restrictFunctor (orderedMap S hS)).obj (marked m D)).IsQuasicoherent := by
    have : (marked m D).IsQuasicoherent := orderedSheaf_qc _
    infer_instance
  exact SingleMark.at_chart (B := .of (U S)) p ((restrictFunctor (orderedMap S hS)).map
    (dropDual m h)) (dual_inj hS h) (dual_lift hS h p hp)

lemma dual_at_stalk (h : D ⊆ E) (x : Glued.ordered n m)
    (hx : Taut.projection m n x ∈ SingleMark.awayFromOthers m D) :
    IsIso ((SingleMark.stalk x).map (dropDual m h)) := by
  obtain ⟨S,hS,p,rfl⟩ := (uAtlas n m).chart_cover x
  exact dual_at_chart hS h p hx

variable {W : (Parts.space n m).Opens}

theorem dual_on_open (h : D ⊆ E) (hW : W ≤ SingleMark.firstOpen m D) :
    IsIso ((restrictFunctor (above W).ι).map (dropDual m h)) :=
  SingleMark.on_open _ _ fun x hx => dual_at_stalk h x (hW hx)

abbrev pushMarked (m : ℕ) (D : Finset (Fin n)) :=
  IsoComm.V23.Affine.push (R:=Sheaves.ring n m) (pr₂ n m) (marked m D)

abbrev pushedDrop (m : ℕ) (h : D ⊆ E) : pushMarked m E ⟶ pushMarked m D :=
  Cech.Balance.singleMap (pushforward (pr₂ n m)) (dropDual m h)

theorem pushedDrop_iso (h : D ⊆ E) (hW : W ≤ SingleMark.firstOpen m D) :
    IsIso ((SingleMark.restrictDerived W).map (pushedDrop m h)) :=
  SingleMark.push_local (pr₂ n m) W (dropDual m h) (dual_on_open h hW)

def retainFactors (hW : W ≤ SingleMark.firstOpen m D) :
    geometric W ≅ (SingleMark.restrictDerived W).obj (pushMarked m D) :=
  letI := pushedDrop_iso (Finset.subset_univ D) hW
  ((Integral.exactIso (restrictFunctor W.ι)).app (Comparison.transformPlus n m)).symm ≪≫
    asIso ((SingleMark.restrictDerived W).map (pushedDrop m (Finset.subset_univ D)))

def no_factors (n m : ℕ) :
    geometric (clear n m) ≅
      (SingleMark.restrictDerived (clear n m)).obj (pushMarked m (∅ : Finset (Fin n))) :=
  retainFactors (clear_open le_rfl)

def one_factor (k : Fin m) (i : Fin n) :
    geometric (patch k i) ≅
      (SingleMark.restrictDerived (patch k i)).obj (pushMarked m {i}) :=
  retainFactors (isolated_open (k:=k) (inf_le_left.trans inf_le_left))


end IsoComm.V23.BaseOpen
