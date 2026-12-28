import Proof.V23AtlasPush
import Proof.V19DepthOpenMaps
import Proof.V19CxTensorMap

/-! # The atlas of the ordered correspondence over the affine product -/
noncomputable section
namespace IsoComm.V19.Hilb.Glued
open AlgebraicGeometry CategoryTheory Cech.Direct Cx Coloring External Hilb.Affine
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

def overOrdered (n m : ℕ) : Atlas.Over (uAtlas n m) (pr₂ n m) where
  base S := CommRingCat.ofHom (algebraMap (R n m) (U S))
  comp := orderedMap_pr₂

variable (M : (ordered n m).Modules)
  (e : ∀ (S : Finset (Fin (count n m))) (hS : S.Nonempty), Twisted S (Finset.univ : Finset (Fin n)) ≃ₗ[U S]
    Sec (orderedMap (n := n) (m := m) S hS) M)

def twistChart (S : Finset (Fin (count n m))) (hs : S.Nonempty) :
    (twistModel m (Finset.univ : Finset (Fin n))).obj S ≃ₗ[R n m]
      chartSections (orderedMap S hs) ((overOrdered n m).base S) M where
  toFun := e S hs
  invFun := (e S hs).symm
  left_inv := (e S hs).left_inv
  right_inv := (e S hs).right_inv
  map_add' := map_add (e S hs)
  map_smul' r x := by
    have e₁ : r • x = (algebraMap (R n m) (U S) r) •
        (show Twisted S Finset.univ from x) :=
      (IsScalarTower.algebraMap_smul (U S) r (show Twisted S Finset.univ from x)).symm
    exact (congrArg (e S hs) e₁).trans ((e S hs).map_smul _ _)

def twistPresentation
    (he : ∀ {S T : Finset (Fin (count n m))} (h : S ⊆ T) (hs : S.Nonempty)
      (ht : T.Nonempty) (x : Twisted S Finset.univ),
      letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (ordered_mono h)).toRingHom)) := Diagram.openInclusion (uAtlas n m) h hs
      openStep M (orderedMap_comp h hs ht) (e S hs x) =
        e T ht (twistRes hs h Finset.univ x)) :
    Atlas.Presentation (overOrdered n m) M (twistModel m (Finset.univ : Finset (Fin n))) where
  iso := twistChart M e
  natural h hs ht x := by
    let : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) := Diagram.openInclusion (uAtlas n m) h hs
    exact (openStep_apply M (orderedMap_comp h hs ht) (e _ hs x)).symm.trans (he h hs ht x)


variable (M : (ordered n m).Modules)
  (e : ∀ (S : Finset (Fin (count n m))) (hS : S.Nonempty), Plain S (Finset.univ : Finset (Fin n)) ≃ₗ[U S]
    Sec (orderedMap (n := n) (m := m) S hS) M)

def plainChart (S : Finset (Fin (count n m))) (hs : S.Nonempty) :
    (plainModel m (Finset.univ : Finset (Fin n))).obj S ≃ₗ[R n m]
      chartSections (orderedMap S hs) ((overOrdered n m).base S) M where
  toFun := e S hs
  invFun := (e S hs).symm
  left_inv := (e S hs).left_inv
  right_inv := (e S hs).right_inv
  map_add' := map_add (e S hs)
  map_smul' r x := by
    have e₁ : r • x = (algebraMap (R n m) (U S) r) •
        (show Plain S Finset.univ from x) :=
      (IsScalarTower.algebraMap_smul (U S) r (show Plain S Finset.univ from x)).symm
    exact (congrArg (e S hs) e₁).trans ((e S hs).map_smul _ _)

def plainPresentation
    (he : ∀ {S T : Finset (Fin (count n m))} (h : S ⊆ T) (hs : S.Nonempty)
      (ht : T.Nonempty) (x : Plain S Finset.univ),
      letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (Subalgebra.inclusion (ordered_mono h)).toRingHom)) := Diagram.openInclusion (uAtlas n m) h hs
      openStep M (orderedMap_comp h hs ht) (e S hs x) =
        e T ht (plainRes h Finset.univ x)) :
    Atlas.Presentation (overOrdered n m) M (plainModel m (Finset.univ : Finset (Fin n))) where
  iso := plainChart M e
  natural h hs ht x := by
    let : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) := Diagram.openInclusion (uAtlas n m) h hs
    exact (openStep_apply M (orderedMap_comp h hs ht) (e _ hs x)).symm.trans (he h hs ht x)


end IsoComm.V19.Hilb.Glued
