import Proof.V23GeometricPull
import Proof.V19DepthOpenPB
import Proof.V19CxTensorRes

/-!
# Pulling descended modules to the ordered correspondence

The base may carry a non-locally-free sheaf. Its sections and the maps
between them are computed using the pullback functor on sheaf modules
and the canonical chart restrictions.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open scoped Classical
open Scheme.Modules Glued TensorProduct IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent External Smooth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

theorem pull_qc (M : (Glued.base n m).Modules) [M.IsQuasicoherent] :
    (P (pr₁ n m) M).IsQuasicoherent := by
  apply qc_atlas (C:=uAtlas n m)
  intro I hI
  exact ⟨_,⟨pullTilde (orderedMap_pr₁ I hI) M⟩⟩

variable (D : Cartesian (bAtlas n m))

abbrev orderedSheaf : (Glued.ordered n m).Modules := P (pr₁ n m) D.glue

instance orderedSheaf_qc : (orderedSheaf D).IsQuasicoherent := pull_qc D.glue

abbrev chartObj (hS : S.Nonempty) : ModuleCat (A S) := D.obj ⟨S,hS⟩

abbrev chartStep (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    chartObj D hS →ₛₗ[inclBase h] chartObj D hT :=
  D.step (i:=⟨S,hS⟩) (j:=⟨T,hT⟩) h

def readBase (hS : S.Nonempty) :
    chartObj D hS ≃ₗ[A S] Sec (baseMap S hS) D.glue :=
  (D.sections ⟨S,hS⟩).symm

lemma readBase_step (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) (x : chartObj D hS) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (bAtlas n m) h hS
    readBase D hT (chartStep D h hS hT x) =
      openStep D.glue (baseMap_comp h hS hT) (readBase D hS x) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  apply (D.sections ⟨T,hT⟩).injective
  have e := D.sections_natural (i:=⟨S,hS⟩) (j:=⟨T,hT⟩) h ((D.sections ⟨S,hS⟩).symm x)
  rw [LinearEquiv.apply_symm_apply] at e
  exact ((D.sections ⟨T,hT⟩).apply_symm_apply _).trans e.symm

def readOrdered (hS : S.Nonempty) :
    (U S ⊗[A S] chartObj D hS) ≃ₗ[U S] Sec (orderedMap S hS) (orderedSheaf D) :=
  (LinearEquiv.baseChange (A S) (U S) _ _ (readBase D hS)).trans
    (pullEquiv (orderedMap_pr₁ S hS) D.glue)

lemma readOrdered_step (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (u : U S) (x : chartObj D hS) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Diagram.openInclusion (uAtlas n m) h hS
    openStep (orderedSheaf D) (orderedMap_comp h hS hT)
      (readOrdered D hS (u ⊗ₜ[A S] x)) =
      readOrdered D hT (orderedRes h u ⊗ₜ[A T] chartStep D h hS hT x) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
    Diagram.openInclusion (uAtlas n m) h hS
  dsimp only [readOrdered,LinearEquiv.trans_apply]
  rw [LinearEquiv.baseChange_tmul,LinearEquiv.baseChange_tmul,readBase_step]
  exact pullEquiv_natural (orderedMap_pr₁ S hS) D.glue (orderedMap_pr₁ T hT)
    (baseMap_comp h hS hT) (orderedMap_comp h hS hT) u (readBase D hS x)

theorem readOrdered_natural (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : U S ⊗[A S] chartObj D hS) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Diagram.openInclusion (uAtlas n m) h hS
    openStep (orderedSheaf D) (orderedMap_comp h hS hT) (readOrdered D hS x) =
      readOrdered D hT (TensorProduct.map (orderedRes h) (chartStep D h hS hT) x) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
    Diagram.openInclusion (uAtlas n m) h hS
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul u x => rw [map_tmul,readOrdered_step]

variable {D} {E : Cartesian (bAtlas n m)} (f : Cartesian.Morphism D E)

abbrev onOrdered : orderedSheaf D ⟶ orderedSheaf E :=
  (Scheme.Modules.pullback (pr₁ n m)).map f.descend

lemma readBase_map (hS : S.Nonempty) (x : chartObj D hS) :
    sectionsMap f.descend (baseMap S hS) (readBase D hS x) =
      readBase E hS (f.app ⟨S,hS⟩ x) := by
  apply (E.sections ⟨S,hS⟩).injective
  have e := f.on_sections ⟨S,hS⟩ ((D.sections ⟨S,hS⟩).symm x)
  rw [LinearEquiv.apply_symm_apply] at e
  exact e.trans ((E.sections ⟨S,hS⟩).apply_symm_apply _).symm

lemma readOrdered_map_tmul (hS : S.Nonempty) (u : U S) (x : chartObj D hS) :
    sectionsMap (onOrdered f) (orderedMap S hS) (readOrdered D hS (u ⊗ₜ[A S] x)) =
      readOrdered E hS (u ⊗ₜ[A S] f.app ⟨S,hS⟩ x) := by
  dsimp only [readOrdered,LinearEquiv.trans_apply,onOrdered]
  rw [LinearEquiv.baseChange_tmul,LinearEquiv.baseChange_tmul,pullEquiv_map,readBase_map]

theorem readOrdered_map (hS : S.Nonempty) (x : U S ⊗[A S] chartObj D hS) :
    (onOrdered f).app (orderedMap S hS ''ᵁ ⊤) (readOrdered D hS x) =
      readOrdered E hS ((show chartObj D hS →ₗ[A S] chartObj E hS from f.app ⟨S,hS⟩).lTensor (U S) x) := by
  change sectionsMap (onOrdered f) (orderedMap S hS) (readOrdered D hS x) = _
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul u x => exact readOrdered_map_tmul f hS u x

end IsoComm.V19.Hilb.Geometric
