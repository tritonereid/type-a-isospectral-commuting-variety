import Proof.V19DepthFamProduct
import Proof.V19CxFrameOrdered

/-! # Forgetting the spectator sections on the ordered charts -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 80000
open TensorProduct

abbrev eraseU (S : Finset (Fin (count n m))) :
    aff (U S) ⟶ aff (U (bare S)) :=
  Spec.map (CommRingCat.ofHom (insertU S))

def eraseChart (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    aff (U S) ⟶ Glued.ordered 0 m :=
  eraseU S ≫ Glued.orderedMap (bare S) (bare_nonempty hS)

lemma erase_sub (h : S ⊆ W) (hS : S.Nonempty) (hW : W.Nonempty) :
    (Glued.uAtlas n m).incl h ≫ eraseChart S hS = eraseChart W hW := by
  have e : (Glued.uAtlas n m).incl h ≫ eraseU S =
      eraseU W ≫ (Glued.uAtlas 0 m).incl (bare_mono h) := by
    erw [Glued.Atlas.incl,eraseU,eraseU,Glued.Atlas.incl,← Spec.map_comp,← Spec.map_comp]
    rfl
  erw [eraseChart,← Category.assoc,e,Category.assoc]
  exact congrArg (eraseU W ≫ ·)
    (Glued.orderedMap_comp (bare_mono h) (bare_nonempty hS) (bare_nonempty hW))

def erase (n m : ℕ) : Glued.ordered n m ⟶ Glued.ordered 0 m :=
  (Glued.uAtlas n m).desc eraseChart erase_sub

@[reassoc] lemma orderedMap_erase (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Glued.orderedMap S hS ≫ erase n m = eraseChart S hS :=
  (Glued.uAtlas n m).chart_desc eraseChart erase_sub S hS

attribute [local instance] insertAlg markAlg mark_tower

lemma ordered_local (a : ↥S) :
    IsPullback (Glued.forgetOrder S) (eraseU S) (contramap (insertA S))
      (Glued.forgetOrder (bare S)) := by
  apply isPullback_SpecMap_of_isPushout
  refine (CommRingCat.isPushout_tensorProduct (A (bare S)) (A S) (U (bare S))).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (orderedEquiv a).toCommRingCatIso
    (by simp; rfl) (by simp) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change orderedEquiv a (x ⊗ₜ[A (bare S)] 1) = algebraMap (A S) (U S) x
    rw [orderedEquiv_tmul,map_one,Algebra.smul_def,mul_one]
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change orderedEquiv a (1 ⊗ₜ[A (bare S)] x) = insertU S x
    rw [orderedEquiv_tmul,one_smul]

lemma erase_cartesian (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsPullback (Glued.forgetOrder S) (eraseChart S hS) (forgetChart S hS) (Glued.pr₁ 0 m) :=
  (ordered_local (⟨_,hS.choose_spec⟩ : ↥S)).paste_vert
    (Glued.cartesian (bare S) (bare_nonempty hS))

end Global
end IsoComm.V19.Hilb.Frame

