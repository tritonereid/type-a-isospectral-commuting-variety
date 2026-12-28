import Proof.V19DepthFamHilbert
import Proof.V19CxFrameInclusion
import Proof.V19CxFrameRestrict

/-! # The two maps to the unmarked Hilbert scheme and the spectator affine space -/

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

abbrev Coord (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℂ

def markRing (S : Finset (Fin (count n m))) : Coord n →ₐ[ℂ] A S :=
  aeval (Sum.elim (sx S) (sy S))

lemma markRing_sub (h : S ⊆ W) :
    (restrictCoeffs h).comp (markRing S) = markRing W := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,markRing,markRing,aeval_X,aeval_X]
  cases i <;> rfl

lemma bare_nonempty (hS : S.Nonempty) : (bare S).Nonempty :=
  has (erasePoints (⟨_,hS.choose_spec⟩ : ↥S))

def forgetChart (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    aff (A S) ⟶ Glued.base 0 m :=
  contramap (insertA S) ≫ Glued.baseMap (bare S) (bare_nonempty hS)

lemma forget_sub (h : S ⊆ W) (hS : S.Nonempty) (hW : W.Nonempty) :
    (Glued.bAtlas n m).incl h ≫ forgetChart S hS = forgetChart W hW := by
  change contramap (restrictCoeffs h) ≫ contramap (insertA S) ≫ _ = _
  have e : (restrictCoeffs h).comp (insertA S) =
      (insertA W).comp (restrictCoeffs (bare_mono h)) := rfl
  rw [← Category.assoc,← contra_comp,e,contra_comp,Category.assoc]
  exact congrArg (contramap (insertA W) ≫ ·)
    (Glued.baseMap_comp (bare_mono h) (bare_nonempty hS) (bare_nonempty hW))

lemma mark_sub (h : S ⊆ W) (_hS : S.Nonempty) (_hW : W.Nonempty) :
    (Glued.bAtlas n m).incl h ≫ contramap (markRing S) = contramap (markRing W) := by
  change contramap (restrictCoeffs h) ≫ _ = _
  rw [← contra_comp,markRing_sub]

def forget (n m : ℕ) : Glued.base n m ⟶ Glued.base 0 m :=
  (Glued.bAtlas n m).desc forgetChart forget_sub

def mark (n m : ℕ) : Glued.base n m ⟶ aff (Coord n) :=
  (Glued.bAtlas n m).desc (fun S _ => contramap (markRing S)) mark_sub

@[reassoc] lemma baseMap_forget (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Glued.baseMap S hS ≫ forget n m = forgetChart S hS :=
  (Glued.bAtlas n m).chart_desc forgetChart forget_sub S hS

@[reassoc] lemma baseMap_mark (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    Glued.baseMap S hS ≫ mark n m = contramap (markRing S) :=
  (Glued.bAtlas n m).chart_desc _ mark_sub S hS

@[reassoc] lemma forget_scal (n m : ℕ) :
    forget n m ≫ Glued.structureMap 0 m = Glued.structureMap n m := by
  apply (Glued.bAtlas n m).hom_ext
  intro S hS
  change Glued.baseMap S hS ≫ _ = Glued.baseMap S hS ≫ _
  erw [baseMap_forget_assoc,forgetChart,Category.assoc,Glued.baseMap_structureMap,
    Glued.baseMap_structureMap]
  exact contra_scal _

@[reassoc] lemma mark_scal (n m : ℕ) :
    mark n m ≫ scal (Coord n) = Glued.structureMap n m := by
  apply (Glued.bAtlas n m).hom_ext
  intro S hS
  change Glued.baseMap S hS ≫ _ = Glued.baseMap S hS ≫ _
  erw [baseMap_mark_assoc,Glued.baseMap_structureMap]
  exact contra_scal _

end Global
end IsoComm.V19.Hilb.Frame

