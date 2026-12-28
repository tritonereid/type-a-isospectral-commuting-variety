import Proof.V19DepthFamOrderMap

/-! # Both Hilbert projections commute with adding the spectator affine space -/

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

lemma principal_cartesian (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsPullback (pullback.snd (Glued.pr₁ n m) (Glued.baseMap S hS))
      (pullback.fst (Glued.pr₁ n m) (Glued.baseMap S hS) ≫ erase n m)
      (Glued.baseMap S hS ≫ forget n m) (Glued.pr₁ 0 m) := by
  let e := (Glued.cartesian S hS).flip
  refine (erase_cartesian S hS).of_iso e.isoPullback
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom,Category.comp_id,e.isoPullback_hom_snd]
  · rw [Iso.refl_hom,Category.comp_id,← Category.assoc,e.isoPullback_hom_fst,
      orderedMap_erase]
  · rw [Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp,baseMap_forget]
  · simp

theorem ordered_forget (n m : ℕ) :
    IsPullback (Glued.pr₁ n m) (erase n m) (forget n m) (Glued.pr₁ 0 m) := by
  apply Scheme.isPullback_of_openCover _ _ _ _ (Glued.baseCover n m)
  intro i
  exact principal_cartesian i.unop.val i.unop.property

theorem ordered_product (n m : ℕ) :
    IsPullback (erase n m) (Glued.pr₁ n m ≫ mark n m)
      (Glued.pr₁ 0 m ≫ Glued.structureMap 0 m) (scal (Coord n)) :=
  (ordered_forget n m).flip.paste_vert (marked_product n m)

def orderedProductIso (n m : ℕ) :
    Glued.ordered n m ≅ pullback (Glued.pr₁ 0 m ≫ Glued.structureMap 0 m) (scal (Coord n)) :=
  (ordered_product n m).isoPullback

end Global
end IsoComm.V19.Hilb.Frame

