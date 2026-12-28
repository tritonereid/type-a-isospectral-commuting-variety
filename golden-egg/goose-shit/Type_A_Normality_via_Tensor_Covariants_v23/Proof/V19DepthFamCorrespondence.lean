import Proof.V19DepthFamPlane

/-! # The Hilbert correspondence is Cartesian over both unmarked projections -/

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

lemma pr₂_scalar (n m : ℕ) :
    Glued.pr₂ n m ≫ scal (R n m) = Glued.pr₁ n m ≫ Glued.structureMap n m := by
  apply (Glued.uAtlas n m).hom_ext
  intro S hS
  change Glued.orderedMap S hS ≫ _ = Glued.orderedMap S hS ≫ _
  erw [Glued.orderedMap_pr₂_assoc,Glued.orderedMap_pr₁_assoc,Glued.baseMap_structureMap]
  erw [Glued.support,scal,Glued.forgetOrder,Glued.scalar,← Spec.map_comp,← Spec.map_comp]
  rfl

lemma pr₂_erase (n m : ℕ) :
    Glued.pr₂ n m ≫ contramap (insertR n m) = erase n m ≫ Glued.pr₂ 0 m := by
  apply (Glued.uAtlas n m).hom_ext
  intro S hS
  change Glued.orderedMap S hS ≫ _ = Glued.orderedMap S hS ≫ _
  erw [Glued.orderedMap_pr₂_assoc,orderedMap_erase_assoc,eraseChart,Category.assoc,
    Glued.orderedMap_pr₂]
  erw [Glued.support,contramap,eraseU,Glued.support,← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p => (insertU_inc p).symm))

lemma markRing_ordered (S : Finset (Fin (count n m))) :
    (algebraMap (R n m) (U S)).comp (insertZ n m).toRingHom =
      (algebraMap (A S) (U S)).comp (markRing S).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change algebraMap (R n m) (U S) (insertZ n m (C c)) =
      algebraMap (A S) (U S) (markRing S (C c))
    rw [insertZ,markRing,rename_C,aeval_C]
    rfl
  · intro i
    change algebraMap (R n m) (U S) (insertZ n m (X i)) =
      algebraMap (A S) (U S) (markRing S (X i))
    rw [insertZ,markRing,rename_X,aeval_X]
    cases i <;> rfl

lemma pr₂_mark (n m : ℕ) :
    Glued.pr₂ n m ≫ contramap (insertZ n m) = Glued.pr₁ n m ≫ mark n m := by
  apply (Glued.uAtlas n m).hom_ext
  intro S hS
  change Glued.orderedMap S hS ≫ _ = Glued.orderedMap S hS ≫ _
  erw [Glued.orderedMap_pr₂_assoc,Glued.orderedMap_pr₁_assoc,baseMap_mark]
  erw [Glued.support,contramap,Glued.forgetOrder,contramap,← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (markRing_ordered S))

theorem ordered_forget₂ (n m : ℕ) :
    IsPullback (Glued.pr₂ n m) (erase n m) (contramap (insertR n m)) (Glued.pr₂ 0 m) := by
  apply IsPullback.flip
  apply ((plane_product n m).paste_vert_iff (pr₂_erase n m).symm).mp
  rw [pr₂_mark,pr₂_scalar]
  exact ordered_product n m

/-- Definition 3.4, the entire correspondence and both its projections
are obtained from the unmarked correspondence by product with the
ordered spectator affine space. -/
theorem product_correspondence (n m : ℕ) :
    IsPullback (forget n m) (mark n m) (Glued.structureMap 0 m) (scal (Coord n)) ∧
    IsPullback (erase n m) (Glued.pr₁ n m ≫ mark n m)
      (Glued.pr₁ 0 m ≫ Glued.structureMap 0 m) (scal (Coord n)) ∧
    IsPullback (contramap (insertR n m)) (contramap (insertZ n m))
      (scal (R 0 m)) (scal (Coord n)) ∧
    IsPullback (Glued.pr₁ n m) (erase n m) (forget n m) (Glued.pr₁ 0 m) ∧
    IsPullback (Glued.pr₂ n m) (erase n m) (contramap (insertR n m)) (Glued.pr₂ 0 m) :=
  ⟨marked_product n m,ordered_product n m,plane_product n m,ordered_forget n m,
    ordered_forget₂ n m⟩

end Global
end IsoComm.V19.Hilb.Frame

