import Proof.V19DepthCurveOverlap
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The overlap as a principal localization of either chart -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Coloring
variable {n m : ℕ}

section Common
variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]
  (X : Subalgebra A K) (u : X)

def clearPowers : Subalgebra A K where
  carrier := {x | ∃ k : ℕ, u.val^k * x ∈ X}
  algebraMap_mem' a := ⟨0,by rw [pow_zero,one_mul]; exact X.algebraMap_mem a⟩
  add_mem' := by
    rintro x y ⟨i,hx⟩ ⟨j,hy⟩
    refine ⟨i+j,?_⟩
    rw [mul_add,pow_add,mul_comm (u.val^i) (u.val^j),mul_assoc,
      mul_comm (u.val^j) (u.val^i),mul_assoc]
    exact add_mem (mul_mem (pow_mem u.property _) hx) (mul_mem (pow_mem u.property _) hy)
  mul_mem' := by
    rintro x y ⟨i,hx⟩ ⟨j,hy⟩
    exact ⟨i+j,by rw [pow_add,mul_mul_mul_comm]; exact mul_mem hx hy⟩

lemma clearPowers_le : X ≤ clearPowers X u := fun x hx =>
  ⟨0, by rw [pow_zero,one_mul]; exact hx⟩

lemma localization_of_powers (Y : Subalgebra A K) (h : X ≤ Y)
    (hu : u.val ≠ 0) (hv : u.val⁻¹ ∈ Y) (hc : Y ≤ clearPowers X u) :
    letI : Algebra X Y := (Subalgebra.inclusion h).toRingHom.toAlgebra
    IsLocalization.Away u Y := by
  let : Algebra X Y := (Subalgebra.inclusion h).toRingHom.toAlgebra
  apply IsLocalization.Away.mk
  · exact isUnit_iff_exists_inv.mpr ⟨⟨_,hv⟩,Subtype.ext (mul_inv_cancel₀ hu)⟩
  · intro y
    obtain ⟨k,hk⟩ := hc y.property
    exact ⟨k,⟨_,hk⟩,Subtype.ext (mul_comm y.val (u.val^k))⟩
  · intro x y he
    have he' : x = y := Subtype.ext (congrArg (fun w : Y => w.val) he)
    exact ⟨0,by rw [he']⟩

end Common

variable {D E : R n m} {X Y : Subalgebra (R n m) (K n m)}

lemma patch_away (hX : X = patch D) (hY : Y = patch E)
    (hD : D ∈ altIdeal n m) (hD' : D ≠ 0) (hE' : E ≠ 0)
    (u : X) (hu : u.val = embed n m E / embed n m D) :
    letI : Algebra X ↥(X ⊔ Y) :=
      (Subalgebra.inclusion (show X ≤ X ⊔ Y from le_sup_left)).toRingHom.toAlgebra
    IsLocalization.Away u ↥(X ⊔ Y) := by
  have d0 : embed n m D ≠ 0 := mt embed_zero.mp hD'
  have e0 : embed n m E ≠ 0 := mt embed_zero.mp hE'
  have hi : u.val⁻¹ ∈ Y := by
    rw [hu,inv_div,hY]
    exact patch_mem E hD
  refine localization_of_powers X u (X ⊔ Y) le_sup_left
    (by rw [hu]; exact div_ne_zero e0 d0) ((show Y ≤ X ⊔ Y from le_sup_right) hi) ?_
  apply sup_le (clearPowers_le X u)
  rw [hY,patch]
  apply Algebra.adjoin_le
  rintro _ ⟨b,rfl⟩
  refine ⟨1,?_⟩
  rw [pow_one,hu,div_mul_div_comm,mul_comm (embed n m E),mul_div_mul_right _ _ e0]
  exact hX.ge (patch_mem D (delta_mem _ _))

theorem ordered_union (S T : Finset (Fin (count n m))) :
    ordered n m (S ∪ T) = ordered n m S ⊔ ordered n m T := by
  apply le_antisymm _ (sup_le (ordered_mono Finset.subset_union_left)
    (ordered_mono Finset.subset_union_right))
  apply Algebra.adjoin_le
  rintro _ ⟨i,hi,b,rfl⟩
  rcases Finset.mem_union.mp hi with h|h
  · exact (show ordered n m S ≤ ordered n m S ⊔ ordered n m T from le_sup_left) (ratio_mem b h)
  · exact (show ordered n m T ≤ ordered n m S ⊔ ordered n m T from le_sup_right) (ratio_mem b h)

theorem away_xy (n m : ℕ) :
    letI : Algebra (XChart n m) ↥(ordered n m (xs n m) ⊔ ordered n m (ys n m)) :=
      (Subalgebra.inclusion (show ordered n m (xs n m) ≤
        ordered n m (xs n m) ⊔ ordered n m (ys n m) from le_sup_left)).toRingHom.toAlgebra
    IsLocalization.Away (decode n m (jac n m))
      ↥(ordered n m (xs n m) ⊔ ordered n m (ys n m)) := by
  have hY : ordered n m (ys n m) = patch (delta n (yPowers m)) := by
    rw [ys,patch_eq,index_y]
  exact patch_away (patch_X n m) hY (delta_mem _ _) (powers_ne n m) (yPowers_ne n m)
    _ (by rw [transition_y,ratio,index_x])

theorem away_slopes (n m : ℕ) (t u : ℂ) :
    letI : Algebra (slope n m t) ↥(slope n m t ⊔ slope n m u) :=
      (Subalgebra.inclusion (show slope n m t ≤ slope n m t ⊔ slope n m u
        from le_sup_left)).toRingHom.toAlgebra
    IsLocalization.Away ((isoSlope n m t).symm (jacSlope n m (u-t)))
      ↥(slope n m t ⊔ slope n m u) :=
  patch_away (X:=slope n m t) (Y:=slope n m u) rfl rfl (slope_mem n m t)
    (slope_ne n m t) (slope_ne n m u) _ (transition_slopes n m t u)

end IsoComm.V19.Hilb.Curve
