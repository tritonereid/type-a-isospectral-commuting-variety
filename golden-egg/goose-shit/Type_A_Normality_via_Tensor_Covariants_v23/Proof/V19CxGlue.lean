import Proof.V19CxAmbient

/-!
# Global sections as compatible tuples on singleton charts
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {M : Type} [AddCommGroup M]

open Cech

variable {R : Type} [CommRing R] [Module R M] (X : Cover R M t)

def globs : Submodule R M where
  carrier := {x | ∀ S : Finset (Fin t), S.Nonempty → x ∈ X.sec S}
  zero_mem' := fun S _ => (X.sec S).zero_mem
  add_mem' := fun hx hy S hs => add_mem (hx S hs) (hy S hs)
  smul_mem' := fun r _ hx S hs => (X.sec S).smul_mem r (hx S hs)

def place : globs X →ₗ[R] X.cube.Term 1 where
  toFun x S := ⟨x.val,by
    have h : S.val.Nonempty := Finset.card_pos.mp (by rw [S.property]; decide)
    rw [X.part_eq h]
    exact x.property S.val h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma place_val (x : globs X) (E : Cell t 1) : (place X x E : X.part E.val).val = x.val := rfl

lemma row_place (x : globs X) (i : Fin t) : row X (place X x) {i} = x.val :=
  row_apply _ _ (Finset.card_singleton _)

variable (K : Type) [Field K] [Algebra R K] [Module K M] [IsScalarTower R K M]

lemma pair_formula (F : Rows t M) {i j : Fin t} (h : i < j) :
    boundary K F {i,j} = F {j} - F {i} := by
  rw [boundary_formula,Finset.sum_insert (by simp [h.ne]),Finset.sum_singleton]
  rw [Finset.erase_insert_of_ne h.ne]
  simp [sign,h,h.ne,not_lt_of_ge h.le,sub_eq_add_neg,Finset.filter_insert,Finset.filter_singleton]

include K
lemma place_closed (x : globs X) : X.cube.d 1 (place X x) = 0 := by
  funext E
  apply Subtype.ext
  change (X.cube.d 1 (place X x) E : X.part E.val).val = 0
  rw [row_d_at X K]
  obtain ⟨i,j,hij,hE⟩ := Finset.card_eq_two.mp E.property
  rw [hE]
  rcases lt_or_gt_of_ne hij with h|h
  · rw [pair_formula K _ h,row_place,row_place,sub_self]
  · rw [Finset.pair_comm,pair_formula K _ h,row_place,row_place,sub_self]

lemma compatible {x : X.cube.Term 1} (hx : X.cube.d 1 x = 0) (i j : Fin t) :
    row X x {i} = row X x {j} := by
  have hb : boundary K (row X x) = 0 := by rw [← row_d X K,hx,row_zero]
  have h (a b : Fin t) (hlt : a < b) : row X x {b} = row X x {a} := by
    apply sub_eq_zero.mp
    rw [← pair_formula K _ hlt,hb]
    rfl
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (h _ _ hij).symm
  · rw [hij]
  · exact h _ _ hij

def glue (i : Fin t) : globs X ≃ₗ[R] LinearMap.ker (X.cube.d 1) where
  toFun x := ⟨place X x,place_closed X K x⟩
  invFun x := ⟨row X x.val {i},by
    rintro S ⟨j,hj⟩
    rw [compatible X K x.property i j]
    exact X.mono (Finset.singleton_subset_iff.mpr hj) (row_mem X x.val _)⟩
  left_inv x := Subtype.ext (row_place X x i)
  right_inv x := by
    apply Subtype.ext
    apply row_ext X
    intro S hs
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp hs
    exact (row_place X _ j).trans (compatible X K x.property i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


end IsoComm.V19.Compress
