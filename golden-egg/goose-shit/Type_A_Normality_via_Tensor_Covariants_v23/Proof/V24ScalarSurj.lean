import Proof.V24ScalarShift

/-! # Generators are scalar translates of traceless coordinates -/

noncomputable section
namespace IsoComm.V23.Scalars
open Matrix MvPolynomial Points
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ}

abbrev toParameters (n : ℕ) := (Coord n).val.comp (expand n)

lemma in_range (f : Coord n) (b : Bool) (c : ℂ)
    (e : ∀ p : Param n, f.val p = f.val (center p) + (coefficient n b).val p * c) :
    f.val ∈ (toParameters n).range := by
  refine ⟨C (slRestrict n f) + X b * algebraMap ℂ _ c,?_⟩
  change (expand n _).val = _
  rw [map_add,map_mul,expand_C,expand_X,AlgHom.commutes]
  exact funext fun p => (e p).symm

theorem surjective (n : ℕ) : Function.Surjective (expand n) := by
  have he : Coord n ≤ (toParameters n).range := by
    apply Algebra.adjoin_le
    intro f hf
    rcases hf with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · apply in_range (Xmat n i j) false ((1 : Cov.Mat n ℂ) i j)
      intro p
      change x p i j = x (center p) i j + scalarPart p.2.1 * _
      rw [x_center,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_add_cancel]
    · apply in_range (Ymat n i j) true ((1 : Cov.Mat n ℂ) i j)
      intro p
      change y p i j = y (center p) i j + scalarPart p.2.2 * _
      rw [y_center,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_add_cancel]
    · apply in_range (eigA i) false 1
      intro p
      change p.2.1 i = p.2.1 i - scalarPart p.2.1 + scalarPart p.2.1 * 1
      rw [mul_one,sub_add_cancel]
    · apply in_range (eigB i) true 1
      intro p
      change p.2.2 i = p.2.2 i - scalarPart p.2.2 + scalarPart p.2.2 * 1
      rw [mul_one,sub_add_cancel]
  intro f
  obtain ⟨P,hP⟩ := he f.property
  exact ⟨P,Subtype.ext hP⟩

end IsoComm.V23.Scalars
