import Proof.V19CovQuotPrime

/-!
# Invariant functions on principal affine charts of the quotient
-/

noncomputable section
namespace IsoComm.V19.Hilb.Symmetric
open Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
variable {n m : ℕ} (r : B n m)

abbrev localInclusion : Localization.Away r →+* Localization.Away r.val :=
  Localization.awayMap (algebraMap (B n m) (R n m)) r

lemma localInclusion_apply (x : B n m) :
    localInclusion r (algebraMap _ _ x) = algebraMap _ _ x.val :=
  by erw [localInclusion,Localization.awayMap,IsLocalization.Away.map,IsLocalization.map_eq]; rfl

lemma localInclusion_inj : Function.Injective (localInclusion r) := by
  apply Localization.awayMap_injective_iff.mpr
  intro a ha
  have h : a = 0 := Subtype.ext ha
  exact ⟨0,by rw [h,mul_zero]⟩

abbrev localAction (σ : Orderings m) : Localization.Away r.val →+* Localization.Away r.val :=
  IsLocalization.Away.lift r.val
    (g:=(algebraMap (R n m) (Localization.Away r.val)).comp (qPoly σ).toRingHom)
    (by
      change IsUnit (algebraMap _ _ (qPoly σ r.val))
      rw [r.property σ]
      exact IsLocalization.Away.algebraMap_isUnit _)

lemma localAction_apply (σ : Orderings m) (x : R n m) :
    localAction r σ (algebraMap _ _ x) = algebraMap _ _ (qPoly σ x) :=
  IsLocalization.Away.lift_eq _ _ _

lemma fixed_lifts (hr : r ≠ 0) (x : Localization.Away r.val)
    (h : ∀ σ, localAction r σ x = x) : ∃ b, localInclusion r b = x := by
  have hv : r.val ≠ 0 := fun e => hr (Subtype.ext e)
  have inj := IsLocalization.injective (Localization.Away r.val)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hv)
  obtain ⟨d,a,ha⟩ := IsLocalization.Away.surj r.val x
  have e (σ : Orderings m) : qPoly σ a = a := by
    apply inj
    rw [← localAction_apply r σ,← ha,map_mul,h,map_pow,localAction_apply,r.property σ]
  let b : B n m := ⟨a,e⟩
  let y : Localization.Away r := algebraMap _ _ b * IsLocalization.Away.invSelf r ^ d
  have he : y * algebraMap _ _ r ^ d = algebraMap _ _ b := by
    dsimp only [y]
    rw [mul_assoc,← mul_pow,mul_comm (IsLocalization.Away.invSelf r),
      IsLocalization.Away.mul_invSelf,one_pow,mul_one]
  refine ⟨y,?_⟩
  apply (IsLocalization.Away.algebraMap_pow_isUnit r.val d).mul_left_inj.mp
  rw [ha,← localInclusion_apply,← map_pow,← map_mul,he,localInclusion_apply]

lemma local_factor (hr : r ≠ 0) {D : Type} [CommRing D]
    (f : D →+* Localization.Away r.val) (h : ∀ σ x, localAction r σ (f x) = f x) :
    ∃ g : D →+* Localization.Away r, (localInclusion r).comp g = f := by
  choose g hg using fun x => fixed_lifts r hr (f x) (fun σ => h σ x)
  let F : D →+* Localization.Away r :=
    { toFun := g
      map_one' := localInclusion_inj r (by rw [hg,map_one,map_one])
      map_mul' := fun a b => localInclusion_inj r (by rw [hg,map_mul,map_mul,hg,hg])
      map_zero' := localInclusion_inj r (by rw [hg,map_zero,map_zero])
      map_add' := fun a b => localInclusion_inj r (by rw [hg,map_add,map_add,hg,hg]) }
  exact ⟨F,RingHom.ext hg⟩

end IsoComm.V19.Hilb.Symmetric
