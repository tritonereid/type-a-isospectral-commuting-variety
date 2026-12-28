import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Cutting a Noetherian affine scheme by transverse vector fields

Over a characteristic-zero field, a function u with D(u) = 1 modulo u is
regular. The proof uses stabilization of the annihilators of powers of u
and does not require the scheme to be reduced. We use the result successively
after imposing the earlier coordinate equations.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Fiber
open scoped nonZeroDivisors
variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

def kernelPowers (u : A) : ℕ →o Ideal A where
  toFun d := LinearMap.ker (LinearMap.mulLeft A (u ^ d))
  monotone' := by
    intro d e h z hz
    change u ^ d * z = 0 at hz
    change u ^ e * z = 0
    rw [← Nat.sub_add_cancel h,pow_add,mul_assoc,hz,mul_zero]

lemma nat_unit (k : Type*) [Field k] [CharZero k] [Algebra k A] (d : ℕ) :
    IsUnit ((d+1 : ℕ) : A) := by
  rw [← map_natCast (algebraMap k A)]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr d.succ_ne_zero)).map _

lemma annihilator_step (D : Derivation k A A) {u z : A} (hu : u ∣ D u - 1)
    (hz : u * z = 0) (d : ℕ) (hd : u^d ∣ z) : u^(d+1) ∣ z := by
  obtain ⟨w,rfl⟩ := hd
  obtain ⟨v,hv⟩ := hu
  have he : u^(d+1) * w = 0 := by rw [pow_succ',mul_assoc,hz]
  have h := congrArg D he
  rw [map_zero,Derivation.leibniz,Derivation.leibniz_pow,Nat.add_sub_cancel,
    smul_eq_mul,smul_eq_mul,nsmul_eq_mul,smul_eq_mul] at h
  have hh : w * (((d+1 : ℕ) : A) * (u^d * D u)) = ((d+1 : ℕ) : A) * (u^d * w) := by
    rw [sub_eq_iff_eq_add.mp hv]
    linear_combination (((d+1 : ℕ) : A) * v) * hz
  rw [hh] at h
  obtain ⟨b,hb⟩ := isUnit_iff_dvd_one.mp (nat_unit (A := A) k d)
  refine ⟨-(b * D w),?_⟩
  calc
    u^d*w = 1 * (u^d*w) := (one_mul _).symm
    _ = b * (((d+1 : ℕ) : A) * (u^d*w)) := by rw [hb,mul_comm _ b,mul_assoc]
    _ = u^(d+1) * -(b * D w) := by
      rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)]
      ring

lemma transverse [IsNoetherianRing A] (D : Derivation k A A) {u : A} (hu : u ∣ D u - 1) :
    u ∈ A⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro z hz
  have hd (d : ℕ) : u^d ∣ z := by
    induction d with
    | zero => rw [pow_zero];exact one_dvd _
    | succ d h => exact annihilator_step D hu hz d h
  obtain ⟨d,he⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) (kernelPowers u)
  obtain ⟨w,hw⟩ := hd d
  rw [hw] at hz ⊢
  have h : w ∈ kernelPowers u (d+1) := by
    change u ^ (d+1) * w = 0
    rw [pow_succ',mul_assoc,hz]
  rw [← he _ (Nat.le_succ d)] at h
  exact h

lemma transverse_mod [IsNoetherianRing A] (I : Ideal A) (D : Derivation k A A)
    (hI : ∀ a ∈ I, D a ∈ I) {u : A} (hu : D u - 1 ∈ I ⊔ Ideal.span {u}) :
    Ideal.Quotient.mk I u ∈ (A ⧸ I)⁰ := by
  let f := Ideal.Quotient.mkₐ k I
  have h (a : A) (ha : f a = 0) : f (D a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI _ (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  have hf : Function.Surjective f := Ideal.Quotient.mkₐ_surjective k _
  apply transverse (Derivation.liftOfSurjective hf h)
  change f u ∣ Derivation.liftOfSurjective hf h (f u) - 1
  rw [Derivation.liftOfSurjective_apply,← map_one f,← map_sub]
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hu
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hb
  rw [← he,map_add,show f a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,
    zero_add,map_mul]
  exact dvd_mul_right _ _

variable {ι : Type*}

def cut (I : Ideal A) (u : ι → A) (S : Finset ι) : Ideal A :=
  I ⊔ Ideal.span (u '' (S : Set ι))

lemma cut_mono (I : Ideal A) (u : ι → A) {S T : Finset ι} (h : S ⊆ T) :
    cut I u S ≤ cut I u T :=
  sup_le_sup_left (Ideal.span_mono (Set.image_mono h)) _

lemma cut_mem (I : Ideal A) (u : ι → A) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    u i ∈ cut I u S := by
  have hl : Ideal.span (u '' (S : Set ι)) ≤ cut I u S := le_sup_right
  exact hl (Ideal.subset_span (Set.mem_image_of_mem _ hi))

lemma cut_le {I J : Ideal A} {u : ι → A} {S : Finset ι} (hI : I ≤ J)
    (h : ∀ i ∈ S, u i ∈ J) : cut I u S ≤ J :=
  sup_le hI (Ideal.span_le.mpr (by rintro _ ⟨i,hi,rfl⟩; exact h i hi))

omit [CharZero k] in
lemma cut_stable (I : Ideal A) (D : Derivation k A A) (hI : ∀ a ∈ I, D a ∈ I)
    (u : ι → A) (S : Finset ι)
    (h : ∀ i ∈ S, D (u i) ∈ I ⊔ Ideal.span {u i}) :
    ∀ a ∈ cut I u S, D a ∈ cut I u S := by
  intro a ha
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  clear ha
  have hl : I ≤ cut I u S := le_sup_left
  have hr : Ideal.span (u '' (S : Set ι)) ≤ cut I u S := le_sup_right
  rw [map_add]
  apply (cut I u S).add_mem (hl (hI _ hx))
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,hi,rfl⟩ := hy
    have hh : I ⊔ Ideal.span {u i} ≤ cut I u S :=
      sup_le hl (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (cut_mem _ _ hi)))
    exact hh (h _ hi)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add a b _ _ h k => rw [map_add]; exact Ideal.add_mem _ h k
  | smul c a ha k =>
    rw [smul_eq_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ k)
      (Ideal.mul_mem_right _ _ (hr ha))

lemma cut_dim (I : Ideal A) (u : ι → A) (S : Finset ι)
    (h : ∀ T ⊆ S, ∀ i ∈ S, i ∉ T →
      Ideal.Quotient.mk (cut I u T) (u i) ∈ (A ⧸ cut I u T)⁰) :
    ringKrullDim (A ⧸ cut I u S) + S.card ≤ ringKrullDim (A ⧸ I) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : cut I u ∅ = I := by
      rw [cut,Finset.coe_empty,Set.image_empty,Ideal.span_empty,sup_bot_eq]
    rw [h,Finset.card_empty,Nat.cast_zero,add_zero]
  | @insert i S hi ih =>
    have hs := Finset.subset_insert i S
    have e := cut_mono I u hs
    have hh := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor e)
      (Ideal.Quotient.factor_surjective e)
      (h _ hs i (Finset.mem_insert_self _ _) hi)
      (by rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (cut_mem _ _ (Finset.mem_insert_self _ _)))
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_comm (S.card : WithBot ℕ∞),
      ← add_assoc]
    exact (add_le_add_left hh _).trans (ih (fun T hT j hj => h T (hT.trans hs) j (hs hj)))

lemma transverse_dim [IsNoetherianRing A] (I : Ideal A) (u : ι → A) (S : Finset ι)
    (h : ∀ i ∈ S, ∃ D : Derivation k A A,
      (∀ z ∈ I, D z ∈ I) ∧ D (u i) - 1 ∈ I ⊔ Ideal.span {u i} ∧
      ∀ j ∈ S, j ≠ i → D (u j) ∈ I ⊔ Ideal.span {u j}) :
    ringKrullDim (A ⧸ cut I u S) + S.card ≤ ringKrullDim (A ⧸ I) := by
  apply cut_dim
  intro T hT i hi hni
  obtain ⟨D,hI,hu,hv⟩ := h i hi
  apply transverse_mod _ D (cut_stable I _ hI _ _ fun j hj =>
    hv j (hT hj) (by rintro rfl; exact hni hj))
  have hl : I ⊔ Ideal.span {u i} ≤ cut I u T ⊔ Ideal.span {u i} :=
    sup_le_sup le_sup_left le_rfl
  exact hl hu

end IsoComm.V19.Hilb.Fiber
