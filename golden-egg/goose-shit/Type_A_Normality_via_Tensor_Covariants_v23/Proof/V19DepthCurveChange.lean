import Proof.V19DepthCurveIso
import Proof.V19DepthAnti

/-!
# Coordinate changes for a designated alternant denominator

Any polynomial automorphism commuting with input permutations preserves
the alternating ideal. Such a change of variables carries a ratio chart
to the ratio chart with transformed denominator.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Coloring Equiv
open scoped Classical
variable {n m : ℕ} {D : R n m}

def patch (D : R n m) : Subalgebra (R n m) (K n m) :=
  Algebra.adjoin (R n m) (Set.range fun b : Box m =>
    embed n m (delta n b) / embed n m D)

lemma patch_eq (j : Fin (count n m)) :
    ordered n m {j} = patch (delta n (index n m j).val) := by
  unfold ordered patch
  congr 1
  ext x
  simp [ratio,eq_comm]

lemma patch_X (n m : ℕ) : ordered n m (xs n m) = patch (delta n (powers m)) := by
  rw [xs,patch_eq,index_x]

lemma patch_mem (D : R n m) {p : R n m} (hp : p ∈ altIdeal n m) :
    embed n m p / embed n m D ∈ patch D := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨b,rfl⟩ := h
    exact Algebra.subset_adjoin ⟨b,rfl⟩
  | zero => rw [map_zero,zero_div]; exact zero_mem _
  | add _ _ _ _ h g => rw [map_add,add_div]; exact add_mem h g
  | smul r _ _ h =>
    rw [smul_eq_mul,map_mul,mul_div_assoc]
    exact mul_mem ((patch D).algebraMap_mem _) h

def Equivariant (e : R n m ≃ₐ[ℂ] R n m) : Prop :=
  ∀ σ : Orderings m, ∀ p : R n m, qPoly σ (e p) = e (qPoly σ p)

namespace Equivariant
variable {e : R n m ≃ₐ[ℂ] R n m}

lemma symm (he : Equivariant e) : Equivariant e.symm := by
  intro σ p
  apply e.injective
  rw [← he,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

lemma image_delta (he : Equivariant e) (b : Box m) : e (delta n b) ∈ altIdeal n m := by
  have h := Procesi.antisym_mem (e (delta n b))
  have hu : IsUnit (Fintype.card (Orderings m) : R n m) := by
    have hz : (Fintype.card (Orderings m) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α:=Orderings m)).ne'
    simpa using (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ (R n m))
  have hsign (σ : Orderings m) :
      (Perm.sign σ : ℤ) * qPoly σ (e (delta n b)) = e (delta n b) := by
    rw [he,delta_perm,map_mul,map_intCast]
    rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]
  simp only [Procesi.antisym,hsign,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h

end Equivariant

def field (e : R n m ≃ₐ[ℂ] R n m) : K n m ≃+* K n m :=
  IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv

lemma field_embed (e : R n m ≃ₐ[ℂ] R n m) (p : R n m) :
    field e (embed n m p) = embed n m (e p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

lemma field_symm (e : R n m ≃ₐ[ℂ] R n m) : field e.symm = (field e).symm := by
  ext x
  apply (field e).injective
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (R n m) x
  rw [RingEquiv.apply_symm_apply,map_div₀,map_div₀,field_embed,field_embed,
    field_embed,field_embed,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

variable {e : R n m ≃ₐ[ℂ] R n m}

lemma field_mem (he : Equivariant e) {x : K n m} (hx : x ∈ patch D) :
    field e x ∈ patch (e D) := by
  induction hx using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨b,rfl⟩ := h
    rw [map_div₀,field_embed,field_embed]
    exact patch_mem _ (he.image_delta b)
  | algebraMap p =>
    rw [field_embed]
    exact (patch _).algebraMap_mem _
  | add _ _ _ _ h g => rw [map_add]; exact add_mem h g
  | mul _ _ _ _ h g => rw [map_mul]; exact mul_mem h g

lemma field_const (e : R n m ≃ₐ[ℂ] R n m) (z : ℂ) :
    field e (algebraMap ℂ (K n m) z) = algebraMap ℂ (K n m) z := by
  rw [IsScalarTower.algebraMap_apply ℂ (R n m) (K n m),field_embed,e.commutes]

def chartChange (he : Equivariant e)
    {T U : Subalgebra (R n m) (K n m)} (hT : T = patch D) (hU : U = patch (e D)) :
    T ≃ₐ[ℂ] U where
  toFun x := ⟨field e x.val,hU.ge (field_mem he (hT.le x.property))⟩
  invFun y := ⟨(field e).symm y.val, by
    have h := field_mem he.symm (hU.le y.property)
    rw [field_symm,AlgEquiv.symm_apply_apply] at h
    exact hT.ge h⟩
  left_inv _ := Subtype.ext ((field e).symm_apply_apply _)
  right_inv _ := Subtype.ext ((field e).apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_smul' z x := by
    apply Subtype.ext
    change field e (z • x.val) = z • field e x.val
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,field_const]

def isoAt (he : Equivariant e) {T : Subalgebra (R n m) (K n m)}
    (hT : T = patch (e (delta n (powers m)))) : T ≃ₐ[ℂ] R n m :=
  (chartChange he (patch_X n m) hT).symm.trans (isoX n m)

lemma isoAt_inc (he : Equivariant e) {T : Subalgebra (R n m) (K n m)}
    (hT : T = patch (e (delta n (powers m)))) (p : R n m) :
    isoAt he hT (algebraMap (R n m) T p) = param n m (e.symm p) := by
  have h : (chartChange he (patch_X n m) hT).symm (algebraMap (R n m) T p) =
      inc (xs n m) (e.symm p) := by
    apply (chartChange he (patch_X n m) hT).injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    change embed n m p = field e (embed n m (e.symm p))
    rw [field_embed,AlgEquiv.apply_symm_apply]
  rw [isoAt,AlgEquiv.trans_apply,h,isoX_inc]

lemma isoAt_ratio (he : Equivariant e) {T : Subalgebra (R n m) (K n m)}
    (hT : T = patch (e (delta n (powers m)))) (j : Fin m) :
    ((isoAt he hT).symm (py n j)).val =
      embed n m (e (replacing n j)) / embed n m (e (delta n (powers m))) := by
  change field e (decode n m (py n j)).val = _
  rw [decode_py,coord_ratio,map_div₀,field_embed,field_embed]

end IsoComm.V19.Hilb.Curve
