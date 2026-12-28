import Proof.V19CxFactorX
import Proof.V19DepthProbe

/-!
# Vanishing of compatible classes on the unmarked ordered charts
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Bock

variable (rep : Fin m → Fin m) (D : Finset (Fin m))

lemma ratio_clear (a : Fin (count n m)) :
    Shrink.den a {a} {a,xindex n m} = (ratioX a).val := by
  have he : Shrink.rat a (xindex n m) = (ratioX a).val := by
    simp only [Shrink.rat,Shrink.minor,index_x,ratioX_val,ratio]
  rw [← he]
  by_cases ha : a = xindex n m
  · subst a
    simp [Shrink.den]
  · rw [Shrink.den,Finset.prod_insert (by simp [ha]),Finset.prod_singleton]
    simp [Ne.symm ha]

lemma clear_part (a : Fin (count n m)) {x : K n m}
    (hx : x ∈ part rep D {a,xindex n m}) :
    ∃ k : ℕ, (ratioX a).val ^ k * x ∈ part rep D {a} := by
  refine Submodule.smul_induction_on hx (fun r hr z hz => ?_) (fun x y hx hy => ?_)
  · obtain ⟨k,hk⟩ := Shrink.clear_section (Finset.mem_singleton_self a) ∅ hz
    rw [ratio_clear] at hk
    exact ⟨k,by rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr hk⟩
  · obtain ⟨k,hk⟩ := hx
    obtain ⟨l,hl⟩ := hy
    refine ⟨k+l,?_⟩
    rw [mul_add,pow_add,mul_assoc _ _ y,mul_comm (_^k) (_^l),mul_assoc]
    exact add_mem (part_mul rep D (pow_mem (ratioX a).property _) hk)
      (part_mul rep D (pow_mem (ratioX a).property _) hl)

lemma vanish_X (hd : D.Nonempty) (hr : ∀ i ∈ D, rep i ∉ D)
    {f : Fin (count n m) → K n m}
    (hf : Matches (plain m (∅ : Finset (Fin n))) (diffs n rep D) f)
    (hx : ∀ i ∈ D, ∀ a, dx n rep i • f a ∈ part rep D {a}) :
    f (xindex n m) ∈ part rep D (xs n m) := by
  let x : U (xs n m) := ⟨_,reg_section (hf.1 (xindex n m))⟩
  let y : U (ys n m) := ⟨_,reg_section (hf.1 (yindex n m))⟩
  have h (i : Fin m) (hi : i ∈ D) :
      inc (xs n m) (dx n rep i) * x ∈ I (xs n m) rep D :=
    (part_ideal rep D _ _).mp (by
      have ht := hx i hi (xindex n m)
      rw [Algebra.smul_def] at ht
      exact ht)
  obtain ⟨t,ht⟩ := factor_subset rep D D hr (Finset.Subset.refl _) x h
  let w := ∏ i ∈ D, unitX n rep i
  have hxy : y.val - x.val ∈ part rep D (xs n m ∪ ys n m) := by
    have he : xs n m ∪ ys n m = {xindex n m,yindex n m} := by simp [xs,ys]
    rw [he]
    exact hf.2 (xindex n m) (yindex n m)
  have hgl : incl (T:=xs n m ∪ ys n m) Finset.subset_union_right y -
      incl Finset.subset_union_left (t * w) ∈ I (xs n m ∪ ys n m) rep D := by
    apply (part_ideal rep D _ _).mp
    change y.val - (t * w).val ∈ _
    rw [← sub_add_sub_cancel _ x.val _]
    exact add_mem hxy (part_mono rep D Finset.subset_union_left
      ((part_ideal rep D _ _).mpr ht))
  have hv : t ∈ J (xs n m) rep D := (overlap_vanish rep D hd hr t y hgl).1
  apply (part_ideal rep D _ x).mpr
  simpa only [sub_add_cancel] using add_mem ht (absorb_J rep D hv)

lemma vanish_all (hd : D.Nonempty) (hr : ∀ i ∈ D, rep i ∉ D)
    {f : Fin (count n m) → K n m}
    (hf : Matches (plain m (∅ : Finset (Fin n))) (diffs n rep D) f)
    (hx : ∀ i ∈ D, ∀ a, dx n rep i • f a ∈ part rep D {a}) :
    ∀ a, f a ∈ part rep D {a} := by
  intro a
  let x : U {a} := ⟨_,reg_section (hf.1 a)⟩
  apply (part_ideal rep D _ x).mpr
  apply probe a rep D hr x
  · intro i hi
    apply (part_ideal rep D _ _).mp
    have ht := hx i hi a
    rw [Algebra.smul_def] at ht
    exact ht
  · have hmem : f a ∈ part rep D {a,xindex n m} := by
      have hsub : xs n m ⊆ ({a,xindex n m} : Finset _) := by simp [xs]
      have ht := part_mono rep D hsub (vanish_X rep D hd hr hf hx)
      simpa only [sub_sub_cancel] using sub_mem ht (hf.2 a (xindex n m))
    obtain ⟨k,hk⟩ := clear_part rep D a hmem
    exact ⟨k,(part_ideal rep D _ _).mp hk⟩

end IsoComm.V19.Hilb.Curve
