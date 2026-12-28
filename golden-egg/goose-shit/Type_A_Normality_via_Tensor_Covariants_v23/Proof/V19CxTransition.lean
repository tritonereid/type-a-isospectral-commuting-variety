import Proof.V19CxDen
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Transition between homogeneous charts at field-valued points
-/

noncomputable section
namespace IsoComm.V19.Hilb.Shrink
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i j : Fin (count n m)}

abbrev chart (i : Fin (count n m)) := ↥(ordered n m {i})

def coord (i j : Fin (count n m)) : chart i :=
  ⟨rat i j,rat_mem (Finset.mem_singleton_self i) j⟩

@[simp] lemma coord_self (i : Fin (count n m)) : coord i i = 1 :=
  Subtype.ext (rat_self i)

lemma den_two (i j : Fin (count n m)) : den i {i} {i,j} = rat i j := by
  by_cases he : i = j
  · subst j
    simp [den]
  · simp [den,he,Ne.symm he]

theorem transition {L : Type} [Field L] (f : chart i →+* L) (hj : f (coord i j) ≠ 0) :
    ∃ g : chart j →+* L,
      (∀ p : R n m, g (algebraMap (R n m) _ p) = f (algebraMap (R n m) _ p)) ∧
      ∀ k, g (coord j k) = f (coord i k) / f (coord i j) := by
  let U := ordered n m {i,j}
  let a : chart i →+* U :=
    (Subalgebra.inclusion (ordered_mono (by simp : ({i} : Finset _) ⊆ {i,j}))).toRingHom
  let b : chart j →+* U :=
    (Subalgebra.inclusion (ordered_mono (by simp : ({j} : Finset _) ⊆ {i,j}))).toRingHom
  let _ : Algebra (chart i) U := a.toAlgebra
  have he (k : Fin (count n m)) : a (coord i j) * b (coord j k) = a (coord i k) :=
    Subtype.ext (rat_rat i j k)
  have : IsLocalization.Away (coord i j) U := by
    apply IsLocalization.Away.mk
    · exact isUnit_iff_exists_inv.mpr ⟨b (coord j i),(he i).trans (by simp)⟩
    · intro x
      obtain ⟨k,hk⟩ := clear_ordered (Finset.mem_singleton_self i) x.property
      rw [den_two] at hk
      refine ⟨k,⟨_,hk⟩,?_⟩
      apply Subtype.ext
      change x.val * rat i j ^ k = rat i j ^ k * x.val
      exact mul_comm _ _
    · intro x y h
      have heq : x = y := Subtype.ext (congrArg (fun z : U => z.val) h)
      exact ⟨0,by rw [heq]⟩
  let l : U →+* L := IsLocalization.Away.lift (coord i j) (isUnit_iff_ne_zero.mpr hj)
  have hl : ∀ x, l (a x) = f x :=
    IsLocalization.Away.lift_eq (coord i j) (isUnit_iff_ne_zero.mpr hj)
  refine ⟨l.comp b,fun p => hl (algebraMap (R n m) _ p),fun k => ?_⟩
  rw [eq_div_iff hj,RingHom.comp_apply,mul_comm,← hl,← map_mul,he,hl]

lemma ratio_zero_or_coord (i : Fin (count n m)) (b : Box m) :
    ratio b (index n m i) = 0 ∨ ∃ j, ratio b (index n m i) = (coord i j).val := by
  by_cases h : delta n b = 0
  · exact Or.inl (by simp [ratio,h])
  right
  obtain ⟨j,hj⟩ := (index n m).surjective ⟨b,h⟩
  exact ⟨j,by simp [coord,rat,minor,ratio,hj]⟩

lemma image_mem {L : Type} [Field L] (V : Subring L) (f : chart i →+* L)
    (hf : ∀ p : R n m, f (algebraMap (R n m) _ p) ∈ V)
    (hc : ∀ k, f (coord i k) ∈ V) (x : chart i) : f x ∈ V := by
  suffices ∀ (y : K n m) (hy : y ∈ ordered n m {i}), f ⟨y,hy⟩ ∈ V from this x.val x.property
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨j,hj,b,rfl⟩ := h
    have hji := Finset.mem_singleton.mp hj
    subst j
    rcases ratio_zero_or_coord i b with he | ⟨k,he⟩
    · have hz : f 0 ∈ V := by rw [map_zero]; exact V.zero_mem
      convert hz using 1
      exact congrArg f (Subtype.ext he)
    · convert hc k using 1
      exact congrArg f (Subtype.ext he)
  | algebraMap a => exact hf a
  | add u v hu hv hu' hv' =>
    exact (show f (⟨u,hu⟩ + ⟨v,hv⟩) ∈ V by rw [map_add]; exact V.add_mem hu' hv')
  | mul u v hu hv hu' hv' =>
    exact (show f (⟨u,hu⟩ * ⟨v,hv⟩) ∈ V by rw [map_mul]; exact V.mul_mem hu' hv')

end IsoComm.V19.Hilb.Shrink
