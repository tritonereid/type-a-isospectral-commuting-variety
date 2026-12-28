import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Two images in an extension field

Independent elements in the second image over the first remain independent
over the ground field. This also applies to images of nonreduced fibers.
-/
noncomputable section
namespace IsoComm.V23.Pair
open Algebra
open scoped Classical
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem trdeg_sup (A B : Subalgebra k L) :
    trdeg k ↥(A ⊔ B) ≤ trdeg k A + trdeg k B := by
  let C := adjoin A (B : Set L)
  have e : C.restrictScalars k = A ⊔ B := by
    rw [Subalgebra.restrictScalars_adjoin, adjoin_eq]
    change A.val.range ⊔ B = _
    rw [A.range_val]
  rw [← e]
  change trdeg k C ≤ _
  rw [← trdeg_add_eq k A (A := C)]
  refine add_le_add le_rfl ?_
  let s : Set C := {x | x.val ∈ B}
  have hs : adjoin A s = ⊤ := by
    apply top_unique
    rintro ⟨x,hx⟩ htop
    clear htop
    change x ∈ adjoin A (B : Set L) at hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact subset_adjoin (s := s) hy
    | algebraMap r => exact (adjoin A s).algebraMap_mem r
    | add x y hx hy h₁ h₂ => exact add_mem h₁ h₂
    | mul x y hx hy h₁ h₂ => exact mul_mem h₁ h₂
  have : Algebra.IsAlgebraic (adjoin A s) C := by
    constructor
    intro x
    exact isAlgebraic_algebraMap (A := ↥C) (⟨x,by rw [hs]; trivial⟩ : adjoin A s)
  obtain ⟨t,ht,h⟩ := exists_isTranscendenceBasis_subset (R := ↥A) s
  let x : t → B := fun i => ⟨i.val.val,ht i.property⟩
  have hx : AlgebraicIndependent k x := by
    apply AlgebraicIndependent.of_comp B.val
    exact (h.1.restrictScalars (algebraMap k A).injective).map
      (f := C.val.restrictScalars k) (Subtype.val_injective.injOn)
  rw [← h.cardinalMk_eq_trdeg]
  exact hx.cardinalMk_le_trdeg

end IsoComm.V23.Pair
