import Proof.V19DepthCurveDiagonal
import Proof.V19DepthProduct
import Proof.V19DepthShift

/-!
# Independent differences in the second plane coordinates
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

theorem regular_diffs {L : List (Fin m)} (hl : L.Nodup) (rep : Fin m → Fin m)
    (hr : ∀ i ∈ L, rep i ∉ L) (n : ℕ) :
    IsWeaklyRegular (B n m) (L.map fun i => (X (Sum.inr i) - X (Sum.inr (rep i)) : B n m)) := by
  let f : Fin m → Fin n ⊕ Fin m := Sum.inr
  let D := (L.map f).toFinset
  let w : Fin n ⊕ Fin m → B n m := Sum.elim (fun _ => 0) (fun i => X (.inr (rep i)))
  have hw : ∀ i ∈ D, Depth.flip D w (w i) = w i := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have hne : f (rep j) ∉ D := by simpa [D,f] using hr j hj
    exact (flip_X D w (f (rep j))).trans (ite_eq_right hne)
  let e := flipEquiv D (fun _ => (0 : B n m)) (fun _ _ => map_zero _)
  let g := flipEquiv D w hw
  have h := regular_equiv g.toRingEquiv (regular_equiv e.toRingEquiv
    (regular_vars (L.map f) (hl.map Sum.inr_injective)))
  simp only [List.map_map] at h
  refine Eq.mp (congrArg (IsWeaklyRegular (B n m)) ?_) h
  apply List.map_congr_left
  intro j hj
  have hmem : f j ∈ D := List.mem_toFinset.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩)
  change g (e (X (f j))) = _
  rw [show e (X (f j)) = -X (f j) by simp [e,hmem],map_neg]
  change -Depth.flip D w (X (f j)) = _
  rw [flip_X,ite_eq_left hmem,neg_sub]
  rfl

theorem regular_dy (M : Type) [AddCommGroup M] [Module (B n m) M] [Module (R n m) M]
    [IsScalarTower (B n m) (R n m) M] [Module.Flat (B n m) M]
    (rep : Fin m → Fin m) {L : List (Fin m)} (hl : L.Nodup)
    (hr : ∀ i ∈ L, rep i ∉ L) : IsWeaklyRegular M (L.map (dy n rep)) := by
  have h := regular_transport (AddEquiv.refl M) (byMap n m) (fun r x =>
    (IsScalarTower.algebraMap_smul (R n m) r x).symm)
    (flat_transfer (regular_diffs hl rep hr n))
  simpa only [List.map_map,Function.comp_def,map_sub,byMap_p] using! h

theorem regular_I_list (S : Finset (Fin (count n m)))
    (rep : Fin m → Fin m) {L : List (Fin m)} (hl : L.Nodup)
    (hr : ∀ i ∈ L, rep i ∉ L) :
    IsWeaklyRegular (U S) (L.map fun i => inc S (dy n rep i)) := by
  have := flat_ordered_all S
  have h := regular_transport (AddEquiv.refl (U S)) (inc S) (fun r x => by
    change r • x = inc S r * x
    rw [Algebra.smul_def]; rfl)
    (regular_dy (U S) rep hl hr)
  simpa only [List.map_map,Function.comp_def] using! h

theorem regular_I (S : Finset (Fin (count n m))) (_hS : S.Nonempty) (rep : Fin m → Fin m)
    (D : Finset (Fin m)) (hr : ∀ i ∈ D, rep i ∉ D) :
    IsWeaklyRegular (U S) (D.toList.map fun i => inc S (dy n rep i)) :=
  regular_I_list S rep D.nodup_toList (by simpa using hr)

end IsoComm.V19.Hilb.Curve
