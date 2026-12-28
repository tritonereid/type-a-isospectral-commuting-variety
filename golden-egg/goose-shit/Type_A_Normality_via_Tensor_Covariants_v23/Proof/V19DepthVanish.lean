import Proof.V19DepthCurveLift

/-!
# The diagonal obstruction vanishes on the overlap

The hypotheses use actual regular functions on the x and y charts.
With one factor of the divided difference for each nonrepresentative
the transition law forces both diagonal classes to be zero.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
variable {n m : ℕ} (rep : Fin m → Fin m) (D : Finset (Fin m))

lemma fromX_weight (n : ℕ) : fromX n m (weight n rep D) =
    incl (T:=xy n m) Finset.subset_union_left (∏ i ∈ D, unitX n rep i) := by
  rw [weight,map_prod,map_prod]
  rfl

lemma fromY_dx (n : ℕ) (i : Fin m) :
    fromY n m (dx n rep i) = inc (xy n m) (dy n rep i) := by
  rw [dx,dy,map_sub,fromY_px,fromY_px,map_sub]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
lemma glued_of_ideal (hX : U (xs n m)) (hY : U (ys n m))
    (he : incl Finset.subset_union_right hY -
      incl Finset.subset_union_left (hX * ∏ i ∈ D, unitX n rep i) ∈ I (xy n m) rep D) :
    Glued (fromX n m) (fromY n m) rep D (isoX n m hX) (isoY n m hY) := by
  intro Φ hΦ
  have h : I (xy n m) rep D ≤ RingHom.ker Φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change Φ (inc (xy n m) (dy n rep i)) = 0
    rw [← fromY_dx,← (xy_pair n m).diff_dx,map_mul,hΦ i hi,mul_zero]

  have hz := RingHom.mem_ker.mp (h he)
  rw [map_sub,sub_eq_zero] at hz
  rw [fromY_iso,(fromX n m).map_mul,fromX_iso,fromX_weight,← map_mul]
  exact hz

theorem overlap_vanish (hD : D.Nonempty) (hr : ∀ i ∈ D, rep i ∉ D)
    (hX : U (xs n m)) (hY : U (ys n m))
    (he : incl Finset.subset_union_right hY -
      incl Finset.subset_union_left (hX * ∏ i ∈ D, unitX n rep i) ∈
        I (xs n m ∪ ys n m) rep D) :
    hX ∈ J (xs n m) rep D ∧ hY ∈ I (ys n m) rep D := by
  have hg := glued_of_ideal rep D hX hY he
  rw [mem_J_iff rep D hr,mem_I_iff rep D hr]
  exact ⟨(xy_pair n m).vanish rep D (lifts_x n m) hD hr hg,
    (xy_pair n m).swap.vanish rep D (lifts_y n m) hD hr (hg.symm rep D (xy_pair n m) hr)⟩

end IsoComm.V19.Hilb.Curve
