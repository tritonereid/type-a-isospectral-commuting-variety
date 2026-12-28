import Proof.V19CxDiagPart

/-!
# Successive division on the primary x-chart
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

variable (rep : Fin m → Fin m) (D : Finset (Fin m))

lemma I_mono {E : Finset (Fin m)} (h : E ⊆ D) : I S rep E ≤ I S rep D :=
  Ideal.span_mono (Set.image_mono h)

lemma cancel_y (hr : ∀ i ∈ D, rep i ∉ D) {i : Fin m} (hi : i ∈ D)
    {u : U S} (hu : inc S (dy n rep i) * u ∈ I S rep (D.erase i)) :
    u ∈ I S rep (D.erase i) := by
  let E := D.erase i
  have hl : (E.toList ++ [i]).Nodup := by
    rw [List.nodup_append_comm]
    simp [E,Finset.nodup_toList]
  have he (j : Fin m) : j ∈ E.toList ++ [i] ↔ j ∈ D := by
    simp only [List.mem_append,Finset.mem_toList,List.mem_singleton,E,Finset.mem_erase]
    by_cases h : j = i <;> simp [h,hi]
  have hr' : ∀ j ∈ E.toList ++ [i], rep j ∉ E.toList ++ [i] :=
    fun j hj h => hr j ((he _).mp hj) ((he _).mp h)
  have hw := regular_I_list S rep hl hr'
  rw [List.map_append,List.map_singleton] at hw
  let L := E.toList.map fun j => inc S (dy n rep j)
  have hL : Bock.red L (U S) = I S rep (D.erase i) := by
    rw [Bock.red,Ideal.smul_eq_mul,Ideal.mul_top]
    unfold I Ideal.ofList
    congr 1
    ext z
    simp [L,E,Set.mem_image,and_comm]
  rw [← hL] at hu ⊢
  exact Bock.cancel_red hw hu

lemma peel (hr : ∀ i ∈ D, rep i ∉ D) {i : Fin m} (hi : i ∈ D)
    {h : U (xs n m)} (hx : inc (xs n m) (dx n rep i) * h ∈ I (xs n m) rep D) :
    ∃ v : U (xs n m), h - v * unitX n rep i ∈ I (xs n m) rep (D.erase i) := by
  let S := xs n m
  have he : I S rep D = Ideal.span (insert (inc S (dy n rep i))
      ((fun j => inc S (dy n rep j)) '' ↑(D.erase i))) := by
    rw [I]
    nth_rw 1 [← Finset.insert_erase hi]
    rw [Finset.coe_insert,Set.image_insert_eq]
  rw [he,Ideal.mem_span_insert] at hx
  obtain ⟨a,z,hz,ha⟩ := hx
  refine ⟨a,cancel_y rep D hr hi ?_⟩
  change inc S (dy n rep i) * (h - a * unitX n rep i) ∈ _
  have hz' : z = inc S (dx n rep i) * h - a * inc S (dy n rep i) := by rw [ha,add_sub_cancel_left]
  rw [hz'] at hz
  rw [← unitX_mul]
  convert Ideal.mul_mem_left (I S rep (D.erase i)) (unitX n rep i) hz using 1
  rw [← unitX_mul]
  ring


lemma absorb {P : Finset (Fin m)} (hP : P ⊆ D) {i : Fin m} (hi : i ∈ P)
    (h : U (xs n m)) :
    inc (xs n m) (dx n rep i) * (h * ∏ j ∈ P, unitX n rep j) ∈ I (xs n m) rep D := by
  have hmem : inc (xs n m) (dy n rep i) ∈ I (xs n m) rep D :=
    Ideal.subset_span ⟨i,hP hi,rfl⟩
  rw [← Finset.prod_erase_mul P _ hi,mul_comm (inc _ _),
    ← mul_assoc h, mul_assoc,unitX_mul]
  exact Ideal.mul_mem_left _ _ hmem

lemma absorb_J {h : U (xs n m)} (hh : h ∈ J (xs n m) rep D) :
    h * ∏ i ∈ D, unitX n rep i ∈ I (xs n m) rep D := by
  induction hh using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,hi,rfl⟩ := hy
    simpa only [one_mul] using absorb rep D (Finset.Subset.refl _) hi (1 : U (xs n m))
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r _ _ hx =>
    rw [smul_eq_mul,mul_assoc]
    exact Ideal.mul_mem_left _ r hx

theorem factor_subset (P : Finset (Fin m)) (hr : ∀ i ∈ D, rep i ∉ D)
    (hP : P ⊆ D) (h : U (xs n m))
    (hx : ∀ i ∈ P, inc (xs n m) (dx n rep i) * h ∈ I (xs n m) rep D) :
    ∃ t, h - t * ∏ j ∈ P, unitX n rep j ∈ I (xs n m) rep D := by
  induction P using Finset.induction_on generalizing D h with
  | empty => exact ⟨h,by simp⟩
  | @insert i P hi ih =>
    let A := xs n m
    let w := ∏ j ∈ P, unitX n rep j
    have hid : i ∈ D := hP (Finset.mem_insert_self _ _)
    have hd : P ⊆ D := (Finset.subset_insert i P).trans hP
    have hp : P ⊆ D.erase i := Finset.subset_erase.mpr ⟨hd,hi⟩
    obtain ⟨v,hv⟩ := ih D hr hd h (fun j hj => hx j (Finset.mem_insert_of_mem hj))
    have hxi : inc A (dx n rep i) * (v*w) ∈ I A rep D := by
      have ht := sub_mem (hx i (Finset.mem_insert_self _ _))
        (Ideal.mul_mem_left (I A rep D) (inc A (dx n rep i)) hv)
      rwa [mul_sub,sub_sub_cancel] at ht
    obtain ⟨b,hb⟩ := peel rep D hr hid hxi
    have hj (j : Fin m) (hj : j ∈ P) :
        inc A (dx n rep j) * b ∈ I A rep (D.erase i) := by
      have ht := sub_mem (absorb rep (D.erase i) hp hj v)
        (Ideal.mul_mem_left (I A rep (D.erase i)) (inc A (dx n rep j)) hb)
      rw [mul_sub,sub_sub_cancel] at ht
      apply cancel_y rep D hr hid
      rw [← unitX_mul]
      convert Ideal.mul_mem_left (I A rep (D.erase i)) (inc A (dx n rep i)) ht using 1
      ring
    have he : ∀ j ∈ D.erase i, rep j ∉ D.erase i := fun j hj hmem =>
      hr j (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hmem)
    obtain ⟨t,ht⟩ := ih _ he hp b hj
    have hm := I_mono (S:=A) rep D (Finset.erase_subset i D)
    refine ⟨t,?_⟩
    rw [Finset.prod_insert hi]
    have hl := add_mem hv (hm (add_mem hb (Ideal.mul_mem_right (unitX n rep i) _ ht)))
    change h - t * (unitX n rep i * w) ∈ I A rep D
    convert hl using 1
    dsimp [w]
    ring


end IsoComm.V19.Hilb.Curve
