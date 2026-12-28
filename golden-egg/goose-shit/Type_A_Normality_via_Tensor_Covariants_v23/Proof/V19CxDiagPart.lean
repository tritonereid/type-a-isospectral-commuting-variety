import Proof.V19CxDiagY

/-!
# Restriction of diagonal ideals and detection on the two principal charts
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Bock

variable (rep : Fin m → Fin m) (D : Finset (Fin m))

abbrev part (S : Finset (Fin (count n m))) : Submodule (R n m) (K n m) :=
  Ideal.ofList (diffs n rep D) • sections S ∅

lemma part_mono (h : S ⊆ T) : part rep D S ≤ part rep D T :=
  smul_mono_right _ (sections_mono h)

lemma part_ideal (S : Finset (Fin (count n m))) (x : U S) :
    x.val ∈ part rep D S ↔ x ∈ I S rep D := by
  rw [part,sections_empty]
  have h : x.val ∈ Ideal.ofList (diffs n rep D) • (ordered n m S).toSubmodule ↔
      x ∈ red (diffs n rep D) (U S) :=
    (red_sub (diffs n rep D) (A:=(ordered n m S).toSubmodule) x).symm
  rw [h,red,Ideal.smul_top_eq_map,diffs_ideal,Ideal.map_span,Set.image_image]
  rfl

lemma part_embed {p : R n m} (hp : p ∈ Ideal.ofList (diffs n rep D))
    (S : Finset (Fin (count n m))) : embed n m p ∈ part rep D S := by
  have h : (1 : K n m) ∈ sections S ∅ := by rw [sections_empty]; exact one_mem (ordered n m S)
  simpa only [Algebra.smul_def,mul_one] using! Submodule.smul_mem_smul hp h

lemma part_mul {x y : K n m} (hx : x ∈ ordered n m S) (hy : y ∈ part rep D S) :
    x * y ∈ part rep D S := by
  refine Submodule.smul_induction_on hy (fun r hr z hz => ?_) (fun _ _ he hf => ?_)
  ·
    rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (mul_section hx hz)
  · rw [mul_add]; exact add_mem he hf

lemma part_y (p : R n m) (hr : ∀ i ∈ D, rep i ∉ D)
    (hp : embed n m p ∈ part rep D (ys n m)) : closeBoth rep D n p = 0 := by
  have h := (part_ideal rep D _ (inc (ys n m) p)).mp hp
  rw [mem_I_iff rep D hr,isoY_inc,closeX_param,closeBoth_swap,
    map_eq_zero_iff _ (param_inj n m),map_eq_zero_iff _ (swap n m).injective] at h
  exact h

lemma part_dx {i : Fin m} (hi : i ∈ D) {x : K n m} (hx : x ∈ sections (ys n m) ∅) :
    dx n rep i • x ∈ part rep D (ys n m) := by
  have hm : (inc (ys n m) (dx n rep i)) ∈ I (ys n m) rep D := by
    rw [← unitY_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,hi,rfl⟩)
  rw [Algebra.smul_def,mul_comm]
  exact part_mul _ _ (reg_section hx) ((part_ideal _ _ _ _).mpr hm)

lemma part_x_den {x : K n m} (hx : x ∈ part rep D (xs n m)) :
    ∃ (k : ℕ) (p : R n m), p ∈ Ideal.ofList (diffs n rep D) ∧
      embed n m p = embed n m (delta n (powers m)) ^ k * x := by
  refine Submodule.smul_induction_on hx (fun r hr z hz => ?_) (fun x y hx hy => ?_)
  ·
    obtain ⟨d,p,_,he⟩ := represented_of_mem (reg_section hz)
    simp only [den,xs,Finset.prod_singleton,index_x] at he
    refine ⟨d,r*p,Ideal.mul_mem_right p _ hr,?_⟩
    rw [map_mul,Algebra.smul_def,mul_left_comm (embed n m _ ^ d),← he,
      mul_div_cancel₀ _ (pow_ne_zero d (mt embed_zero.mp (powers_ne n m)))]
  ·
    obtain ⟨d,p,hp,he⟩ := hx
    obtain ⟨e,q,hq,hf⟩ := hy
    let δ := delta n (powers m)
    refine ⟨d+e, δ^e*p + δ^d*q,add_mem (Ideal.mul_mem_left _ _ hp)
      (Ideal.mul_mem_left _ _ hq),?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,he,hf,pow_add,mul_add]
    dsimp [δ]
    ring

lemma part_x (p : R n m) (hr : ∀ i ∈ D, rep i ∉ D)
    (hp : embed n m p ∈ part rep D (xs n m)) : cut rep D n p = 0 := by
  obtain ⟨k,q,hq,he⟩ := part_x_den rep D hp
  rw [← map_pow,← map_mul,(embed_inj n m).eq_iff] at he
  rw [mem_diffs rep D hr,he,map_mul,map_pow,cut_power] at hq
  exact (mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ (powers_ne n m))

end IsoComm.V19.Hilb.Curve
