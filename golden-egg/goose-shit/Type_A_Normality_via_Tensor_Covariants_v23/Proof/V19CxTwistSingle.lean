import Proof.V19CxTwistMap

/-!
# Removing a single collision from an operator family
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open Bock Incidence Coloring

variable (rep : Fin m → Fin m) (D : Finset (Fin m))
  {f : Fin (count n m) → Op n m} {F : Raw n m}

lemma glue_extract (hr : ∀ i ∈ D, rep i ∉ D)
    (hf : Matches (twist m (∅ : Finset (Fin n))) (diffs n rep D) f)
    (b : Box m) (σ : Orderings m) :
    ∃ p, Presents rep D (fun a => readCoeff n b σ (f a)) p :=
  plain_glue rep D hr (hf.map (readCoeff n b σ) (fun _ _ h => extract_mem h b σ))

lemma read_smul (hr : ∀ i ∈ D, rep i ∉ D)
    {x : R n m} (h : Records rep D (x • f) F)
    {b : Box m} {σ : Orderings m} {p : R n m}
    (hp : Presents rep D (fun a => readCoeff n b σ (f a)) p) :
    cut rep D n (x * p) = cut rep D n (delta n b * F σ) := by
  have ht : (x • fun a => readCoeff n b σ (f a)) =
      fun a => readCoeff n b σ ((x • f) a) := by
    funext a
    rw [Pi.smul_apply,Pi.smul_apply,map_smul]
  apply (hp.smul x).unique _ hr
  rw [ht]
  exact h.extract _ _

lemma read_y_zero (i : Fin m) (hi : i ≠ rep i)
    (hf : Matches (twist m (∅ : Finset (Fin n))) (diffs n rep {i}) f)
    (h : Records rep {i} (dx n rep i • f) F) (σ : Orderings m) :
    ∀ a, readCoeff n (yPowers m) σ (f a) ∈ part rep {i} {a} := by
  have hr : ∀ j ∈ ({i} : Finset (Fin m)), rep j ∉ ({i} : Finset (Fin m)) := by simp [hi.symm]
  obtain ⟨p,hp⟩ := glue_extract rep {i} hr hf (yPowers m) σ
  have hw := read_smul rep {i} hr h hp
  rw [map_mul,map_mul,cut_dx,cut_delta_y rep i n hi,zero_mul] at hw
  exact hp.zero hr ((mul_eq_zero.mp hw).resolve_left (dx_ne rep n hi))


lemma read_x_zero (i : Fin m) (hi : i ≠ rep i)
    (hf : Matches (twist m (∅ : Finset (Fin n))) (diffs n rep {i}) f)
    (h : Records rep {i} (dx n rep i • f) F) (σ : Orderings m) :
    readCoeff n (powers m) σ (f (yindex n m)) ∈ part rep {i} (ys n m) := by
  have hy := read_y_zero rep i hi hf h σ (yindex n m)
  have hw := part_mul rep {i} (ratioX (yindex n m)).property hy
  rw [ratioX_val,ratio,index_y,readCoeff_apply,← mul_assoc,
    div_mul_cancel₀ _ (mt embed_zero.mp (yPowers_ne n m))] at hw
  exact hw

theorem single_test (i : Fin m) (hi : i ≠ rep i)
    (hf : Matches (twist m (∅ : Finset (Fin n))) (diffs n rep {i}) f)
    (h : Records rep {i} (dx n rep i • f) F) (σ : Orderings m) :
    closeBoth rep {i} n (F σ) = 0 := by
  have hr : ∀ j ∈ ({i} : Finset (Fin m)), rep j ∉ ({i} : Finset (Fin m)) := by simp [hi.symm]
  obtain ⟨p,hp⟩ := glue_extract rep {i} hr hf (powers m) σ
  have hz : closeBoth rep {i} n p = 0 := by
    apply part_y rep {i} _ hr
    simpa only [sub_sub_cancel] using
      sub_mem (read_x_zero rep i hi hf h σ) (hp (yindex n m))
  obtain ⟨q,hq,hn⟩ := simple_x rep i n hi
  have he := read_smul rep {i} hr h hp
  rw [hq,mul_assoc,map_mul,map_mul,cut_dx] at he
  have ht := congrArg (closeX rep {i} n) (mul_left_cancel₀ (dx_ne rep n hi) he)
  rw [cut_both,cut_both,hz,map_mul] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left hn


end IsoComm.V19.Hilb.Curve
