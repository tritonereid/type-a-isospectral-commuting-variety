import Proof.RowTrim

/-!
# A shift-stable module containing the last projected term

Choose a common factor D vanishing on crossings between active and
inactive labels. The module of polynomials landing in the target after
all active translations and multiplication by D is itself invariant under
the translations. This supplies all twice as many regular coordinates.
-/

noncomputable section
namespace IsoComm.Chart.Row.Independent

open MvPolynomial Acyclic

variable {n r q : ℕ} {S : Finset (Fin n)} {P : PolyR n r} {u : Fin q → Fin r}
  {H : Contraction n}

def envelope (S : Finset (Fin n)) (D : Coeff n) (M : Submodule (Coeff n) (PolyR n r)) :
    Submodule (Coeff n) (PolyR n r) where
  carrier := {P | ∀ z, Supported S z → D • shift z P ∈ M}
  zero_mem' := by intro z _;rw [map_zero,smul_zero];exact M.zero_mem
  add_mem' := by
    intro P Q hP hQ z hz
    rw [map_add,smul_add]; exact M.add_mem (hP _ hz) (hQ _ hz)
  smul_mem' := by
    intro c P hP z hz
    rw [shift_smul,smul_comm D]; exact M.smul_mem _ (hP _ hz)

lemma envelope_stable (S : Finset (Fin n)) (D : Coeff n)
    (M : Submodule (Coeff n) (PolyR n r)) :
    Stable (envelope S D M) S := by
  intro z hz P hP w hw
  rw [shift_add]
  apply hP
  intro i hi
  rw [Pi.add_apply,hw _ hi,hz _ hi,zero_add]

lemma envelope_clear (S : Finset (Fin n)) (D : Coeff n)
    (M : Submodule (Coeff n) (PolyR n r)) (P : PolyR n r) (hp : P ∈ envelope S D M) :
    D • P ∈ M := by
  have h := hp 0 (fun _ _ => rfl)
  rwa [shift_zero] at h

lemma envelope_depth (p : Ideal (Coeff n)) [p.IsPrime] (D : Coeff n)
    (M : Submodule (Coeff n) (PolyR n r)) :
    ((countOrigins p + countOrigins p : ℕ) : ℕ∞) ≤ localDepth p (envelope (origins p) D M) := by
  let T := (origins p).disjSum (origins p)
  have hmem (i : Index n) (hi : i ∈ T.toList) : label i ∈ origins p := by
    rcases i with i|i
    · exact Finset.inl_mem_disjSum.mp (Finset.mem_toList.mp hi)
    · exact Finset.inr_mem_disjSum.mp (Finset.mem_toList.mp hi)
  have hr := (envelope_stable (origins p) D M).regular T.toList (Finset.nodup_toList _) hmem
  have hm : ∀ x ∈ T.toList.map (X (R := ℂ)), x ∈ p := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have h := mem_origins.mp (hmem _ hi)
    cases i with
    | inl i => exact h.1
    | inr i => exact h.2
  simpa only [List.length_map,Finset.length_toList,T,Finset.card_disjSum,countOrigins] using
    localDepth_of_regular p _ hm hr

lemma shifted_form (h : H.Separates S) (hI : Interpolation n r 1)
    (hp : Form 1 u P) (hS : S.card = q) (he : subst (trim u S) P = P)
    (z : Vector n) (hz : Supported S z) : Form 1 u (H.D • shift z P) := by
  have hm := (hp.multi.shift z).smul H.D
  refine ⟨?_,hm.linear,hm.alt⟩
  have hw : IsWeightedHomogeneous (columnWeight n r) (H.D • shift z P) (fun _ => 1) := by
    rw [smul_eq]
    have h0 : IsWeightedHomogeneous (columnWeight n r) (includeCoeff r H.D) 0 :=
      (coeff_generated H.D).weight
    simpa only [zero_add] using h0.mul (shift_weight z hp.generated.weight)
  apply hI _ hw
  rw [Word.pair_iff_collapse hw]
  intro i j hij
  rw [smul_eq,map_mul]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · have hfix : subst (trim u S) (shift z P) = shift z P := by
        rw [trim_shift,he]
      rw [(hp.multi.shift z).collapse_rename hS hfix hi hj hij,mul_zero]
    · rw [h.collapse hij (Or.inl ⟨hi,hj⟩),zero_mul]
  · by_cases hj : j ∈ S
    · rw [h.collapse hij (Or.inr ⟨hj,hi⟩),zero_mul]
    · rw [collapse_shift hz hi hj, (Word.pair_iff_collapse hp.generated.weight).mp
        hp.generated.pair i j hij,map_zero,mul_zero]

end IsoComm.Chart.Row.Independent
