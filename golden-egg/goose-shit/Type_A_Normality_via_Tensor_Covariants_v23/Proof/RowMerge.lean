import Proof.RowSaturation

/-!
# The zeroth row quotient embeds by merging the two colours

The kernel of substitution A = y·g, B = x·g is the image of the
Koszul relation. Over the open sets where one linear coordinate is
invertible in every column this follows from the projection. Saturation
then removes the denominators.
-/

noncomputable section
namespace IsoComm.Chart.Row

open MvPolynomial Acyclic

variable {n r d : ℕ}

def merged (t : Fin r) : Rows n (r+1) r := fun i j => mergeVar t (.inl (i,j))

@[simp] lemma merged_last (t : Fin r) (j : Fin n) :
    merged t (Fin.last r) j = v t j * x j := by simp [merged,mergeVar,v,x]

@[simp] lemma merged_cast (t i : Fin r) (j : Fin n) :
    merged t i.castSucc j = if i = t then v t j * y j else v i j := by
  simp [merged,mergeVar,v,y]

@[simp] lemma merge_v_last (t : Fin r) (j : Fin n) :
    merge t (v (Fin.last r) j) = v t j * x j :=
  (merge_X _ _).trans (merged_last _ _)

@[simp] lemma merge_v_cast (t i : Fin r) (j : Fin n) :
    merge t (v i.castSucc j) = if i = t then v t j * y j else v i j :=
  (merge_X _ _).trans (merged_cast _ _ _)

lemma merge_eq (t : Fin r) : merge (n := n) t = subst (merged t) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i,j⟩|z)
  · exact (merge_X _ _).trans (subst_v (merged t) i j).symm
  · exact (merge_X _ _).trans (subst_eig _ _).symm

@[simp] lemma merge_coeff (t : Fin r) (c : Coeff n) :
    merge t (includeCoeff (r+1) c) = includeCoeff r c := by
  rw [merge_eq,subst_coeff]

lemma merge_smul (t : Fin r) (c : Coeff n) (P : PolyR n (r+1)) :
    merge t (c • P) = c • merge t P := by rw [smul_eq,smul_eq,map_mul,merge_coeff]

/-- The two distinguished rows become y and x times the original row. -/
def splitSystem (n d : ℕ) (t : Fin r) : System n (r+1) :=
  products n d t.castSucc (Fin.last r)

def mergeMap (n d : ℕ) (t : Fin r) : (splitSystem n d t).K 0 →ₗ[Coeff n] PolyR n r where
  toFun P := merge t P.val
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := merge_smul _ _ _

lemma mergeMap_based (t : Fin r) (P : (splitSystem n 1 t).K 0) :
    Based {t} (mergeMap n 1 t P) := by
  have hp : Generated 1 P.val := P.property.1
  have h : Based (Fin.castSucc '' (∅ : Set (Fin r))) P.val := by
    rw [Set.image_empty]
    exact based_empty_iff.mpr hp
  simpa using! h.merge t

lemma merge_relation (t : Fin r) (P : PolyR n (r+2)) :
    merge t (subst (relation t.castSucc (Fin.last r)) P) =
    merge t (subst (relation t.castSucc (Fin.last r))
      (subst (double (Fin.last (r+1))) P)) := by
  let f := (merge (n := n) t).comp (subst (relation t.castSucc (Fin.last r)))
  have he : f.comp (subst (double (Fin.last (r+1)))) = f := by
    apply MvPolynomial.algHom_ext
    rintro (⟨k,j⟩|z)
    · change f (subst (double (Fin.last (r+1))) (v k j)) = f (v k j)
      cases k using Fin.lastCases with
      | last =>
        simp [double,f,x,y,mergeVar,map_ofNat]
        ring
      | cast k => simp [double,Fin.castSucc_ne_last]
    · rw [AlgHom.comp_apply,subst_eig]
  exact (DFunLike.congr_fun he P).symm

lemma merge_boundary (t : Fin r) (P : (splitSystem n d t).K 1) :
    mergeMap n d t ((splitSystem n d t).differential 0 P) = 0 := by
  have hp := P.property.2.1 (Fin.last 0)
  rw [Fin.natAdd_last] at hp
  have he := merge_relation t P.val
  rw [hp,map_add,map_add] at he
  simpa using! he.symm

def unmerge (t : Fin r) (c : Coeff n) (W : Fin n → Coeff n) : Rows n r (r+1) :=
  fun i j => if i = t then includeCoeff _ (W j) *
    (v (Fin.last r) j + includeCoeff _ c * v t.castSucc j)
    else includeCoeff _ (denominator c) * v i.castSucc j

lemma endpoint_merge (t : Fin r) (c : Coeff n) {W : Fin n → Coeff n}
    (hw : Multiplier W) (he : ∀ j, line c j * W j = denominator c)
    (P : PolyR n (r+1)) :
    let H : Contraction n := ⟨c,denominator c,W,hw⟩
    subst (H.T 1 (frame (Fin.castSucc_ne_last t) 0)) P = subst (unmerge t c W) (merge t P) := by
  intro H
  rw [merge_eq,← AlgHom.comp_apply,subst_comp]
  congr 2
  funext i j
  have h0 := H.T_base (Fin.castSucc_ne_last t) 0 i j
  change H.T 1 (frame (Fin.castSucc_ne_last t) 0) (i.castAdd 0) j = _
  rw [h0]
  cases i using Fin.lastCases with
  | last =>
    simp [H,merged_last,unmerge,rel,(Fin.castSucc_ne_last t).symm,Fin.castAdd_zero]
    rw [← cofactor_eq _ c he j]
    ring
  | cast i =>
    by_cases hi : i = t
    · subst i
      simp [H,merged_cast,unmerge,rel,Fin.castAdd_zero]
      rw [← cofactor_eq _ c he j]
      ring
    simp [H,merged_cast,unmerge,hi,Fin.castSucc_ne_last,Fin.castAdd_zero]

lemma merge_killed (t : Fin r) (c : Coeff n) (P : (splitSystem n d t).K 0)
    (hz : mergeMap n d t P = 0) :
    denominator c ^ (n*d) • P ∈ LinearMap.range ((splitSystem n d t).differential 0) := by
  obtain ⟨W,hw,he⟩ := inverse_line c
  let H : Contraction n := ⟨c,denominator c,W,hw⟩
  have h : H.Selects ∅ := by
    refine ⟨fun _ hm => False.elim (Finset.notMem_empty _ hm),fun j _ => ?_⟩
    change denominator c - C 1 * (line c j * W j) = 0
    rw [he,map_one,one_mul,sub_self]
  have h0 := H.projection_base h d (Fin.castSucc_ne_last t) P
  have hz' : (H.projection h d (Fin.castSucc_ne_last t)).e 0 P = 0 := by
    apply Subtype.ext
    change subst (H.T 1 (frame (Fin.castSucc_ne_last t) 0)) P.val = 0
    change merge t P.val = 0 at hz
    exact (endpoint_merge t c hw he P.val).trans (by rw [hz,map_zero])
  rw [hz',zero_sub] at h0
  exact (Submodule.neg_mem_iff _).mp h0

/-- Exactness of the row complex augmented by the merged polynomial. -/
theorem merge_exact (hI : ∀ k, Interpolation n k 1) (t : Fin r) :
    Function.Exact ((splitSystem n 1 t).differential 0) (mergeMap n 1 t) := by
  intro P
  constructor
  · intro hz
    let J := (LinearMap.range ((splitSystem n 1 t).differential 0)).colon
      ({P} : Set ((splitSystem n 1 t).K 0))
    have hle : originUnion n ≤ J.radical := by
      apply Ideal.span_le.mpr
      rintro _ ⟨c,rfl⟩
      exact ⟨n*1, Submodule.mem_colon_singleton.mpr (merge_killed t c P hz)⟩
    apply (products_acyclic_one hI (Fin.castSucc_ne_last t)).saturated 0 P
    intro a ha
    obtain ⟨k,hk⟩ := hle ha
    exact ⟨k,Submodule.mem_colon_singleton.mp hk⟩
  · rintro ⟨Q,rfl⟩;exact merge_boundary t Q

end IsoComm.Chart.Row
