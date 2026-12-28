import Proof.RowSeparate

/-!
# Independent shifts of chosen spectral variables

A module stable under translation in each variable in a set has that set
as a weakly regular sequence, in arbitrary order.
-/

noncomputable section
namespace IsoComm.Chart.Row.Independent

open MvPolynomial RingTheory.Sequence
open Translation
open scoped Pointwise

variable {n r : ℕ}

abbrev Index (n : ℕ) := Fin n ⊕ Fin n
def label : Index n → Fin n := Sum.elim id id

abbrev Vector (n : ℕ) := Index n → ℂ
def Supported (S : Finset (Fin n)) (z : Vector n) := ∀ i, label i ∉ S → z i = 0

def shiftCoeff (z : Vector n) : Coeff n →ₐ[ℂ] Coeff n := aeval (fun i => X i + C (z i))
def shiftVar (z : Vector n) : VarsR n r → PolyR n r
  | .inl p => X (.inl p)
  | .inr i => X (.inr i) + C (z i)
def shift (z : Vector n) : PolyR n r →ₐ[ℂ] PolyR n r := aeval (shiftVar z)

@[simp] lemma shift_v (z : Vector n) (i : Fin r) (j : Fin n) :
    shift z (v i j) = v i j := aeval_X _ _

@[simp] lemma shift_eigen (z : Vector n) (i : Index n) :
    shift (r := r) z (X (.inr i)) = X (.inr i) + C (z i) := aeval_X _ _

@[simp] lemma shift_C (z : Vector n) (c : ℂ) : shift (r := r) z (C c) = C c :=
  (shift z).commutes c

@[simp] lemma shift_coeff (z : Vector n) (c : Coeff n) :
    shift z (includeCoeff r c) = includeCoeff r (shiftCoeff z c) := by
  have he : (shift z).comp (includeCoeff r) = (includeCoeff r).comp (shiftCoeff z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [includeCoeff,shiftCoeff]
  exact DFunLike.congr_fun he c

lemma shift_smul (z : Vector n) (c : Coeff n) (P : PolyR n r) :
    shift z (c • P) = shiftCoeff z c • shift z P := by
  rw [smul_eq,smul_eq,map_mul,shift_coeff]

@[simp] lemma shift_zero (P : PolyR n r) : shift 0 P = P := by
  have he : shift (n := n) (r := r) 0 = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|t)
    · exact shift_v _ _ _
    · simp
  exact DFunLike.congr_fun he P

lemma shift_add (z w : Vector n) (P : PolyR n r) : shift z (shift w P) = shift (z+w) P := by
  have he : (shift (r := r) z).comp (shift w) = shift (z+w) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨i,j⟩|t)
    · change shift z (shift w (v i j)) = shift _ (v i j)
      simp
    · simp [add_assoc]
  exact DFunLike.congr_fun he P

lemma shift_single_sum (i : Index n) (P : PolyR n r) :
    ∃ S : Finset ℕ, P =
      ∑ k ∈ S, ((basis S k).eval₂ C 0 : Coeff n) • shift (Pi.single i (node k)) P := by
  let D : VarsR n r → PolyR n r := fun s => if s = .inr i then 1 else 0
  let F := ray X D P
  have he (c : ℂ) : F.eval (C c) = shift (Pi.single i c) P := by
    unfold F
    rw [eval_ray]
    have h : aeval (R := ℂ) (fun s => X s + C c * D s) = shift (Pi.single i c) := by
      apply MvPolynomial.algHom_ext
      rintro (⟨k,j⟩|t)
      · simp [D,shift,shiftVar]
      · by_cases h : t = i <;> simp [D,h]
    rw [h]
  obtain ⟨S,hS⟩ := interpolate F
  refine ⟨S,?_⟩
  have hz := he 0
  simp at hz
  have h := hS 0
  simp only [map_zero,hz,he] at h
  exact h

variable {S : Finset (Fin n)} {M : Submodule (Coeff n) (PolyR n r)}

def Stable (M : Submodule (Coeff n) (PolyR n r)) (S : Finset (Fin n)) : Prop :=
  ∀ z, Supported S z → ∀ P ∈ M, shift z P ∈ M

lemma single_supported {i : Index n} (hi : label i ∈ S) (c : ℂ) :
    Supported S (Pi.single i c) := by
  intro j hj
  exact Pi.single_eq_of_ne (show j ≠ i from fun he => hj (he.symm ▸ hi)) _

namespace Stable

variable (h : Stable M S) {i : Index n} (hi : label i ∈ S)

def move (c : ℂ) (P : M) : M :=
  ⟨shift (Pi.single i c) P.val,h _ (single_supported hi c) _ P.property⟩

lemma move_on (c : ℂ) (P : M) : h.move hi c ((X i : Coeff n) • P) = (X i + C c) • h.move hi c P := by
  apply Subtype.ext
  change shift _ ((X i : Coeff n) • P.val) = (_ : Coeff n) • shift _ P.val
  rw [shift_smul,shiftCoeff,aeval_X,Pi.single_eq_same]

lemma move_off (c : ℂ) (P : M) {j : Index n} (hj : j ≠ i) :
    h.move hi c ((X j : Coeff n) • P) = (X j : Coeff n) • h.move hi c P := by
  apply Subtype.ext
  change shift _ ((X j : Coeff n) • P.val) = (_ : Coeff n) • shift _ P.val
  rw [shift_smul,shiftCoeff,aeval_X,Pi.single_eq_of_ne hj,map_zero,add_zero]

lemma move_ideal (c : ℂ) (L : List (Index n)) (hL : i ∉ L) (P : M)
    (hp : P ∈ (Ideal.ofList (L.map (X (R := ℂ))) • ⊤ : Submodule (Coeff n) M)) :
    h.move hi c P ∈ (Ideal.ofList (L.map (X (R := ℂ))) • ⊤ : Submodule (Coeff n) M) := by
  induction L generalizing P with
  | nil =>
    simp only [List.map_nil,Ideal.ofList_nil,Submodule.bot_smul,Submodule.mem_bot] at hp ⊢
    rw [hp]; exact Subtype.ext (map_zero _)
  | cons j L ih =>
    rw [List.mem_cons,not_or] at hL
    rw [List.map_cons,Ideal.ofList_cons_smul,Submodule.mem_sup] at hp ⊢
    obtain ⟨A,hA,B,hB,rfl⟩ := hp
    obtain ⟨U,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hA
    have he (V W : M) : h.move hi c (V + W) = h.move hi c V + h.move hi c W :=
      Subtype.ext (map_add _ _ _)
    rw [he,h.move_off hi c _ (Ne.symm hL.1)]
    exact ⟨_,Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top,_,ih hL.2 B hB,rfl⟩

include h hi in
lemma regular_mod (L : List (Index n)) (hL : i ∉ L) :
    IsSMulRegular (M ⧸ (Ideal.ofList (L.map (X (R := ℂ))) • ⊤ : Submodule (Coeff n) M))
      (X i : Coeff n) := by
  let N : Submodule (Coeff n) M := Ideal.ofList (L.map (X (R := ℂ))) • ⊤
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro P hP
  obtain ⟨T,hT⟩ := shift_single_sum i P.val
  have he : P = ∑ k ∈ T, ((basis T k).eval₂ C 0 : Coeff n) • h.move hi (node k) P := by
    apply Subtype.ext
    simp only [Submodule.coe_sum,SetLike.val_smul]; exact hT
  have he' := congrArg N.mkQ he
  rw [map_sum] at he'
  have hx : (X i : Coeff n) • N.mkQ P = 0 := by
    rw [← map_smul,Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hP
  change P ∈ N
  rw [← Submodule.Quotient.mk_eq_zero]
  refine separated (X i) (N.mkQ P) hx T _ he' (fun k => ?_)
  rw [← map_smul, smul_comm, ← h.move_on hi]
  apply (Submodule.Quotient.mk_eq_zero N).mpr
  exact N.smul_mem _ (h.move_ideal hi _ _ hL _ hP)

include h in
theorem regular (L : List (Index n)) (hL : L.Nodup) (hm : ∀ i ∈ L, label i ∈ S) :
    IsWeaklyRegular M (L.map (X (R := ℂ))) := by
  constructor
  intro k hk
  have hk' : k < L.length := by simpa using hk
  rw [List.getElem_map, ← List.map_take]
  apply h.regular_mod (hm _ (List.getElem_mem hk'))
  intro ho
  obtain ⟨j,hj,he⟩ := List.mem_take_iff_getElem.mp ho
  have := hL.getElem_inj_iff.mp he
  omega

end Stable
end IsoComm.Chart.Row.Independent
