import Proof.V19CxContractions

/-!
# A finite homotopy for changing Čech coordinates

Each row of W sums to one and gives an exterior contraction. Recursion
on the least index constructs a homotopy from the identity to the
map obtained by applying one contraction per index. No choice of a
common affine refinement is needed.
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {K M : Type} [Field K] [AddCommGroup M] [Module K M]

abbrev Weights (t : ℕ) (K : Type) := Fin t → Fin t → K

variable (W : Weights t K) {S : Finset (Fin t)} {i : Fin t}

def First (i : Fin t) (S : Finset (Fin t)) : Prop := ∀ j ∈ S, i < j

lemma First.notMem (h : First i S) : i ∉ S := fun hi => (h i hi).ne rfl

lemma First.erase (h : First i S) (j : Fin t) : First i (S.erase j) :=
  fun _ hk => h _ (Finset.mem_of_mem_erase hk)

lemma First.min (h : First i S) (hne : (insert i S).Nonempty) :
    (insert i S).min' hne = i := by
  apply (Finset.min'_eq_iff _ _ _).mpr
  refine ⟨Finset.mem_insert_self _ _,fun j hj => ?_⟩
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact le_rfl
  exact (h _ hj).le

lemma first_induction {P : Finset (Fin t) → Prop} (empty : P ∅)
    (cons : ∀ i S, First i S → P S → P (insert i S)) (S : Finset (Fin t)) : P S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|hne
    · rwa [e]
    let i := S.min' hne
    have hi : i ∈ S := S.min'_mem hne
    have h : First i (S.erase i) := by
      intro j hj
      exact lt_of_le_of_ne (S.min'_le j (Finset.mem_of_mem_erase hj))
        (Finset.mem_erase.mp hj).1.symm
    simpa only [Finset.insert_erase hi] using cons i _ h (ih _ (Finset.erase_ssubset hi))

lemma boundary_insert (K : Type) [Field K] [Module K M] (h : First i S) (F : Rows t M) :
    boundary K F (insert i S) =
      F S - ∑ j ∈ S, sign K S j • F (insert i (S.erase j)) := by
  rw [boundary_formula,Finset.sum_insert h.notMem,Finset.erase_insert h.notMem]
  have hs : sign K (insert i S) i = 1 := by
    have he : S.filter (· < i) = ∅ := by
      exact Finset.filter_eq_empty_iff.mpr (fun j hj => not_lt.mpr (h j hj).le)
    rw [sign_insert_self,sign,he,Finset.card_empty,pow_zero]
  rw [hs,one_smul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [sign_insert_lt K h.notMem (h j hj),Finset.erase_insert_of_ne (h j hj).ne,neg_smul]

def homAux (M : Type) [AddCommGroup M] [Module K M] :
    ℕ → Finset (Fin t) → (Rows t M →ₗ[K] M)
  | 0, _ => 0
  | a+1, S => if h : S.Nonempty then
      ((LinearMap.proj (S) - homAux M a (S.erase (S.min' h))).comp
        (contract M (W (S.min' h)))) else 0

def lastAux (M : Type) [AddCommGroup M] [Module K M] :
    ℕ → Finset (Fin t) → (Rows t M →ₗ[K] M)
  | 0, _ => LinearMap.proj ∅
  | a+1, S => if h : S.Nonempty then
      (lastAux M a (S.erase (S.min' h))).comp (contract M (W (S.min' h))) else 0

def hom : Module.End K (Rows t M) := LinearMap.pi fun S => homAux W M S.card S
def last : Module.End K (Rows t M) := LinearMap.pi fun S => lastAux W M S.card S

@[simp] lemma hom_empty (F : Rows t M) : hom W F ∅ = 0 := rfl
@[simp] lemma last_empty (F : Rows t M) : last W F ∅ = F ∅ := rfl

lemma hom_insert (h : First i S) (F : Rows t M) :
    hom W F (insert i S) = contract M (W i) F (insert i S) - hom W (contract M (W i) F) S := by
  unfold hom
  rw [LinearMap.pi_apply,Finset.card_insert_of_notMem h.notMem,homAux,
    dite_eq_left (Finset.insert_nonempty _ _), h.min,Finset.erase_insert h.notMem]
  rfl

lemma last_insert (h : First i S) (F : Rows t M) :
    last W F (insert i S) = last W (contract M (W i) F) S := by
  unfold last
  rw [LinearMap.pi_apply,Finset.card_insert_of_notMem h.notMem,lastAux,
    dite_eq_left (Finset.insert_nonempty _ _), h.min,Finset.erase_insert h.notMem]
  rfl

lemma boundary_hom_insert (h : First i S) (F : Rows t M) :
    boundary K (hom W F) (insert i S) =
      hom W F S + boundary K (contract M (W i) F) (insert i S) -
      contract M (W i) F S + boundary K (hom W (contract M (W i) F)) S := by
  rw [boundary_insert K h,boundary_insert K h,boundary_formula]
  simp only [hom_insert W (h.erase _),smul_sub,Finset.sum_sub_distrib]
  abel

theorem homotopy (hw : ∀ i, ∑ j, W i j = 1) (F : Rows t M) (S : Finset (Fin t)) :
    boundary K (hom W F) S + hom W (boundary K F) S = F S - last W F S := by
  induction S using first_induction generalizing F with
  | empty => simp [boundary_formula]
  | cons i S hi ih =>
    have hc : contract M (W i) (boundary K F) = F - boundary K (contract M (W i) F) := by
      rw [eq_sub_iff_add_eq,add_comm,boundary_contract (W i) (hw i)]
    rw [boundary_hom_insert W hi,hom_insert W hi,last_insert W hi,hc,map_sub,
      Pi.sub_apply,Pi.sub_apply]
    rw [show last W (contract M (W i) F) S = contract M (W i) F S -
          (boundary K (hom W (contract M (W i) F)) S +
            hom W (boundary K (contract M (W i) F)) S)
        by rw [ih]; abel]
    abel

end IsoComm.V19.Compress
