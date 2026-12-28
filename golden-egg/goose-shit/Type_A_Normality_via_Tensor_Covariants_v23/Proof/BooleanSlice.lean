import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank of the inclusion matrix between two slices of a finite Boolean lattice

For k ≤ m ≤ N−k, the map from functions on m-sets to functions on k-sets
that sums over supersets is surjective. The proof constructs its range
using only deletion of a point and taking differences of indicators.
-/

noncomputable section
namespace IsoComm.BooleanSlice

universe u

abbrev Slice (τ : Type u) (k : ℕ) := {S : Finset τ // S.card = k}

variable (τ : Type u) [Fintype τ] [DecidableEq τ]

/-- The inclusion matrix between the m-slice and the k-slice. -/
def incidence (m k : ℕ) : (Slice τ m → ℂ) →ₗ[ℂ] (Slice τ k → ℂ) where
  toFun F S := ∑ U : Slice τ m, if S.val ⊆ U.val then F U else 0
  map_add' F G := by
    funext S
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun U _ => by split <;> simp
  map_smul' c F := by
    funext S
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun U _ => by split <;> simp

variable {τ} {m k : ℕ}

theorem incidence_apply (F : Slice τ m → ℂ) (S : Slice τ k) :
    incidence τ m k F S = ∑ U : Slice τ m, if S.val ⊆ U.val then F U else 0 := rfl

/-- Characteristic function of the k-sets contained in K. -/
def below (k : ℕ) (K : Finset τ) (S : Slice τ k) : ℂ := if S.val ⊆ K then 1 else 0

lemma below_of_card_eq (K : Finset τ) (hK : K.card = m) :
    below k K ∈ LinearMap.range (incidence τ m k) := by
  let U : Slice τ m := ⟨K,hK⟩
  refine ⟨Pi.single U 1,?_⟩
  funext S
  rw [incidence_apply,Finset.sum_eq_single U]
  · rw [Pi.single_eq_same]; rfl
  · intro V _ hV; simp [Pi.single_eq_of_ne hV]
  · simp

omit [Fintype τ] in
/-- For each S⊆K there are exactly |K|−k deletions leaving S intact. -/
lemma sum_deletions (k : ℕ) (K : Finset τ) :
    (∑ a ∈ K, below k (K.erase a)) = ((K.card - k : ℕ) : ℂ) • below k K := by
  funext S
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hs : S.val ⊆ K
  · simp only [below,Finset.subset_erase,hs,true_and,ite_true,mul_one]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
      show K.filter (fun a => a ∉ S.val) = K \ S.val by ext; simp,
      Finset.card_sdiff_of_subset hs,S.property]
  · simp [below,Finset.subset_erase,hs]

lemma below_mem_range (hk : k ≤ m) (K : Finset τ) (hK : m ≤ K.card) :
    below k K ∈ LinearMap.range (incidence τ m k) := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    rcases eq_or_lt_of_le hK with h|h
    · exact below_of_card_eq _ h.symm
    let M := LinearMap.range (incidence τ m k)
    have hs : (∑ a ∈ K, below k (K.erase a)) ∈ M := by
      refine M.sum_mem fun a ha => ih _ (Finset.erase_ssubset ha) ?_
      rw [Finset.card_erase_of_mem ha]
      omega
    rw [sum_deletions] at hs
    have hn : ((K.card-k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hh := M.smul_mem (((K.card-k : ℕ) : ℂ)⁻¹) hs
    rwa [inv_smul_smul₀ hn] at hh

def interval (k : ℕ) (L K : Finset τ) (S : Slice τ k) : ℂ :=
  if L ⊆ S.val ∧ S.val ⊆ K then 1 else 0

omit [Fintype τ] in
lemma interval_insert (k : ℕ) (a : τ) (L K : Finset τ) :
    interval k (insert a L) K = interval k L K - interval k L (K.erase a) := by
  funext S
  by_cases ha : a ∈ S.val <;>
    simp [interval, Finset.insert_subset_iff,Finset.subset_erase,ha]

/-- Each lower-end constraint costs one available deletion. -/
lemma interval_mem_range (hk : k ≤ m) (L K : Finset τ) (hK : m + L.card ≤ K.card) :
    interval k L K ∈ LinearMap.range (incidence τ m k) := by
  induction L using Finset.induction_on generalizing K with
  | empty =>
    rw [show interval k (∅ : Finset τ) K = below k K by funext S; simp [interval,below]]
    exact below_mem_range hk K (by simpa using hK)
  | @insert a L ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hK
    rw [interval_insert]
    refine Submodule.sub_mem _ (ih K (by omega)) (ih (K.erase a) ?_)
    by_cases h : a ∈ K
    · rw [Finset.card_erase_of_mem h];omega
    · rw [Finset.erase_eq_of_notMem h];omega

theorem single_mem_range (hk : k ≤ m) (hn : m+k ≤ Fintype.card τ) (T : Slice τ k) :
    Pi.single T (1 : ℂ) ∈ LinearMap.range (incidence τ m k) := by
  have he : interval k T.val Finset.univ = Pi.single T (1 : ℂ) := by
    funext S
    have hs : T.val ⊆ S.val ↔ S = T := by
      constructor
      · intro h;exact Subtype.ext (Finset.eq_of_subset_of_card_le h
          (by rw [S.property,T.property])).symm
      · rintro rfl; exact Finset.Subset.refl _
    simp [interval,hs,Pi.single_apply]
  rw [← he]
  exact interval_mem_range hk _ _ (by rw [T.property,Finset.card_univ];exact hn)

theorem incidence_surjective_of_le (hk : k ≤ m) (hn : m+k ≤ Fintype.card τ) :
    Function.Surjective (incidence τ m k) := by
  intro F
  let M := LinearMap.range (incidence τ m k)
  change F ∈ M
  have he : F = ∑ T : Slice τ k, F T • Pi.single T (1 : ℂ) := by
    funext S; simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact M.sum_mem fun T _ => M.smul_mem _ (single_mem_range hk hn T)

theorem incidence_surjective (hn : Fintype.card τ = 2*m) (hk : k ≤ m) :
    Function.Surjective (incidence τ m k) :=
  incidence_surjective_of_le hk (by omega)

theorem finrank_ker_incidence (hn : Fintype.card τ = 2*m) (hk : k ≤ m) :
    Module.finrank ℂ (LinearMap.ker (incidence τ m k)) =
      (2*m).choose m - (2*m).choose k := by
  have he := (incidence τ m k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (incidence_surjective hn hk),finrank_top,
    Module.finrank_pi,Module.finrank_pi] at he
  simp only [Slice,Fintype.card_finset_len,hn] at he
  exact Nat.eq_sub_of_add_eq' he

end IsoComm.BooleanSlice
