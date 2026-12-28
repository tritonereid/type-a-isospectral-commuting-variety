import Proof.StairWF
import Proof.GeneratedPair
import Proof.PivotProd
import Proof.WalkPivot

/-!
# Elimination in the polarized order

A generator with the smallest possible leading factor at each path
implies generation by well-founded descent. The argument also applies
to any initial segment.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ}
abbrev Y (n : ℕ) := MvPolynomial (Fin n) ℂ

theorem all_factors (x : Fin n → ℕ) (c : Fin m → Fin n) {P : Y n}
    (hd : ∀ i j, i < j → (X i - X j) ^ cost x c i j ∣ P) :
    factor (blockers x c) c ∣ P := by
  rw [factor_blockers]
  refine Finset.prod_dvd_of_isRelPrime ?_ fun i _ =>
    Finset.prod_dvd_of_isRelPrime ?_ (fun j hj => hd i j (Finset.mem_filter.mp hj).2)
  · intro i _ k _ hik
    refine IsRelPrime.prod_left fun j hj => IsRelPrime.prod_right fun l hl => ?_
    have hij := (Finset.mem_filter.mp hj).2
    have hkl := (Finset.mem_filter.mp hl).2
    exact (relPrime_yDiff hij.ne' hkl.ne' (by grind) (by grind)).pow
  · intro j hj l hl hjl
    have hij := (Finset.mem_filter.mp hj).2
    have hil := (Finset.mem_filter.mp hl).2
    exact (relPrime_yDiff hij.ne' hil.ne' (by grind) (by grind)).pow

lemma y_zero (Q : Y n) : Generated (r := m) 0 (rename yVar Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [rename_C]; exact Generated.const _
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul_X _ i ha => rw [map_mul,rename_X]; exact ha.y _

lemma poly_extend {S T : Finset (Idx n m)} (h : S ⊆ T) (F : Idx n m → Y n) :
    poly T (fun z => if z ∈ S then F z else 0) = poly S F := by
  unfold poly
  simp only [apply_ite (rename yVar),map_zero,ite_mul,zero_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h]

lemma poly_scale (S : Finset (Idx n m)) (F : Idx n m → Y n) (p : Y n) :
    poly S (fun z => F z * p) = poly S F * rename yVar p := by
  rw [poly,poly,Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by rw [map_mul,mul_right_comm]

lemma poly_diff (S T : Finset (Idx n m)) (F G : Idx n m → Y n) {a : Idx n m}
    (ha : a ∈ S) (hb : a ∈ T) (he : F a = G a) :
    ∃ H, poly S F - poly T G = poly ((S ∪ T).erase a) H := by
  let H := fun z => (if z ∈ S then F z else 0) - (if z ∈ T then G z else 0)
  refine ⟨H,?_⟩
  rw [← poly_extend (show S ⊆ S ∪ T from Finset.subset_union_left) F,
    ← poly_extend (show T ⊆ S ∪ T from Finset.subset_union_right) G]
  have he' : H a = 0 := by simp [H,ha,hb,he]
  calc
    _ = poly (S ∪ T) H := by simp only [poly,H,map_sub,sub_mul,Finset.sum_sub_distrib]
    _ = _ := by
      unfold poly
      rw [← Finset.add_sum_erase _ _ (Finset.mem_union_left T ha),he',map_zero,zero_mul,zero_add]

theorem eliminate {B : Idx n m → Prop}
    (hb : ∀ a z, B a → Lower z a → B z)
    (hr : ∀ a, B a → (∀ i, degree a.2 i = d) → Realize d a)
    {S : Finset (Idx n m)} {F : Idx n m → Y n} (hp : PairDivisible d (poly S F))
    (hs : ∀ z ∈ S, ∀ i, degree z.2 i = d) (hu : ∀ z ∈ S, B z) : Generated d (poly S F) := by
  suffices main : ∀ a : Idx n m, ∀ S F, PairDivisible d (poly S F) →
      (∀ z ∈ S, ∀ i, degree z.2 i = d) → B a → a ∈ S → (∀ z ∈ S, z ≠ a → Lower z a) →
      Generated d (poly S F) by
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,poly,Finset.sum_empty]; exact .zero _
    obtain ⟨a,ha,hl⟩ := largest h
    exact main a S F hp hs (hu a ha) ha hl
  intro a
  induction a using (lower_wf n m).induction with
  | h a ih =>
    intro S F hp hs hba ha hl
    obtain ⟨T,G,hT,hg,hlt,he,hm⟩ := hr a hba (hs a ha)
    obtain ⟨p,hp'⟩ := all_factors a.1 a.2 (P := F a)
      (fun _ _ hij => leading_dvd hp hs ha hl hij)
    rw [← he] at hp'
    obtain ⟨H,hH⟩ := poly_diff S T F (fun z => G z * p) ha hT hp'
    rw [poly_scale] at hH
    have hmul := hm.mul (y_zero p)
    have hpair : PairDivisible d (poly ((S ∪ T).erase a) H) := by
      rw [← hH]
      intro i j hij g x y c u v
      unfold pairPolynomial
      rw [map_sub]
      exact dvd_sub (hp i j hij g x y c u v) (hmul.pair i j hij g x y c u v)
    have hrest : Generated d (poly ((S ∪ T).erase a) H) := by
      rcases ((S ∪ T).erase a).eq_empty_or_nonempty with h|h
      · rw [h,poly,Finset.sum_empty]; exact .zero _
      obtain ⟨b,hb',hlb⟩ := largest h
      obtain ⟨hne,hbST⟩ := Finset.mem_erase.mp hb'
      have hlt' : Lower b a := (Finset.mem_union.mp hbST).elim
        (fun h => hl b h hne) (fun h => hlt b h hne)
      refine ih b hlt' _ _ hpair ?_ (hb _ _ hba hlt') hb' hlb
      exact fun z hz => (Finset.mem_union.mp (Finset.mem_erase.mp hz).2).elim
        (fun h => hs z h) (fun h => hg z h)
    rw [← hH] at hrest
    simpa only [Nat.add_zero,sub_add_cancel] using hrest.add hmul

end IsoComm.Chart.Stair
