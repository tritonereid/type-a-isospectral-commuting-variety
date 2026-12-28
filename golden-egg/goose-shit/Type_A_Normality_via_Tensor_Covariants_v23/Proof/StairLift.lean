import Proof.StairSlice
import Proof.StairThreshold

/-!
# Realizing the signed stabilizer average at the highest level

Averaging replaces the left variables of a decoration by level-symmetric
polynomials. On the entire leading level these can be expressed
in the step variables alone. This gives full signed symmetry globally.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial Equiv

variable {n m d : ℕ} {x : Fin n → ℕ} {P Q : PolyR n m}

def Band (d : ℕ) (x : Fin n → ℕ) (P : PolyR n m) : Prop :=
  ∃ (S : Finset (Idx n m)) (F : Idx n m → Y n), P = poly S F ∧
    ∀ z ∈ S, (∀ i, degree z.2 i = d) ∧ (z.1 = x ∨ Before z.1 x)

lemma Band.zero (d : ℕ) (x : Fin n → ℕ) : Band (m:=m) d x 0 :=
  ⟨∅,0,by simp [poly],by simp⟩

lemma Band.add (h : Band d x P) (k : Band d x Q) : Band d x (P+Q) := by
  obtain ⟨S,F,rfl,hS⟩ := h
  obtain ⟨T,G,rfl,hT⟩ := k
  let H := fun z => (if z ∈ S then F z else 0) + (if z ∈ T then G z else 0)
  refine ⟨S ∪ T,H,?_,fun z hz => (Finset.mem_union.mp hz).elim (hS z) (hT z)⟩
  rw [← poly_extend (show S ⊆ S ∪ T from Finset.subset_union_left) F,
    ← poly_extend (show T ⊆ S ∪ T from Finset.subset_union_right) G]
  simp only [poly,H,map_add,add_mul,Finset.sum_add_distrib]

lemma Band.smul (h : Band d x P) (a : ℂ) : Band d x (a • P) := by
  obtain ⟨S,F,rfl,hS⟩ := h
  refine ⟨S,fun z => a • F z,?_,hS⟩
  simp only [poly,map_smul,Finset.smul_sum,smul_mul_assoc]

lemma Band.sub (h : Band d x P) (k : Band d x Q) : Band d x (P-Q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

lemma Band.trim (h : Band d x P) : ∃ (S : Finset (Idx n m)) (F : Idx n m → Y n),
    P = poly S F ∧ (∀ z ∈ S, ∀ i, degree z.2 i = d) ∧
      (∀ z ∈ S, z.1 = x ∨ Before z.1 x) ∧ ∀ z ∈ S, slice z P ≠ 0 := by
  classical
  obtain ⟨S,F,rfl,hS⟩ := h
  let T := S.filter (fun z => F z ≠ 0)
  have hT (z) (hz : z ∈ T) := Finset.mem_filter.mp hz
  refine ⟨T,F,?_,fun z hz => (hS z (hT z hz).1).1,fun z hz => (hS z (hT z hz).1).2,?_⟩
  · symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro z hz hn
    have he : F z = 0 := by_contra fun he => hn (Finset.mem_filter.mpr ⟨hz,he⟩)
    simp [he]
  · intro z hz
    rw [slice_poly,ite_eq_left (hT z hz).1]
    exact (hT z hz).2

def Lift (d : ℕ) (x : Fin n → ℕ) (P : PolyR n m) : Prop :=
  ∃ Q : PolyR n m, Band d x Q ∧ Generated d Q ∧ Skew d Q ∧
    ∀ g, slice (x,g) Q = slice (x,g) (twistSum d x P)

lemma Lift.vanish (h : ∀ g, slice (x,g) (twistSum d x P) = 0) : Lift d x P :=
  ⟨0,Band.zero _ _,Generated.zero _,by intro τ; simp,fun g => (slice_zero _).trans (h g).symm⟩

lemma Lift.add (h : Lift d x P) (k : Lift d x Q) : Lift d x (P+Q) := by
  obtain ⟨A,hA,hgA,ha,heA⟩ := h
  obtain ⟨B,hB,hgB,hb,heB⟩ := k
  refine ⟨A+B,hA.add hB,hgA.add hgB,ha.add hb,fun g => ?_⟩
  have he : twistSum d x (P+Q) = twistSum d x P + twistSum d x Q := by
    simp only [twistSum,map_add,mul_add,Finset.sum_add_distrib]
  rw [he,slice_add,slice_add,heA,heB]


variable {c : Fin m → Fin n} {e : Fin d × Fin n ≃ Fin m}

lemma pack_band (hd : 0 < d) (hc : ∀ i, degree c i = d) (hx : Monotone x)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (H : Both n m) : Band d x (pack e (weight d x c) H) := by
  classical
  let k := weight d x c
  let I : Assign n d → Idx n m := fun σ => (height e k σ, color e σ)
  let J (σ : Assign n d) := C (sign σ) * rename (Sum.elim id (color e σ)) H
  have hi : Function.Injective I := fun _ _ h => color_injective e (congrArg Prod.snd h)
  have ht := weight_total x hd hc (fun l i => (he l i).1)
  refine ⟨Finset.univ.image I,Function.extend I J 0,?_,?_⟩
  · rw [poly,Finset.sum_image hi.injOn]
    exact Finset.sum_congr rfl fun σ _ => by rw [hi.extend_apply]
  · intro z hz
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨degree_color e σ,?_⟩
    by_cases hh : ∀ l j, k (e (l,(σ l).symm j)) = k (e (l,j))
    · left
      change height e k σ = x
      refine Eq.trans ?_ ht
      funext j
      unfold height
      exact Finset.sum_congr rfl fun l _ => hh l j
    · right
      have hb := before_of_monotone (e:=e) k (fun l _ _ h => weight_mono hc he l (hx h)) σ hh
      change height e k 1 = x at ht
      rw [ht] at hb
      exact hb

theorem lift_pack (hd : 0 < d) (hc : ∀ i, degree c i = d) (hx : Monotone x)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (H : Both n m) : Lift d x (pack e (weight d x c) H) := by
  obtain ⟨Q,hQ⟩ := power_subst hd hc hx he (Power.total x H) (total_invariant x H)
  refine ⟨pack e (weight d x c) (rename Sum.inr Q),pack_band hd hc hx he _,
    pack_generated ..,skew_pack _ _ _,fun g => ?_⟩
  rw [twistSum_pack]
  refine slice_pack_ext _ _ _ _ _ ?_ g
  intro σ hσ
  rw [rename_rename]
  exact hQ σ hσ

end IsoComm.Chart.Stair
