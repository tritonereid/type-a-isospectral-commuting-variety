import Proof.Split
import Proof.ThroughThree
import Proof.FischerRows

/-!
# Local interpolation along a partition of the labels

At any residue point, separate the labels recursively using one coordinate
at a time. It suffices to know interpolation for the sizes of the individual
coincidence classes. One eigenvalue denominator works for the entire space
of numerators at a fixed degree.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Block

variable {n r d m k s : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]

def OnlySmall (s : ℕ) (z : Bool → Fin n → R) : Prop :=
  ∀ ⦃m : ℕ⦄ (a : Fin m ↪ Fin n), (∀ c i j, z c (a i) = z c (a j)) → m ≤ s

def sub (z : Bool → Fin n → R) (a : Fin m ↪ Fin n) (c : Bool) (i : Fin m) := z c (a i)

omit [CommRing R] [Algebra ℂ R] in
lemma OnlySmall.sub {z : Bool → Fin n → R} (h : OnlySmall s z) (a : Fin m ↪ Fin n) :
    OnlySmall s (Block.sub z a) :=
  fun _ b hb => h (b.trans a) hb

def atZ (z : Bool → Fin n → R) : VarsR n r → R
  | .inl _ => 0
  | .inr (.inl i) => z true i
  | .inr (.inr i) => z false i

omit [Algebra ℂ R] in
lemma atZ_axis (z : Bool → Fin n → R) (c : Bool) (i : Fin n) :
    atZ (r := r) z (axis c i) = z c i := by cases c <;> rfl

lemma atZ_embed (z : Bool → Fin n → R) (a : Fin m ↪ Fin n) (P : PolyR m r) :
    aeval (atZ z) (embed a P) = aeval (atZ (sub z a)) P := by
  have he : (aeval (atZ z)).comp (embed a) = aeval (atZ (r := r) (sub z a)) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply,embed,rename_X,aeval_X,aeval_X]
    rcases v with ⟨t,i⟩|i|i <;> rfl
  exact DFunLike.congr_fun he P

variable (e : Fin m ⊕ Fin k ≃ Fin n) (c : Bool)

lemma delta_zero (r : ℕ) : Generated 0 (delta e r c) := by
  have hx (i : Fin n) : Generated (r := r) 0 (X (axis c i)) := by
    cases c
    · exact .varY _
    · exact .varX _
  exact Generated.prod_zero fun j _ => Generated.prod_zero fun i _ => (hx _).sub (hx i)

variable [IsDomain R]

lemma delta_nonzero (r : ℕ) (z : Bool → Fin n → R)
    (h : ∀ i j, z c (left e i) ≠ z c (right e j)) :
    aeval (atZ z) (delta e r c) ≠ 0 := by
  simp only [delta, factor, map_prod, map_sub, aeval_X, atZ_axis]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply Finset.prod_ne_zero_iff.mpr
  intro u hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  exact sub_ne_zero.mpr (h i j).symm

def Local (z : Bool → Fin n → R) (r d : ℕ) : Prop :=
  ∃ D : PolyR n r, Generated 0 D ∧ aeval (atZ z) D ≠ 0 ∧
    ∀ P : PolyR n r, IsWeightedHomogeneous (columnWeight n r) P (fun _ => d) →
      PairDivisible d P → Generated d (P*D)

theorem combine_local {z : Bool → Fin n → R} (h : ∀ i j, z c (left e i) ≠ z c (right e j))
    (hl : Local (sub z (left e)) r d) (hr : Local (sub z (right e)) r d) :
    Local z r d := by
  obtain ⟨A,ha,ha',hal⟩ := hl
  obtain ⟨B,hb,hb',hbr⟩ := hr
  refine ⟨multiplier e c d A B, ?_, ?_, ?_⟩
  · exact ((embed_zero _ ha).mul (embed_zero _ hb)).mul ((delta_zero e c r).pow_zero d)
  · rw [multiplier,map_mul,map_mul,map_pow,atZ_embed,atZ_embed]
    exact mul_ne_zero (mul_ne_zero ha' hb') (pow_ne_zero _ (delta_nonzero e c r z h))
  · intro P hw hp
    exact separated e c P A B
      (fun p => hal _ (slice_weight _ p hw) (slice_pair _ p hp))
      (fun p => hbr _ (slice_weight _ p hw) (slice_pair _ p hp))


lemma partition {α : Type*} (f : Fin n → α) {i j : Fin n} (hij : f i ≠ f j) :
    ∃ (m k : ℕ) (e : Fin m ⊕ Fin k ≃ Fin n), m < n ∧ k < n ∧
      ∀ a b, f (left e a) ≠ f (right e b) := by
  classical
  let p (l : Fin n) := f l = f i
  let m := Fintype.card {l // p l}
  let k := Fintype.card {l // ¬ p l}
  let a : Fin m ≃ {l // p l} := (Fintype.equivFin _).symm
  let b : Fin k ≃ {l // ¬ p l} := (Fintype.equivFin _).symm
  let e := (Equiv.sumCongr a b).trans (Equiv.sumCompl p)
  have h := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨i,rfl⟩⟩
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨j,hij.symm⟩⟩
  refine ⟨m,k,e,by omega,by omega,?_⟩
  intro u v huv
  have ha : f (left e u) = f i := (a u).property
  have hb : f (right e v) ≠ f i := (b v).property
  exact hb (huv.symm.trans ha)

theorem local_of_small (base : ∀ m ≤ s, Interpolation m r d)
    (z : Bool → Fin n → R) (h : OnlySmall s z) : Local z r d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hl : ∀ c i j, z c i = z c j
    · have hn : n ≤ s := h (Function.Embedding.refl _) hl
      exact ⟨1,.one,by simp,fun P hw hp => by simpa using base n hn P hw hp⟩
    push Not at hl
    obtain ⟨c,i,j,hij⟩ := hl
    obtain ⟨m,k,e,hm,hk,he⟩ := partition (z c) hij
    exact combine_local e c he (ih m hm _ (h.sub _)) (ih k hk _ (h.sub _))

lemma interpolation_one (hn : n ≤ 1) (r d : ℕ) : Interpolation n r d := by
  intro P hw _
  have h : discPoly n r = 1 := by
    unfold discPoly discr
    apply Finset.prod_eq_one
    intro i _
    apply Finset.prod_eq_one
    intro j hj
    have := Finset.mem_Iio.mp hj
    omega
  simpa only [h,one_pow,mul_one] using generated_after_discr hw

lemma interpolation_two (r d : ℕ) : Interpolation 2 r d := by
  intro P hw hp
  have h : outerPoly r (0 : Fin 2) 1 = 1 := by
    have he : exterior (0 : Fin 2) 1 = ∅ := by
      ext j
      simp [exterior]
      omega
    simp [outerPoly,outerDisc,he]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simpa only [h,one_pow,mul_one] using interpolate_pair h01 hw (hp 0 1 h01)

lemma interpolation_small (r d : ℕ) (m : ℕ) (hm : m ≤ 3) : Interpolation m r d := by
  rcases eq_or_lt_of_le hm with rfl|hlt
  · exact (interpolation_three d).rows r
  by_cases ht : m = 2
  · subst m; exact interpolation_two _ _
  exact interpolation_one (by omega) _ _

theorem local_three (z : Bool → Fin n → R) (h : OnlySmall 3 z) (r d : ℕ) :
    Local z r d := local_of_small (interpolation_small r d) z h

end IsoComm.Chart.Block
