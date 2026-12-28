import Proof.V19CxBockPair
import Proof.V19CxRegY
import Proof.V19CxGeo
import Proof.V19DepthOperators

/-!
# Testing acyclicity of the two transforms on collisions
-/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
open Cx Depth RingTheory.Sequence MvPolynomial
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 700000

open Bock Compress Cech

def diffs (n : ℕ) (rep : Fin m → Fin m) (D : Finset (Fin m)) : List (R n m) :=
  D.toList.map (dy n rep)

@[simp] lemma diffs_length (n : ℕ) (rep : Fin m → Fin m) (D : Finset (Fin m)) :
    (diffs n rep D).length = D.card := by simp [diffs]

lemma ties (P : Ideal (R n m)) (a : ℕ) (ha : a ≤ (PrimeStratum P).pfiber) :
    ∃ (rep : Fin m → Fin m) (D : Finset (Fin m)), D.card = a ∧
      (∀ i ∈ D, rep i ∉ D) ∧ (∀ i ∈ D, dx n rep i ∈ P) ∧
      ∀ z ∈ diffs n rep D, z ∈ P := by
  let s := PrimeStratum P
  choose i hi using fun z : s.ps => (s.mem_ps z.1).mp z.2
  let rep (j : Fin m) := i ⟨s.p j,(s.mem_ps _).mpr ⟨j,rfl⟩⟩
  have hrep (j : Fin m) : s.p j = s.p (rep j) := (hi ⟨s.p j,(s.mem_ps _).mpr ⟨j,rfl⟩⟩).symm
  let T := Finset.univ.image i
  have ht : T.card ≤ s.ps.card := by
    simpa [T] using (Finset.card_image_le (s:=Finset.univ) (f:=i))
  have hcard : a ≤ Tᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    exact ha.trans (Nat.sub_le_sub_left ht _)
  obtain ⟨D,hD,hc⟩ := Finset.exists_subset_card_eq hcard
  have hn (j : Fin m) : rep j ∉ D :=
    fun hj => Finset.mem_compl.mp (hD hj) (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  refine ⟨rep,D,hc,fun j _ => hn j,fun j _ => Ideal.Quotient.eq.mp
    (congrArg Prod.fst (hrep j)),?_⟩
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact Ideal.Quotient.eq.mp (congrArg Prod.snd (hrep j))

section
variable {M : Type} [AddCommGroup M] [Module (R n m) M] [Module (K n m) M]
    [IsScalarTower (R n m) (K n m) M] (X : Cover (R n m) M (count n m))

def NoClass : Prop :=
  ∀ (rep : Fin m → Fin m) (D : Finset (Fin m)), D.Nonempty → (∀ i ∈ D, rep i ∉ D) →
    ∀ f, Matches X (diffs n rep D) f →
      (∀ i ∈ D, ComesFrom X (diffs n rep D) (dx n rep i • f)) →
      ComesFrom X (diffs n rep D) f

theorem acyclic_of_noClass
    (hv : ∀ (P : Ideal (R n m)) [P.IsPrime] (a : ℕ), (PrimeStratum P).pfiber < a →
      Subsingleton (X.H P.primeCompl a))
    (hr : ∀ (rep : Fin m → Fin m) (D : Finset (Fin m)), (∀ i ∈ D, rep i ∉ D) →
      ∀ S : Finset (Fin (count n m)), S.Nonempty → IsWeaklyRegular (X.sec S) (diffs n rep D))
    (hc : NoClass X) : ∀ a, (augment X (K n m)).Exact [] a := by
  apply (augment X (K n m)).exact_of_no_obstruction (exact_zero X (K n m) (xindex n m))
  intro P hp a ha he ho hn
  have hle : a ≤ (PrimeStratum P).pfiber :=
    le_of_not_gt fun h => hn (Bock.vanishes X (K n m) P a ha (hv P a h))
  obtain ⟨rep,D,hD,hrep,hx,hy⟩ := ties P a hle
  have hd : D.Nonempty := Finset.card_pos.mp (hD.symm ▸ ha)
  have heq : (diffs n rep D).length = a := (diffs_length _ _ _).trans hD
  have hreg : (augment X (K n m)).Reg (diffs n rep D) := reg_term X _ (hr rep D hrep)
  obtain ⟨x,hc',hn',hp'⟩ := (augment X (K n m)).descend_nil _ hreg hy
    (by rw [heq]; exact he) (by rw [heq]; exact ho)
  apply hn'
  apply (comesFrom_iff X (K n m) _ x).mpr
  refine hc rep D hd hrep _ ((matches_iff X (K n m) _ x).mp hc') fun i hi => ?_
  erw [← tuple_smul]
  exact (comesFrom_iff X (K n m) _ _).mp (hp' _ (hx i hi))

end


theorem plain_reg (J : Finset (Fin n)) (rep : Fin m → Fin m) (D : Finset (Fin m))
    (hr : ∀ i ∈ D, rep i ∉ D) (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsWeaklyRegular ((plain m J).sec S) (diffs n rep D) := by
  have := flat_sections S hS J
  have hh := regular_dy (n:=n) (sections S J) rep D.nodup_toList (by simpa using hr)
  exact hh

theorem twist_reg (J : Finset (Fin n)) (rep : Fin m → Fin m) (D : Finset (Fin m))
    (hr : ∀ i ∈ D, rep i ∉ D) (S : Finset (Fin (count n m))) (hS : S.Nonempty) :
    IsWeaklyRegular ((twist m J).sec S) (diffs n rep D) := by
  have := flat_operators S hS J
  have hh := regular_dy (n:=n) (operators S J) rep D.nodup_toList (by simpa using hr)
  exact hh

theorem plain_acyclic_of_noClass (J : Finset (Fin n)) (hc : NoClass (plain m J)) :
    ∀ a, (augment (plain m J) (K n m)).Exact [] a :=
  acyclic_of_noClass _ (fun P _ => plain_vanish P J) (plain_reg J) hc

theorem twist_acyclic_of_noClass (J : Finset (Fin n)) (hc : NoClass (twist m J)) :
    ∀ a, (augment (twist m J) (K n m)).Exact [] a :=
  acyclic_of_noClass _ (fun P _ => twist_vanish P J) (twist_reg J) hc


end IsoComm.V19.Hilb.Curve
