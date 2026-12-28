import Proof.V19CxSole
import Proof.V19DepthStratum

/-!
# Incidence factors away from the support of a stratum
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

open Compress
variable {P : Ideal (R n m)} [P.IsPrime] {J : Finset (Fin n)}

lemma separated (h : i ∉ (PrimeStratum P).swap.hits) (k : Fin m) :
    ∃ p ∈ P.primeCompl, graph i k p = 0 := by
  by_cases hx : zx m i - px n k ∈ P
  · have hy : zy m i - py n k ∉ P := by
      intro hy
      refine h (((PrimeStratum P).swap.mem_hits i).mpr ⟨k,?_⟩)
      change (PrimeStratum P).p k = (PrimeStratum P).z i
      exact Prod.ext (Ideal.Quotient.eq.mpr hx).symm (Ideal.Quotient.eq.mpr hy).symm
    exact ⟨_,hy,by simp⟩
  exact ⟨_,hx,by simp⟩

lemma away (h : i ∉ (PrimeStratum P).swap.hits) :
    ∃ b ∈ P.primeCompl, ∀ S : Finset (Fin (count n m)), inc S b ∈ universal S i := by
  choose p hp hp' using separated h
  refine ⟨∏ k, p k,P.primeCompl.prod_mem fun k _ => hp k,fun S => ?_⟩
  apply (universal_poly S i _).mpr
  intro k
  rw [map_prod,Finset.prod_eq_zero (Finset.mem_univ k) (hp' k)]

lemma drop (hi : i ∉ J) : sections S (insert i J) ≤ sections S J := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := in_sections.mp hx
  rw [idealProduct,Finset.prod_insert hi] at hz
  exact (in_ideal z).mpr (Ideal.mul_le_right hz)

lemma restore (hi : i ∉ J) {b : R n m} (hb : inc S b ∈ universal S i)
    {x : K n m} (hx : x ∈ sections S J) : b • x ∈ sections S (insert i J) := by
  obtain ⟨z,hz,rfl⟩ := in_sections.mp hx
  refine in_sections.mpr ⟨inc S b * z,?_,by rw [Algebra.smul_def]; rfl⟩
  rw [idealProduct,Finset.prod_insert hi]
  exact Ideal.mul_mem_mul hb hz

lemma solve_insert {a : ℕ} (hi : i ∉ J) (hn : i ∉ (PrimeStratum P).swap.hits)
    (h : Solves (plain m J) P (K n m) a) : Solves (plain m (insert i J)) P (K n m) a := by
  obtain ⟨b,hb,hb'⟩ := away hn
  intro F hF hd
  obtain ⟨c,hc,G,hG,hG'⟩ := h F ⟨fun S => drop hi (hF.1 S),hF.2⟩ hd
  refine ⟨b*c,P.primeCompl.mul_mem hb hc,b • G,⟨?_,?_⟩,?_⟩
  · exact fun S => restore hi (hb' S) (hG.1 S)
  · intro S hs
    rw [Pi.smul_apply,hG.2 S hs,smul_zero]
  · rw [boundary_smul (K n m) b G,hG',mul_smul]

lemma solve_subset {a : ℕ} {J L : Finset (Fin n)}
    (hsub : J ⊆ L) (haway : ∀ i ∈ L, i ∉ J → i ∉ (PrimeStratum P).swap.hits)
    (h : Solves (plain m J) P (K n m) a) : Solves (plain m L) P (K n m) a := by
  suffices ∀ T : Finset (Fin n), (∀ i ∈ T, i ∉ (PrimeStratum P).swap.hits) →
      Solves (plain m (T ∪ J)) P (K n m) a by
    simpa only [Finset.sdiff_union_of_subset hsub] using this (L \ J)
      (fun i hi => haway i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
  intro T ht
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert i T hi ih =>
    have hh := ih fun j hj => ht j (Finset.mem_insert_of_mem hj)
    rw [Finset.insert_union]
    by_cases hm : i ∈ T ∪ J
    · rw [Finset.insert_eq_of_mem hm]
      exact hh
    exact solve_insert hm (ht i (Finset.mem_insert_self _ _)) hh

end IsoComm.V19.Hilb.Incidence
