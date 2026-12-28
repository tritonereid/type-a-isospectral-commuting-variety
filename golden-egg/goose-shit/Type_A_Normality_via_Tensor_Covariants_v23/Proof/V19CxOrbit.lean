import Proof.V19CxSupport
import Proof.V19SymmSub

/-!
# Joint eigenspace projectors on the degree-r face

Two output slots have different colors exactly when their coordinates
can be separated modulo the prime. Interpolation is carried out on
numerators, clearing each denominator in the complement of the prime.
This avoids any restriction to closed points or to the reduced fiber.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open scoped Classical

variable {P : Ideal (TestPoly n m)} {c : Labels n m}

def Separated (P : Ideal (TestPoly n m)) (c : Labels n m) : Prop :=
  ∀ i j, (PrimeStratum P).p i = (PrimeStratum P).p j → c i = c j

theorem separated_of_rank (hc : Valid (PrimeStratum P).hits c) (hm : Matches P c)
    (hr : (PrimeStratum P).hits.card = (PrimeStratum P).rank) : Separated P c := by
  intro i j he
  have hit : i ∈ (PrimeStratum P).hits ↔ j ∈ (PrimeStratum P).hits := by
    rw [Stratum.mem_hits,Stratum.mem_hits,he]
  by_cases hi : i ∈ (PrimeStratum P).hits
  · obtain ⟨k,hk⟩ := hc.active _ hi
    obtain ⟨l,hl⟩ := hc.active _ (hit.mp hi)
    have e : k = l := (PrimeStratum P).z_injective hr (by
      change residue P (.inl k) = residue P (.inl l)
      rw [← hk,← hl,hm i,hm j,he])
    rw [hk,hl,e]
  · have e : i = j := (PrimeStratum P).p_injective hr
      (Finset.mem_compl.mpr hi) (Finset.mem_compl.mpr (mt hit.mpr hi)) he
    rw [e]

lemma Separated.distinguish (h : Separated P c) {σ τ : Orderings m}
    (he : c ∘ σ ≠ c ∘ τ) : ∃ H : TestPoly n m, qPoly σ H - qPoly τ H ∉ P := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  have hp : (PrimeStratum P).p (σ j) ≠ (PrimeStratum P).p (τ j) :=
    fun e => hj (h _ _ e)
  by_cases hx : ((PrimeStratum P).p (σ j)).1 = ((PrimeStratum P).p (τ j)).1
  · refine ⟨X (.inr (.inr j)), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    intro hy
    simp only [qPoly,ev_X,repl,Function.comp_apply,varY] at hy
    exact hp (Prod.ext hx hy)
  · refine ⟨X (.inr (.inl j)), ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    intro h'
    simp only [qPoly,ev_X,repl,Function.comp_apply,varX] at h'
    exact hx h'

def block (c t : Labels n m) (F : Raw n m) : Raw n m :=
  fun σ => if t = c ∘ σ then F σ else 0

lemma entry_block (c t u : Labels n m) (F : Raw n m) :
    entry c u (block c t F) = if u = t then entry c u F else 0 := by
  by_cases hu : u = t
  · subst u
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : t = c ∘ σ <;> simp [block,h]
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases h : u = c ∘ σ
    · have ht : t ≠ c ∘ σ := by rw [← h]; exact Ne.symm hu
      simp [block,ht]
    · simp [h]

lemma sum_block (c : Labels n m) (F : Raw n m) : ∑ t, block c t F = F := by
  funext σ
  simp [Finset.sum_apply, block]

structure Closed (P : Ideal (TestPoly n m)) (c : Labels n m)
    (M : Submodule (TestPoly n m) (Raw n m)) : Prop where
  polynomial : ∀ H F, F ∈ M → rawQ H F ∈ M
  saturated : ∀ d : TestPoly n m, d ∉ P → ∀ F, d • F ∈ M → F ∈ M
  congr : ∀ F G, (∀ t, entry c t F = entry c t G) → F ∈ M → G ∈ M

variable [P.IsPrime] {M : Submodule (TestPoly n m) (Raw n m)}

lemma Closed.eliminate (hM : Closed P c M) (hsep : Separated P c)
    (σ : Orderings m) {F : Raw n m} (hF : F ∈ M)
    (T : Finset (Orderings m)) (hT : ∀ τ ∈ T, c ∘ σ ≠ c ∘ τ) :
    ∃ G ∈ M, ∃ d : TestPoly n m, d ∉ P ∧
      (∀ π : Orderings m, c ∘ σ = c ∘ π → ev c (G π) = ev c (d * F π)) ∧
      ∀ π ∈ T, ev c (G π) = 0 := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨F,hF,1,P.primeCompl.one_mem,fun _ _ => by rw [one_mul],by simp⟩
  | @insert τ T _ ih =>
    obtain ⟨G,hG,d,hd,hval,hkill⟩ := ih (fun π hπ => hT _ (Finset.mem_insert_of_mem hπ))
    obtain ⟨H,hH⟩ := hsep.distinguish (hT τ (Finset.mem_insert_self _ _))
    let b := qPoly σ H - qPoly τ H
    let G' := rawQ H G - qPoly τ H • G
    have hg' (π) : G' π = (qPoly π H - qPoly τ H) * G π := by
      simp only [G',Pi.sub_apply,rawQ_apply,Pi.smul_apply,smul_eq_mul,sub_mul]
    refine ⟨G',M.sub_mem (hM.polynomial H G hG) (M.smul_mem _ hG),b*d,
      P.primeCompl.mul_mem hH hd,?_,?_⟩
    · intro π he
      rw [hg',map_mul,map_sub,ev_qPoly,← he,hval π he,← ev_qPoly,← map_sub,
        ← map_mul,← mul_assoc]
    · intro π hπ
      rw [hg']
      rcases Finset.mem_insert.mp hπ with rfl|hπ
      · rw [sub_self,zero_mul,map_zero]
      · rw [map_mul,hkill π hπ,mul_zero]

theorem Closed.project (hM : Closed P c M) (hsep : Separated P c)
    (t : Labels n m) {F : Raw n m} (hF : F ∈ M) : block c t F ∈ M := by
  by_cases e : ∃ σ : Orderings m, t = c ∘ σ
  · obtain ⟨σ,rfl⟩ := e
    let T := Finset.univ.filter (fun τ : Orderings m => c ∘ σ ≠ c ∘ τ)
    obtain ⟨G,hG,d,hd,hval,hkill⟩ :=
      hM.eliminate hsep σ hF T fun _ h => (Finset.mem_filter.mp h).2
    refine hM.saturated d hd _ (hM.congr G _ ?_ hG)
    intro u
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : c ∘ σ = c ∘ π
    · simp only [Pi.smul_apply,smul_eq_mul,block,ite_eq_left hπ,hval π hπ]
    · simp only [Pi.smul_apply,smul_eq_mul,block,ite_eq_right hπ,mul_zero,map_zero,
        hkill π (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hπ⟩)]
  · have h : block c t F = 0 := by
      funext σ
      exact ite_eq_right (fun he => e ⟨σ,he⟩)
    rw [h]
    exact M.zero_mem

end IsoComm.V19.Cx
