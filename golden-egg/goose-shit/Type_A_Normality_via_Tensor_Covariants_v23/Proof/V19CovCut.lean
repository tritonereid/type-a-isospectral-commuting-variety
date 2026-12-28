import Proof.V19CovActions
import Proof.GraphErase

/-!
# Partial traces on decorated permutation matrices

Closing one pair of legs either makes a closed loop (sum over its eigenvalue
label) or shortens a permutation cycle (substitute one surviving label).
Both give a single decorated permutation.
-/
noncomputable section
namespace IsoComm.V19.FFT
open Chart.Row Coloring Coloring.Partition Diag Cov Equiv MvPolynomial
variable {n m : ℕ}

def built (n m : ℕ) : Submodule ℂ (Entries n m) :=
  Submodule.span ℂ { F | ∃ σ H, graph σ H = F }

lemma graph_built (σ : Perm (Fin m)) (H : TestPoly n m) : graph σ H ∈ built n m :=
  Submodule.subset_span ⟨σ,H,rfl⟩

lemma built_induction {P : Entries n m → Prop}
    (gen : ∀ σ H, P (graph σ H)) (add : ∀ F G, P F → P G → P (F+G))
    {F : Entries n m} (hF : F ∈ built n m) : P F := by
  suffices h : ∀ c : ℂ, P (c • F) by simpa using h 1
  unfold built at hF
  induction hF using Submodule.span_induction with
  | mem F h =>
    obtain ⟨σ,H,rfl⟩ := h
    intro c
    have he : graph σ (c • H) = c • graph σ H := by
      funext r s
      by_cases h : s = r ∘ σ <;> simp [graph,h]
    rw [← he]
    apply gen
  | zero =>
    intro c
    rw [smul_zero,← graph_zero (1 : Perm (Fin m))]
    apply gen
  | add F G _ _ h k => intro c; rw [smul_add]; exact add _ _ (h c) (k c)
  | smul c F _ h => intro a; rw [smul_smul]; exact h _

lemma built_smul (P : Coeff n) {F : Entries n m} (hF : F ∈ built n m) :
    P • F ∈ built n m := by
  apply built_induction (P := fun F => P • F ∈ built n m) _ _ hF
  · intro σ K; rw [← graph_smul]; exact graph_built _ _
  · intro F G h k; rw [smul_add]; exact (built n m).add_mem h k

lemma cons_match (σ : Perm (Fin (m+1))) :
    ∃ τ : Perm (Fin m), ∀ (i : Fin n) (r s : Word n m),
      (Fin.cons i s : Word n (m+1)) = Fin.cons i r ∘ σ ↔
        s = r ∘ τ ∧ i = Fin.cons (α := fun _ : Fin (m+1) => Fin n) i r (σ 0) := by
  let γ := Equiv.swap 0 (σ 0) * σ
  have hγ : γ 0 = 0 := by simp [γ]
  obtain ⟨τ,hτ⟩ := split_perm γ
  rw [hγ] at hτ
  refine ⟨τ,fun i r s => ?_⟩
  let u : Word n (m+1) := Fin.cons i r
  have hr (h : i = u (σ 0)) : u ∘ σ = u ∘ γ := by
    funext j
    change u (σ j) = u (Equiv.swap 0 (σ 0) (σ j))
    by_cases h₁ : σ j = 0
    · rw [h₁,swap_apply_left]; exact h
    by_cases h₂ : σ j = σ 0
    · rw [h₂,swap_apply_right]; exact h.symm
    rw [swap_apply_of_ne_of_ne h₁ h₂]
  have hs (k : Fin m) : u (γ k.succ) = r (τ k) := by
    rw [← hτ]
    simp [u]
  change (Fin.cons i s : Word n (m+1)) = u ∘ σ ↔ s = r ∘ τ ∧ i = u (σ 0)
  constructor
  · intro e
    have h : i = u (σ 0) := congrFun e 0
    rw [hr h] at e
    exact ⟨funext fun k => (congrFun e k.succ).trans (hs k),h⟩
  · rintro ⟨rfl,h⟩
    rw [hr h]
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [hγ,u]
    · exact (hs j).symm

def substitute (z : Fin n ⊕ Fin m) (H : TestPoly n (m+1)) : TestPoly n m :=
  relocate (Fin.cons z Sum.inr) H

lemma pull_substitute (z : Fin n ⊕ Fin m) (r : Word n m) (H : TestPoly n (m+1)) :
    pull r (substitute z H) = pull (Fin.cons (Sum.elim id r z) r : Word n (m+1)) H := by
  rw [substitute,pull_relocate]
  congr 2
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

def close (F : Entries n (m+1)) : Entries n m :=
  fun r s => ∑ i, F (Fin.cons i r) (Fin.cons i s)

lemma close_graph (σ : Perm (Fin (m+1))) (H : TestPoly n (m+1)) :
    ∃ τ K, close (graph σ H) = (graph τ K : Entries n m) := by
  obtain ⟨τ,hτ⟩ := cons_match (n := n) σ
  rcases Fin.eq_zero_or_eq_succ (σ 0) with he|⟨j,he⟩
  · refine ⟨τ,∑ i : Fin n, substitute (.inl i) H,?_⟩
    funext r s
    by_cases h : s = r ∘ τ <;>
      simp [close,graph,hτ,h,he,pull_substitute]
  · refine ⟨τ,substitute (.inr j) H,?_⟩
    funext r s
    by_cases h : s = r ∘ τ <;>
      simp [close,graph,hτ,h,he,pull_substitute]

def index {ι : Type} (b : Bool) (i : ι) : ι ⊕ ι := if b then .inr i else .inl i

def cut (b : Bool) (F : Entries n (m+1)) : Entries n m :=
  fun r s => ∑ i, F (Fin.cons i r) (Fin.cons i s) * X (index b i)

lemma cut_graph (b : Bool) (σ : Perm (Fin (m+1))) (H : TestPoly n (m+1)) :
    cut b (graph σ H) = close (graph σ (H * X (.inr (index b 0)))) := by
  funext r s
  apply Finset.sum_congr rfl
  intro i _
  cases b <;>
    simp [graph,pull,rename_X,index,ite_mul]

lemma cut_built (b : Bool) {F : Entries n (m+1)} (hF : F ∈ built n (m+1)) :
    cut b F ∈ built n m := by
  apply built_induction (P := fun F => cut b F ∈ built n m) _ _ hF
  · intro σ K
    rw [cut_graph]
    obtain ⟨τ,H,h⟩ := close_graph σ (K * X (.inr (index b 0)))
    rw [h]; apply graph_built
  · intro F G h k
    have he : cut b (F+G) = cut b F + cut b G := by
      funext r s
      simp [cut,add_mul,Finset.sum_add_distrib]
    rw [he]; exact (built n m).add_mem h k

end IsoComm.V19.FFT
