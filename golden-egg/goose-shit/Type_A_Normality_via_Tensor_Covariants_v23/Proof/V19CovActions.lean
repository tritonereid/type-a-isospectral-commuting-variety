import Proof.V19CovBase
/-!
# The two polynomial actions and the input permutations

The implementation follows Definition 1.2 in the simultaneous weight basis.
A decorating polynomial is allowed to involve all slots and all eigenvalues.
-/
noncomputable section
namespace IsoComm.V19
open Chart.Row Coloring Diag Cov Equiv MvPolynomial
variable {n m : ℕ}

def slotsMap (σ : Perm (Fin m)) : TestPoly n m →ₐ[ℂ] TestPoly n m :=
  rename (Sum.map id (Sum.map σ σ))

lemma pull_slotsMap (σ : Perm (Fin m)) (s : Word n m) (H : TestPoly n m) :
    pull s (slotsMap σ H) = pull (s ∘ σ) H := by
  unfold pull slotsMap
  rw [rename_rename]
  congr 2
  funext v
  rcases v with v|(i|j) <;> rfl

lemma targets_eq (σ : Perm (Fin m)) (r s : Word n m) :
    targets σ s = r ↔ s = r ∘ σ := by
  rw [targets_iff]
  exact ⟨fun h => funext fun i => (h i).symm,fun h i => (congrFun h i).symm⟩

theorem graph_lift' (σ : Perm (Fin m)) (H : TestPoly n m) :
    ∃ T ∈ pieces n m, diag n m T = graph σ H := by
  obtain ⟨T,hT,hT'⟩ := graph_lift σ (slotsMap σ.symm H)
  refine ⟨T,hT,rep_unique (diag_rep T) ?_⟩
  intro r s p
  rw [hT',graph,pull_slotsMap]
  by_cases h : targets σ s = r
  · rw [ite_eq_left h,ite_eq_left ((targets_eq σ r s).mp h)]
    change _ = eval _ (pull (targets σ s) _)
    rw [h]
  · rw [ite_eq_right h,ite_eq_right (mt (targets_eq σ r s).mpr h),map_zero]

theorem graph_mem (σ : Perm (Fin m)) (H : TestPoly n m) :
    graph σ H ∈ cov n m := by
  obtain ⟨T,_,hT⟩ := graph_lift' σ H
  exact mem_cov.mpr ⟨T,hT⟩

lemma graph_zero (σ : Perm (Fin m)) : graph (n := n) σ 0 = 0 := by
  funext r s; simp [graph]

lemma graph_add (σ : Perm (Fin m)) (H K : TestPoly n m) :
    graph σ (H+K) = graph σ H + graph σ K := by
  funext r s; by_cases h : s = r ∘ σ <;> simp [graph,h]

lemma graph_smul (σ : Perm (Fin m)) (P : Coeff n) (H : TestPoly n m) :
    graph σ (rename Sum.inl P * H) = P • graph σ H := by
  funext r s
  by_cases h : s = r ∘ σ <;> simp [graph,h,pull_base]

lemma pAct_graph (σ : Perm (Fin m)) (H K : TestPoly n m) :
    pAct H (graph σ K) = graph σ (H * K) := by
  funext r s; by_cases h : s = r ∘ σ <;> simp [graph,pAct,h]

lemma qAct_graph (σ : Perm (Fin m)) (H K : TestPoly n m) :
    qAct H (graph σ K) = graph σ (slotsMap σ H * K) := by
  funext r s
  by_cases h : s = r ∘ σ <;> simp [graph,qAct,h,pull_slotsMap]

lemma permAct_graph (σ τ : Perm (Fin m)) (H : TestPoly n m) :
    permAct τ (graph σ H) = graph (σ * τ⁻¹) H := by
  funext r s
  have he : targets τ.symm s = r ∘ σ ↔ s = r ∘ ⇑(σ * τ⁻¹) := by
    rw [targets_eq]
    rfl
  simp only [permAct,graph,he]

lemma pAct_add (H : TestPoly n m) (F G : Entries n m) :
    pAct H (F+G) = pAct H F + pAct H G := by
  funext r s; exact mul_add _ _ _

lemma qAct_add (H : TestPoly n m) (F G : Entries n m) :
    qAct H (F+G) = qAct H F + qAct H G := by
  funext r s; exact mul_add _ _ _

lemma permAct_add (σ : Perm (Fin m)) (F G : Entries n m) :
    permAct σ (F+G) = permAct σ F + permAct σ G := rfl

lemma generated.pAct_mem (hg : generated n m) (H : TestPoly n m)
    {F : Entries n m} (hF : F ∈ cov n m) : pAct H F ∈ cov n m := by
  apply hg (P := fun G => pAct H G ∈ cov n m) _ _ hF
  · intro σ K; rw [pAct_graph]; apply graph_mem
  · intro F G h k; rw [pAct_add]; exact (cov n m).add_mem h k

lemma generated.qAct_mem (hg : generated n m) (H : TestPoly n m)
    {F : Entries n m} (hF : F ∈ cov n m) : qAct H F ∈ cov n m := by
  apply hg (P := fun G => qAct H G ∈ cov n m) _ _ hF
  · intro σ K; rw [qAct_graph]; apply graph_mem
  · intro F G h k; rw [qAct_add]; exact (cov n m).add_mem h k

lemma generated.permAct_mem (hg : generated n m) (σ : Perm (Fin m))
    {F : Entries n m} (hF : F ∈ cov n m) : permAct σ F ∈ cov n m := by
  apply hg (P := fun G => permAct σ G ∈ cov n m) _ _ hF
  · intro τ K; rw [permAct_graph]; apply graph_mem
  · intro F G h k; rw [permAct_add]; exact (cov n m).add_mem h k

end IsoComm.V19
