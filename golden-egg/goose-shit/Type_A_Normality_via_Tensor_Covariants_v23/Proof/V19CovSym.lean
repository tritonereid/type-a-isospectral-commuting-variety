import Proof.V19CovActions

/-!
# Input invariants and row sums

Evaluating on the all-ones vector in each input gives a row sum. On fixed
tensors the row sums determine the whole table. The inverse is the explicitly
normalized sum over the input permutations.
-/
noncomputable section
namespace IsoComm.V19
open Chart.Row Coloring Diag Cov Equiv MvPolynomial
variable {n m : ℕ}

def rows (n m : ℕ) : Entries n m →ₗ[Coeff n] Family n m where
  toFun F r := ∑ s, F r s
  map_add' F G := by funext r; simp [Finset.sum_add_distrib]
  map_smul' z F := by funext r; simp [Finset.mul_sum]

lemma rows_def (F : Entries n m) (r : Word n m) : rows n m F r = ∑ s, F r s := rfl

lemma rows_graph (σ : Perm (Fin m)) (H : TestPoly n m) (r : Word n m) :
    rows n m (graph σ H) r = pull r H := by
  simp [graph,rows_def]

lemma rows_perm (σ : Perm (Fin m)) (F : Entries n m) :
    rows n m (permAct σ F) = rows n m F := by
  funext r
  let e : Word n m ≃ Word n m :=
    ⟨fun s => s ∘ σ,fun s => s ∘ σ.symm,fun s => by funext i; simp,
      fun s => by funext i; simp⟩
  exact Equiv.sum_comp e (F r)

lemma rows_pAct (H : TestPoly n m) (F : Entries n m) (r : Word n m) :
    rows n m (pAct H F) r = pull r H * rows n m F r := by
  rw [rows_def,rows_def,Finset.mul_sum]; rfl

lemma generated.rows_mem (hg : generated n m) {F : Entries n m} (hF : F ∈ cov n m) :
    rows n m F ∈ poly n m := by
  apply hg (P := fun G => rows n m G ∈ poly n m) _ _ hF
  · intro σ K; exact mem_poly.mpr ⟨K,fun r => (rows_graph σ K r).symm⟩
  · intro F G h k; rw [map_add]; exact (poly n m).add_mem h k

lemma input_invariant {F : Entries n m} (hF : F ∈ symCov n m)
    (r s : Word n m) (hne : F r s ≠ 0) : F r s = F r r := by
  obtain ⟨σ,hσ⟩ := cov_matching ((mem_symCov.mp hF).1) hne
  rw [(targets_eq σ r s).mp hσ]
  exact congrFun (congrFun ((mem_symCov.mp hF).2 σ) r) r

lemma rows_injective_zero {F : Entries n m} (hF : F ∈ symCov n m)
    (hz : rows n m F = 0) : F = 0 := by
  classical
  funext r s
  change F r s = 0
  by_contra hne
  let S := Finset.univ.filter (fun t => F r t ≠ 0)
  have hs : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩
  have he : rows n m F r = (S.card : Coeff n) * F r r := by
    rw [rows_def,← Finset.sum_subset (Finset.filter_subset (fun t => F r t ≠ 0) _)
      (by intro t ht h; by_contra h'; exact h (Finset.mem_filter.mpr ⟨ht,h'⟩))]
    change ∑ t ∈ S, F r t = _
    rw [Finset.sum_congr rfl (g := fun _ => F r r)
      (fun t ht => input_invariant hF r t (Finset.mem_filter.mp ht).2),
      Finset.sum_const,nsmul_eq_mul]
  rw [hz,Pi.zero_apply] at he
  apply mul_ne_zero _ (show F r r ≠ 0 from (input_invariant hF r s hne) ▸ hne) he.symm
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨s,hs⟩).ne'

lemma rows_injective {F G : Entries n m} (hF : F ∈ symCov n m) (hG : G ∈ symCov n m)
    (he : rows n m F = rows n m G) : F = G :=
  sub_eq_zero.mp (rows_injective_zero ((symCov n m).sub_mem hF hG)
    (by rw [map_sub,he,sub_self]))

/-- Input averaging of a polynomial on one ordered graph. -/
def avg (H : TestPoly n m) : Entries n m :=
  (C (Fintype.card (Perm (Fin m)) : ℂ)⁻¹ : Coeff n) • ∑ σ : Perm (Fin m), graph σ H

theorem avg_mem (H : TestPoly n m) : avg H ∈ symCov n m := by
  apply mem_symCov.mpr
  refine ⟨(cov n m).smul_mem _ ((cov n m).sum_mem (fun σ _ => graph_mem σ H)),?_⟩
  intro τ
  have he : ∑ σ : Perm (Fin m), permAct τ (graph σ H) = ∑ σ : Perm (Fin m), graph σ H := by
    simp_rw [permAct_graph]
    exact Equiv.sum_comp (Equiv.mulRight τ⁻¹) (fun σ => graph σ H)
  funext r s
  have h := congrFun (congrFun he r) s
  simp only [Finset.sum_apply,permAct] at h
  simp only [avg,permAct,Pi.smul_apply,Finset.sum_apply,h]

lemma rows_avg (H : TestPoly n m) (r : Word n m) : rows n m (avg H) r = pull r H := by
  rw [avg,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply]
  simp only [rows_graph,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul]
  rw [← mul_assoc,← map_natCast (C : ℂ →+* Coeff n),← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),map_one,one_mul]

lemma rows_range :
    poly n m ≤ Submodule.map (rows n m) (symCov n m) := by
  intro F hF
  obtain ⟨H,hH⟩ := mem_poly.mp hF
  exact ⟨avg H,avg_mem H,funext fun r => (rows_avg H r).trans (hH r)⟩

/-- Symmetric covariants identify with the coordinate ring of the polygraph. -/
def generated.symEquiv (hg : generated n m) : symCov n m ≃ₗ[Coeff n] poly n m :=
  LinearEquiv.ofBijective
    (((rows n m).comp (symCov n m).subtype).codRestrict (poly n m)
      fun F => hg.rows_mem (mem_symCov.mp F.property).1)
    ⟨fun F G h => Subtype.ext (rows_injective F.property G.property (congrArg Subtype.val h)),by
      rintro ⟨F,hF⟩
      obtain ⟨K,hK,h⟩ := rows_range hF
      exact ⟨⟨K,hK⟩,Subtype.ext h⟩⟩

lemma generated.symEquiv_apply (hg : generated n m) (F : symCov n m) (r : Word n m) :
    (hg.symEquiv F).val r = ∑ s, F.val r s := rfl

end IsoComm.V19
