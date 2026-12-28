import Proof.Entries

/-!
# Lifting a monomial on a matched graph

Split off the first input and its matched output. The insertion is in
the image of the last differential since the sign is a unit.
-/
noncomputable section
namespace IsoComm.Coloring
open Equiv Cov Diag
variable {n m : ℕ}

def pieces (n : ℕ) : (m : ℕ) → Submodule ℂ (TensorCov n m)
  | 0 => ⊤
  | m + 1 => LinearMap.range (lastMap (X_equivariant n) (Y_equivariant n) m)

def attachEdge (o : Fin (m+1)) (a b : ℕ) (S : TensorCov n m) : TensorCov n (m+1) :=
  insertLinear o 0 (((X_equivariant n).pow a).mul ((Y_equivariant n).pow b)) S

lemma attachEdge_mem (o : Fin (m+1)) (a b : ℕ) (S : TensorCov n m) :
    attachEdge o a b S ∈ pieces n (m+1) := by
  apply (Submodule.smul_mem_iff _ (pow_ne_zero o.val (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0)))).mp
  exact ⟨Finsupp.single (Edge.mk o 0 a b) S,lastMap_single _ _ _ _⟩

lemma edge_entry (p : Param n) (i j : Fin n) (a b : ℕ) :
    atPoint p ((Xnorm n ^ a * Ynorm n ^ b) i j) =
      if i = j then p.2.1 j ^ a * p.2.2 j ^ b else 0 := by
  by_cases h : i = j
  · subst j; rw [ite_eq_left rfl,eval_monomial]
  rw [ite_eq_right h]
  change (atPoint p).mapMatrix (Xnorm n ^ a * Ynorm n ^ b) i j = _
  rw [map_mul, map_pow, map_pow, view_x, view_y, Matrix.diagonal_pow,
    Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ h]

lemma attachEdge_view (o : Fin (m+1)) (a b : ℕ) (S : TensorCov n m)
    (p : Param n) (r s : Word n (m+1)) :
    view p (attachEdge o a b S) r s =
      (if r o = s 0 then p.2.1 (s 0) ^ a * p.2.2 (s 0) ^ b else 0) *
        view p S (o.removeNth r) (Fin.tail s) := by
  change atPoint p ((Xnorm n ^ a * Ynorm n ^ b) (r o) (s 0) *
    S.val (o.removeNth r) ((0 : Fin (m+1)).removeNth s)) = _
  rw [map_mul,edge_entry,Fin.removeNth_zero,view_apply]

lemma split_perm (β : Perm (Fin (m+1))) :
    ∃ γ : Perm (Fin m), ∀ i, (β 0).succAbove (γ i) = β i.succ := by
  choose f hf using fun i : Fin m => Fin.exists_succAbove_eq (β.injective.ne i.succ_ne_zero)
  have hi : Function.Injective f := by
    intro i j he
    exact Fin.succ_injective _ (β.injective (by rw [← hf,← hf,he]))
  exact ⟨ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩,hf⟩

lemma split_targets (β : Perm (Fin (m+1))) (γ : Perm (Fin m))
    (h : ∀ i, (β 0).succAbove (γ i) = β i.succ) (r s : Word n (m+1)) :
    targets β s = r ↔ r (β 0) = s 0 ∧ targets γ (Fin.tail s) = (β 0).removeNth r := by
  rw [targets_iff,targets_iff]
  simp only [Fin.removeNth_apply,h,Fin.tail]
  exact ⟨fun he => ⟨he _,fun i => he i.succ⟩,
    fun he i => Fin.cases he.1 he.2 i⟩

def edgeValue (p : Param n) (s : Word n m) (a b : Fin m → ℕ) :=
  ∏ i, p.2.1 (s i) ^ a i * p.2.2 (s i) ^ b i

lemma edgeValue_succ (p : Param n) (s : Word n (m+1)) (a b : Fin (m+1) → ℕ) :
    edgeValue p s a b =
      (p.2.1 (s 0) ^ a 0 * p.2.2 (s 0) ^ b 0) *
        edgeValue p (Fin.tail s) (Fin.tail a) (Fin.tail b) := by
  rw [edgeValue,Fin.prod_univ_succ]; rfl

theorem matching_lift (β : Perm (Fin m)) (a b : Fin m → ℕ)
    {f : Param n → ℂ} (hf : Base f) :
    ∃ T ∈ pieces n m, ∀ p r s,
      view p T r s = if targets β s = r then edgeValue p s a b * f p else 0 := by
  induction m with
  | zero =>
    obtain ⟨A,hA,hf⟩ := hf.lift
    refine ⟨constant A hA,Submodule.mem_top,fun p r s => ?_⟩
    rw [ite_eq_left (Subsingleton.elim _ _)]
    change atPoint p (algebraMap (Coord n) (Norm n) A) = _
    rw [atPoint_base,hf]
    simp [edgeValue]
  | succ m ih =>
    obtain ⟨γ,hγ⟩ := split_perm β
    obtain ⟨S,_,hS⟩ := ih γ (Fin.tail a) (Fin.tail b)
    refine ⟨_,attachEdge_mem (β 0) (a 0) (b 0) S,fun p r s => ?_⟩
    rw [attachEdge_view,hS,edgeValue_succ]
    simp only [split_targets β γ hγ]
    by_cases h₁ : r (β 0) = s 0
    · simp only [h₁,↓reduceIte,true_and]
      split_ifs <;> simp [mul_assoc]
    simp [h₁]

end IsoComm.Coloring
