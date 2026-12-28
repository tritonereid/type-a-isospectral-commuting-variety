import Proof.V23Surject

/-!
# Final reduction in Section 5

The comparison yields surjectivity. Each value of the last differential
lifts to a finite sum of insertions. Entry spanning and induction on the
order then descend the entries to the original coordinate ring.
-/
noncomputable section
namespace IsoComm.V23.Last
open V19 V19.Cx V19.Hilb V19.Hilb.Compare V19.Hyper Cov Coloring Tensors
open CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped TensorProduct Classical
attribute [local instance] HasDerivedCategory.standard V19.normAlg V19.normMod Tensors.normGroup Tensors.normMonoid
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 60000
variable {n m : ℕ}

lemma insertions (F : Raw n m) :
    V19.diag n m (matrix (pack n Finset.univ F)) ∈
      Submodule.map (V19.diag n m) (pieces n m) := by
  have hh : V19.diag n m (matrix (pack n Finset.univ F)) =
      (collect n m F).val :=
    (congrArg (fun z : cov n m => z.val) ((overPlane n m).apply_symm_apply
      (table n m (pack n Finset.univ F)))).trans
        (congrArg Subtype.val (table_pack F))
  rw [hh]
  change (∑ σ, V19.graph σ (F σ)) ∈ _
  exact Submodule.sum_mem _ (fun σ _ => graph_lift' σ (F σ))

lemma matrix_insertion (x : last n m) : matrix x ∈ pieces n m := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ x
  obtain ⟨T,hT,he⟩ := insertions F
  exact V19.diag_injective n m he ▸ hT

/-- Every value of the last differential is a finite sum of insertions
of the commuting pair's monomials in lower-order covariants. -/
theorem last_insert (x : term n (m+1) m) :
    ∃ y, lastMap (X_equivariant n) (Y_equivariant n) m y =
      matrixModel (rho n) (m+1) (globalTop n (m+1) ((covCube n (m+1)).d m x)) :=
  matrix_insertion (topIso n (m+1) ((covCube n (m+1)).d m x))

theorem top_of_surj (h : Function.Surjective ((covCube n (m+1)).d m)) :
    Subsingleton (Top n m) := by
  apply (vanishing_iff (X_equivariant n) (Y_equivariant n) m).mpr
  intro T
  let f := (matrixModel (rho n) (m+1)).symm T
  obtain ⟨x,hx⟩ := h ((globalTop n (m+1)).symm f)
  obtain ⟨y,hy⟩ := last_insert x
  rw [hx,LinearEquiv.apply_symm_apply,show matrixModel (rho n) (m+1) f = T from
    (matrixModel (rho n) (m+1)).apply_symm_apply T] at hy
  exact ⟨y,hy⟩

theorem normal_of_comparisons
    (e : ∀ m : ℕ, image (C n (m+1)) ≅ image (T n (m+1))) :
    IsIntegrallyClosed (Coord n) :=
  normal_of_top (V19.lemma13 n) fun m => top_of_surj (surjective_of_comparison (e m))

theorem normal_via_comparison (n : ℕ) : IsIntegrallyClosed (Coord n) :=
  normal_of_comparisons (fun m => Hilb.Compare.iso n (m+1))

end IsoComm.V23.Last
