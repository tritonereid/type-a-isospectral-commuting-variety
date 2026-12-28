import Proof.V19CovCap
import Proof.V19CovCut

/-!
# Restriction of arbitrary tensors and its behavior under contraction

No equivariance is required for specialization of one entry. The diagonal table
of a constant permutation is the undecorated graph, and the two contractions
are the corresponding weighted partial traces.
-/
noncomputable section
namespace IsoComm.V19.FFT
open Chart.Row Coloring Diag Cov Equiv MvPolynomial Matrix Reynolds
variable {n m : ℕ}

local instance normAlg (n : ℕ) : Algebra ℂ (Norm n) := (Norm n).algebra'
local instance normMod (n : ℕ) : Module ℂ (Norm n) := Algebra.toModule

def restrictEntry (n : ℕ) : Norm n →ₐ[ℂ] Coeff n where
  toFun t := (base_coeff (base_specialization t)).choose
  map_one' := coeff_ext fun p => by
    rw [(base_coeff (base_specialization (1 : Norm n))).choose_spec p,map_one,map_one]
  map_zero' := coeff_ext fun p => by
    rw [(base_coeff (base_specialization (0 : Norm n))).choose_spec p,map_zero,map_zero]
  map_mul' t u := coeff_ext fun p => by
    rw [(base_coeff (base_specialization (t*u))).choose_spec p,map_mul,map_mul,
      (base_coeff (base_specialization t)).choose_spec p,
      (base_coeff (base_specialization u)).choose_spec p]
  map_add' t u := coeff_ext fun p => by
    rw [(base_coeff (base_specialization (t+u))).choose_spec p,map_add,map_add,
      (base_coeff (base_specialization t)).choose_spec p,
      (base_coeff (base_specialization u)).choose_spec p]
  commutes' c := coeff_ext fun p => by
    rw [(base_coeff (base_specialization (algebraMap ℂ (Norm n) c))).choose_spec p,
      AlgHom.commutes]
    exact (eval_C c).symm

lemma restrict_eval (p : Param n) (t : Norm n) :
    eval (Sum.elim p.2.1 p.2.2) (restrictEntry n t) = atPoint p t :=
  (base_coeff (base_specialization t)).choose_spec p

lemma restrict_eigen (P : Coeff n) : restrictEntry n (eigenMap n P) = P :=
  coeff_ext fun p => (restrict_eval p _).trans (eigen_eval _ p)

def table (n m : ℕ) : Tensor n m (Norm n) →ₗ[ℂ] Entries n m where
  toFun T r s := restrictEntry n (T r s)
  map_add' T U := funext fun r => funext fun s => map_add _ (T r s) (U r s)
  map_smul' c T := funext fun r => funext fun s => map_smul _ c (T r s)

lemma table_apply (T : Tensor n m (Norm n)) (r s : Word n m) :
    table n m T r s = restrictEntry n (T r s) := rfl

lemma table_diag (T : TensorCov n m) : table n m T.val = V19.diag n m T :=
  rep_unique (fun _ _ p => restrict_eval p _) (diag_rep T)

def bound (n m : ℕ) : Submodule ℂ (Tensor n m (Norm n)) :=
  (built n m).comap (table n m)

lemma table_const (σ : Perm (Fin m)) :
    table n m (includeTensor (Norm n) (Weyl.place n σ)) = graph σ 1 := by
  funext r s
  rw [table_apply,includeTensor_apply,AlgHom.commutes,Weyl.place_apply,graph]
  split_ifs <;> simp

lemma bound_const (T : Tensor n m ℂ) (hT : T ∈ Weyl.span n m) :
    includeTensor (Norm n) T ∈ bound n m := by
  unfold Weyl.span at hT
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨σ,rfl⟩ := hT
    rw [bound,Submodule.mem_comap,table_const]
    exact graph_built _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

lemma table_scale (c : Norm n) (T : Tensor n m (Norm n)) :
    table n m (scale c T) = restrictEntry n c • table n m T :=
  funext fun r => funext fun s => map_mul (restrictEntry n) c (T r s)

lemma bound_scale (c : Norm n) (T : Tensor n m (Norm n)) (hT : T ∈ bound n m) :
    scale c T ∈ bound n m := by
  rw [bound,Submodule.mem_comap,table_scale]
  exact built_smul _ hT

def universal (n : ℕ) (b : Bool) : Mat n (Norm n) :=
  if b then Ynorm n else Xnorm n

lemma universal_equivariant (n : ℕ) (b : Bool) : Equivariant (rho n) (universal n b) := by
  cases b
  · exact X_equivariant n
  · exact Y_equivariant n

lemma universal_entry (b : Bool) (i j : Fin n) :
    restrictEntry n (universal n b j i) = if j = i then X (index b i) else 0 := by
  apply coeff_ext
  intro p
  rw [restrict_eval]
  change (atPoint p).mapMatrix (universal n b) j i = _
  cases b
  · change (atPoint p).mapMatrix (Xnorm n) j i = _
    rw [view_x]; by_cases h : j = i <;> simp [index,h]
  · change (atPoint p).mapMatrix (Ynorm n) j i = _
    rw [view_y]; by_cases h : j = i <;> simp [index,h]

lemma table_cap (b : Bool) (T : Tensor n (m+1) (Norm n)) :
    table n m (capLin (universal n b) T) = cut b (table n (m+1) T) := by
  funext r s
  change restrictEntry n (cap (universal n b) T r s) = _
  rw [cap_apply,map_sum,cut]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_sum,map_mul,universal_entry,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,table_apply]

lemma bound_cap (b : Bool) (T : Tensor n (m+1) (Norm n)) (hT : T ∈ bound n (m+1)) :
    capLin (universal n b) T ∈ bound n m := by
  rw [bound,Submodule.mem_comap,table_cap]
  exact cut_built _ hT

end IsoComm.V19.FFT
