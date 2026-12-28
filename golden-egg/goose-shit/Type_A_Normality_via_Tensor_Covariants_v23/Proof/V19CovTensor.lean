import Proof.V19CovSymmetric
/-!
# Tensor products of one-slot operators

Restriction of tensor products, composition, and pure-vector evaluation in
the word bases. Column averaging on vectors with equal inputs is unchanged.
-/
noncomputable section
namespace IsoComm.V19.Evaluation
open Matrix Cov Diag Equiv MvPolynomial
variable {n m : ℕ}

section General
variable {N : Type} [CommRing N]

def tensor (A : Fin m → Mat n N) : Tensor n m N :=
  Matrix.of fun r s => ∏ i, A i (r i) (s i)

lemma tensor_mul (A B : Fin m → Mat n N) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext r s
  simp only [Matrix.mul_apply,tensor,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => A i (r i) k * B i k (s i))).symm

def pureWord (v : Fin n → N) (r : Word n m) : N := ∏ i, v (r i)

def onPure (T : Tensor n m N) (v : Fin n → N) : Word n m → N :=
  T.mulVec (pureWord v)

lemma onPure_tensor (A : Fin m → Mat n N) (v : Fin n → N) (r : Word n m) :
    onPure (tensor A) v r = ∏ i, (A i).mulVec v (r i) := by
  simp only [onPure,mulVec,dotProduct,tensor,Matrix.of_apply,pureWord,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => A i (r i) k * v k)).symm

variable [Algebra ℂ N] {ρ : Action n ℂ N}

lemma tensor_equivariant {A : Fin m → Mat n N} (hA : ∀ i, Equivariant ρ (A i)) :
    tensor A ∈ space ρ m := by
  intro g
  have he : (ρ g).mapMatrix (tensor A) = tensor (fun i => (ρ g).mapMatrix (A i)) := by
    ext r s
    exact map_prod (ρ g) (fun i => A i (r i) (s i)) Finset.univ
  let L := fun _ : Fin m => (algebraMap ℂ N).mapMatrix g.val
  change tensor L * _ = _ * tensor L
  rw [he,tensor_mul,tensor_mul]
  exact congrArg tensor (funext fun i => hA i g)

lemma compose_mem {T S : Tensor n m N} (hT : T ∈ space ρ m) (hS : S ∈ space ρ m) :
    T * S ∈ space ρ m := by
  intro g
  rw [map_mul,← Matrix.mul_assoc,hT g,Matrix.mul_assoc,hS g,Matrix.mul_assoc]

lemma unit_mem (ρ : Action n ℂ N) (m : ℕ) : (1 : Tensor n m N) ∈ space ρ m := by
  intro g
  rw [map_one,mul_one,one_mul]

def compose (T S : space ρ m) : space ρ m :=
  ⟨T.val * S.val,compose_mem T.property S.property⟩

lemma onPure_perm (σ : Perm (Fin m)) (T : space ρ m) (v : Fin n → N) :
    onPure (permIn σ T).val v = onPure T.val v := by
  funext r
  have h (s : Word n m) : pureWord v (wordPerm n σ s) = pureWord v s :=
    Equiv.prod_comp σ (fun j => v (s j))
  change (∑ s, T.val r (s ∘ σ) * pureWord v s) = ∑ s, T.val r s * pureWord v s
  conv_rhs => rw [← Equiv.sum_comp (wordPerm n σ)]
  exact Finset.sum_congr rfl fun _ _ => by rw [h]; rfl

end General
end IsoComm.V19.Evaluation
