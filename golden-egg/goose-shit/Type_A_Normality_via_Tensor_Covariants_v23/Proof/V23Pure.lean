import Proof.V23SymPower

/-! # Evaluation of a linear map on a symmetric pure tensor -/

noncomputable section
namespace IsoComm.V23.Tensors
open V19.Evaluation Cov Matrix TensorProduct
open scoped TensorProduct
variable {n m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

def constantPower (m : ℕ) (v : Standard n) : Sym n m :=
  SymmetricPower.tprod ℂ (fun _ => v)

lemma on_power (f : Sym n m →ₗ[ℂ] Target n m A) (v : Standard n) (r : Word n m) :
    components n m A (f (constantPower m v)) r =
      onPure (encode (f.comp (projection n m))) (fun i => algebraMap ℂ A (v i)) r := by
  change components n m A ((f.comp (projection n m)) (⨂ₜ[ℂ] (_ : Fin m), v)) r = _
  rw [← (words n m).sum_repr (⨂ₜ[ℂ] (_ : Fin m), v)]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,word_tprod,
    onPure,Matrix.mulVec,dotProduct,pureWord,encode_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.smul_def,map_prod,mul_comm]

/-- Every element of the coefficient algebra occurs in the same word
coordinate of the matrix and the linear map models. -/
theorem entries_eq (ρ : Cov.Action n ℂ A) :
    Cov.entries ρ = {x : A | ∃ (m : ℕ) (f : maps ρ m) (r s : Word n m),
      components n m A (f.val (words n m s)) r = x} := by
  ext x
  constructor
  · rintro ⟨m,T,r,s,rfl⟩
    obtain ⟨f,rfl⟩ := (matrixModel ρ m).surjective T
    exact ⟨m,f,r,s,rfl⟩
  · rintro ⟨m,f,r,s,rfl⟩
    exact ⟨m,matrixModel ρ m f,r,s,rfl⟩

end IsoComm.V23.Tensors
