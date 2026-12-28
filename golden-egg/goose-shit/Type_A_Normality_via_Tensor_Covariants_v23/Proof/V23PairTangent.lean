import Proof.V19DepthDimAffine

/-! # Tangent bound on the product of two charts -/
noncomputable section
namespace IsoComm.V23.Pair
open scoped Classical TensorProduct
open Algebra Module
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 750000
variable (k A B L : Type) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Field L] [Algebra k L] [Algebra (A ⊗[k] B) L]

theorem tangent (a b : ℕ)
    (hA : ∀ [Algebra A L], Module.Finite L (Derivation k A L) ∧ finrank L (Derivation k A L) ≤ a)
    (hB : ∀ [Algebra B L], Module.Finite L (Derivation k B L) ∧ finrank L (Derivation k B L) ≤ b) :
    Module.Finite L (Derivation k (A ⊗[k] B) L) ∧
    finrank L (Derivation k (A ⊗[k] B) L) ≤ a+b := by
  let D := A ⊗[k] B
  let : Algebra B D := Algebra.TensorProduct.rightAlgebra
  let : Algebra A L := ((algebraMap D L).comp (algebraMap A D)).toAlgebra
  let : Algebra B L := ((algebraMap D L).comp (algebraMap B D)).toAlgebra
  have : IsScalarTower A D L := .of_algebraMap_eq fun x => rfl
  have : IsScalarTower B D L := .of_algebraMap_eq fun x => rfl
  let T : Derivation k D L →ₗ[L] Derivation k A L × Derivation k B L :=
    { toFun := fun d => (d.compAlgebraMap A, d.compAlgebraMap B)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro d hd
    have ha (x : A) : d (x ⊗ₜ[k] (1:B)) = 0 := DFunLike.congr_fun (congrArg Prod.fst hd) x
    have hb (y : B) : d ((1:A) ⊗ₜ[k] y) = 0 := DFunLike.congr_fun (congrArg Prod.snd hd) y
    ext z
    change d z = 0
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,hx,hy,add_zero]
    | tmul x y =>
      have e : x ⊗ₜ[k] y = (x ⊗ₜ[k] (1:B)) * ((1:A) ⊗ₜ[k] y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
      rw [e,d.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  have := hA.1
  have := hB.1
  refine ⟨Module.Finite.of_injective T hi,(LinearMap.finrank_le_finrank_of_injective hi).trans ?_⟩
  rw [Module.finrank_prod]
  exact add_le_add hA.2 hB.2

end IsoComm.V23.Pair
