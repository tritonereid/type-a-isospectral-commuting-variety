import Proof.V19CxOpIdeal
import Proof.V19CxDual
import Proof.V19CxContraction

/-!
# Realizing the twisted tensor product by rational operators
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}


abbrev Twisted (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :=
  U S ⊗[base n m S] (Dual S ⊗[base n m S] BaseTensor S J)

def identify (hS : S.Nonempty) (J : Finset (Fin n)) :
    Twisted S J ≃ₗ[base n m S] IdealHom S J := by
  have := Procesi.finite hS
  have := Procesi.projective hS
  exact contract ((pullTensor hS J).restrictScalars (base n m S))

lemma identify_tmul (hS : S.Nonempty) (J : Finset (Fin n))
    (x : U S) (f : Dual S) (y : BaseTensor S J) (z : U S) :
    identify hS J (x ⊗ₜ[base n m S] (f ⊗ₜ[base n m S] y)) z =
      f z • pullTensor hS J (x ⊗ₜ[base n m S] y) := by
  have := Procesi.finite hS
  have := Procesi.projective hS
  exact contract_tmul ((pullTensor hS J).restrictScalars (base n m S)) x f y z

def twistedEquiv (hS : S.Nonempty) (J : Finset (Fin n)) : Twisted S J ≃ operators S J :=
  (identify hS J).toEquiv.trans (realize S J)

lemma twisted_apply (hS : S.Nonempty) (J : Finset (Fin n))
    (x : U S) (f : Dual S) (y : BaseTensor S J) (z : U S) :
    applyOp (twistedEquiv hS J (x ⊗ₜ[base n m S] (f ⊗ₜ[base n m S] y))).val z.val =
      (f z).val * (x.val * (baseTensor hS J y).val.val) := by
  change applyOp (realize S J (identify hS J _)).val z.val = _
  rw [realize_apply,identify_tmul]
  change (f z).val * (pullTensor hS J (x ⊗ₜ[base n m S] y)).val.val = _
  rw [pullTensor_tmul]
  rfl

lemma twisted_add (hS : S.Nonempty) (J : Finset (Fin n)) (x y : Twisted S J) :
    twistedEquiv hS J (x+y) = twistedEquiv hS J x + twistedEquiv hS J y := by
  change realize S J (identify hS J (x+y)) = _
  rw [map_add,realize_add]
  rfl

end IsoComm.V19.Hilb.External

