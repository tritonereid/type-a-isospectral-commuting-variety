import Proof.V23KoszulBasic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-! # The Koszul complex is bounded with finite projective terms -/

noncomputable section
namespace IsoComm.V23.Koszul

variable (D ι M : Type) [CommRing D] [AddCommGroup M] [Module D M] [Fintype ι]

/-- Evaluating on a basis of the exterior power gives a finite direct
power of the coefficient module. -/
def formEquiv (q : ℕ) :
    (Module.Free.ChooseBasisIndex D (⋀[D]^q (ι → D)) → M) ≃ₗ[D] Form D ι M q :=
  ((Module.Free.chooseBasis D (⋀[D]^q (ι → D))).constr D).trans
    exteriorPower.alternatingMapLinearEquiv.symm

lemma form_finite [Module.Finite D M] (q : ℕ) : Module.Finite D (Form D ι M q) :=
  Module.Finite.equiv (formEquiv D ι M q)

lemma form_projective [Module.Projective D M] (q : ℕ) :
    Module.Projective D (Form D ι M q) :=
  Module.Projective.of_equiv' (formEquiv D ι M q)

lemma bounded (q : ℕ) (hq : Fintype.card ι < q) :
    Subsingleton (Form D ι M q) := by
  have : Subsingleton (⋀[D]^q (ι → D)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt _ (Pi.basisFun D ι).span_eq q
      (by rwa [Nat.card_eq_fintype_card])
  apply (exteriorPower.alternatingMapLinearEquiv (R := D) (n := q)
    (M := ι → D) (N := M)).injective.subsingleton

end IsoComm.V23.Koszul
