import Proof.V19DepthOpen
import Proof.V19DepthNorm
import Proof.V19DepthStalk
import Proof.V19CovFlat
import Proof.V19CxSlots

/-!
# Ext-depth of degree terms in terms of the decomposition of Lemma 2.4

The flatness input is proved by the chart and Reynolds arguments, so the
only interface parameter is the change of coordinates identifying a face
with the sum of polynomially extended covariants.
-/

noncomputable section
namespace IsoComm.V19
open Chart.Row Cx Coloring TensorProduct
open scoped Classical

theorem cov_flat (n d : ℕ) : Module.Flat (Y n) (cov n d) :=
  have := Depth.flat_norm n
  flat_cov n d

namespace Stratum
variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)

theorem depth_of_decomposition (d : ℕ) (x : Ambient n m) (hx : x ∈ s.locus)
    (e : ∀ E : Cell m d,
      Face n E.val ≃ₗ[Free n E.val] (Choice E.val → Free n E.val ⊗[Coeff n] cov n E.val.card))
    {J : Ideal (Localization.AtPrime x.asIdeal)} (hJ : s.stalkIdeal x.asIdeal ≤ J) :
    (s.bound d : ℕ∞) ≤ Depth.stalkDepth x.asIdeal J (term n m d) := by
  have : ∀ E : Cell m d, Module.Flat (Y n) (cov n E.val.card) := fun _ => cov_flat n _
  apply s.term_depth x.asIdeal (I:=fun E : Cell m d => Choice E.val)
    (M:=fun E => ↥(cov n E.val.card)) _ e hJ
  exact (show (PrimeStratum x.asIdeal).diagonal = s.diagonal from hx).le

end Stratum
end IsoComm.V19
