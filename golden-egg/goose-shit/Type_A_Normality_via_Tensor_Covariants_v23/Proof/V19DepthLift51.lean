import Proof.V19DepthZero51
import Proof.V19DepthObstruction
import Proof.V19DepthImageBounds
import Proof.V19CovSupport

/-! # Both equivariant extensions in the derived comparison -/

noncomputable section
namespace IsoComm.V19.Hilb.Compare
open Cx CategoryTheory CategoryTheory.Limits DerivedCategory Hyper Incidence
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

open Postnikov

lemma cc [NeZero n] : Separated (image (C n m)) (image (C n m)) m :=
  fun i hi _ => Edge.cov_lower (Hyper.H (C n m) i) (Edge.cov_support i hi) i (by omega)

lemma ct : Separated (image (C n m)) (image (T n m)) m :=
  fun i hi _ => Edge.twist_lower (Hyper.H (C n m) i) (Edge.cov_support i hi)
    Finset.univ i (by omega)

abbrev cs (n : ℕ) (τ : Orderings m) : C n m ⟶ C n m := (permute n τ).map
abbrev ts (n : ℕ) (τ : Orderings m) : T n m ⟶ T n m :=
  Cech.cochainMap (inputS Finset.univ τ)

lemma forward (n m : ℕ) :
    Unobstructed (cAct (n := n) (m := m)) tAct m := by
  intro i hi _ z hz
  apply twist_edge (Hyper.H (C n m) i) (i+1) (Edge.cov_support i hi) z
  intro p
  apply test_zero (cs n) (ts n) (ca (.inl p)) (ta (.inl p)) z
  · exact Edge.twist_lower _ (Edge.cov_trace_support i hi) Finset.univ _ (by omega)
  · exact fun j => hz (.inr j)
  · exact hz (.inl p)

lemma tt : Separated (image (T n m)) (image (T n m)) (count n m) :=
  fun i hi _ => Edge.twist_lower (Hyper.H (T n m) i) (Edge.twist_support i hi)
    Finset.univ i (by omega)

lemma tc [NeZero n] : Separated (image (T n m)) (image (C n m)) (count n m) :=
  fun i hi _ => Edge.cov_lower (Hyper.H (T n m) i) (Edge.twist_support i hi) i (by omega)

lemma backward (n m : ℕ) [NeZero n] :
    Unobstructed (tAct (n := n) (m := m)) cAct (count n m) := by
  intro i hi _ z hz
  apply cov_edge (Hyper.H (T n m) i) (i+1) (Edge.twist_support i hi)
    (Edge.twist_injective i hi) z
  intro p
  apply test_zero (ts n) (cs n) (ta (.inl p)) (ca (.inl p)) z
  · exact Edge.cov_lower _ (Edge.twist_trace_support i hi) _ (by omega)
  · exact fun j => hz (.inr j)
  · exact hz (.inl p)

end IsoComm.V19.Hilb.Compare
