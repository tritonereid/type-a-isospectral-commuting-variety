import Proof.V19CovEdgeSplit

/-!
# The obstruction with geometric target

This and `cov_edge` are the two directions of the trace detection
argument in Proposition 5.1.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx CategoryTheory DerivedCategory Hyper
open scoped Classical
attribute [local instance] HasDerivedCategory.standard

theorem twist_edge_aux {n m : ℕ} (J : Finset (Fin n)) (N : ModuleCat.{0} (R n m)) (r : ℕ)
    (hs : ∀ p ∈ Module.support (R n m) N, r ≤ (PrimeStratum p.asIdeal).rank)
    (f : (singleFunctor _ (r : ℤ)).obj N ⟶ image (twist m J).complex)
    (h : ∀ H : R n m,
      f ≫ imageMap (Cech.cochainMap (inputQ J H) ≫ ∑ τ : Orderings m, Cech.cochainMap (inputS J τ)) = 0) :
    f = 0 :=
  Edge.split_nat _ N r (Edge.twist_test J) (fun j _ => Edge.twist_depth N hs J j)
    (Procesi.generator n m) (Edge.contract J) (Edge.split_twist J m) f h

theorem twist_edge {n m : ℕ} (N : ModuleCat.{0} (R n m)) (r : ℕ)
    (hs : ∀ p ∈ Module.support (R n m) N, r ≤ (PrimeStratum p.asIdeal).rank)
    (f : (singleFunctor _ (r : ℤ)).obj N ⟶ image (twist m (Finset.univ : Finset (Fin n))).complex)
    (h : ∀ H : R n m, f ≫ imageMap (Cech.cochainMap (inputQ Finset.univ H) ≫
      ∑ τ : Orderings m, Cech.cochainMap (inputS Finset.univ τ)) = 0) : f = 0 :=
  twist_edge_aux Finset.univ N r hs f h

end IsoComm.V19.Hilb
