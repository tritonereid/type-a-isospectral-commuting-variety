import Proof.V19CxWeights
import Proof.V19CovFiber

/-!
# Lemma 4.2, the upper bound on the two Hilbert transforms

At each prime the dimension estimate on the special fiber gives regular
affine weights of rank at most one more than that dimension. Contracting
the Čech complex with these weights gives the cohomological bound.
-/

noncomputable section
namespace IsoComm.V19.Hilb

variable {n m : ℕ}
open Cx
open scoped Classical

theorem small_weights (P : Ideal (R n m)) [P.IsPrime] : Shrink.Small P ((PrimeStratum P).pfiber+1) :=
  Shrink.small P fun i => fiber_dim_all P {i}

theorem plain_vanish (P : Ideal (R n m)) [P.IsPrime] (J : Finset (Fin n)) (a : ℕ)
    (ha : (PrimeStratum P).pfiber < a) : Subsingleton ((plain m J).H P.primeCompl a) :=
  (Shrink.regular_plain m J).vanish (small_weights P) (by omega) ha

theorem twist_vanish (P : Ideal (R n m)) [P.IsPrime] (J : Finset (Fin n)) (a : ℕ)
    (ha : (PrimeStratum P).pfiber < a) : Subsingleton ((twist m J).H P.primeCompl a) :=
  (Shrink.regular_twist m J).vanish (small_weights P) (by omega) ha

/-- The first assertion of Lemma 4.2, also valid with fewer spectator ideals. -/
theorem lemma42_transform (P : Ideal (R n m)) [P.IsPrime] (J : Finset (Fin n))
    (hmix : ∃ k i, (PrimeStratum P).p k = (PrimeStratum P).z i)
    (a : ℕ) (ha : (PrimeStratum P).rank ≤ a) :
    Subsingleton ((twist m J).H P.primeCompl a) :=
  twist_vanish P J a (lt_of_lt_of_le ((PrimeStratum P).fiber_lt hmix) ha)

end IsoComm.V19.Hilb
