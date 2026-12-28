import Proof.SignCriterion
import Proof.WordDecomposition
import Proof.RowSingleton
import Proof.YTriple
import Proof.Corank

/-!
# Multilinear interpolation in every rank

Column degree one is unconditional for all numbers of rows and columns.
In particular every fixed coefficient field specialization compatible with
the polynomial pair equations leads to an expression by decorated determinants.

The proof of the main theorem now needs only determinant orders at least two
and ranks at least four.
-/

noncomputable section
namespace IsoComm.Chart

variable {n r : ℕ} {P : PolyR n r}

theorem multilinear_interpolation (n r : ℕ) : Interpolation n r 1 := by
  match n with
  | 0 => exact Block.interpolation_small r _ 0 (by decide)
  | 1 => exact Block.interpolation_small r _ 1 (by decide)
  | n+2 => exact Signs.interpolation (n := n) (r := r) invariant_decomp

theorem multilinear_iff : Generated 1 P ↔ Signs.Good P :=
  ⟨fun h => ⟨h.weight,h.pair⟩, fun h => multilinear_interpolation n r P h.weight h.pair⟩

theorem multilinear_iff_based (t : Fin r) :
    Based {t} P ↔ Signs.Good P ∧ ∀ k, pin k t P = 0 := by
  rw [based_singleton_iff (multilinear_interpolation n),multilinear_iff]

theorem multilinear_regular (n r : ℕ) : Row.YRegular n r 1 :=
  Row.interpolation_regular (multilinear_interpolation n r)

theorem multilinear_descend {z : Norm n} {Q : Poly n} (h : Cleared z 1 Q)
    (hw : MvPolynomial.IsWeightedHomogeneous (columnWeight n n) Q (fun _ => 1)) :
    ∃ a : Coord n, algebraMap (Coord n) (Norm n) a = z :=
  descend_of_generated h (multilinear_interpolation n n Q hw h.pair)

theorem theorem11_of_higher
    (h : ∀ n, 2 < n → ∀ d, Interpolation (n+1) n (d+2)) : Theorem11 :=
  theorem11_of_rectangular_interpolation (fun _ _ => multilinear_interpolation _ _) h

theorem theorem11_of_higher_triple
    (h : ∀ n, 2 < n → ∀ d, Row.Triple (n+1) n (d+2)) : Theorem11 := by
  suffices hi : ∀ n d, Interpolation n n d from fun n hn =>
    (main_iff_normal hn).mpr (normal_of_interpolation (hi n))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 3 with hs|hs
    · exact fun d => Block.interpolation_small n d n hs
    cases n with
    | zero => omega
    | succ n =>
      intro d
      induction d with
      | zero => exact interpolation_zero _ _
      | succ d hd =>
        cases d with
        | zero => exact multilinear_interpolation _ _
        | succ d =>
          apply Interpolation.succ_row _ hd
          exact interpolation_step (Nat.succ_pos _)
            (fun m hm => (ih m hm _).rows n) (h n (by omega) d).noSocle

end IsoComm.Chart
