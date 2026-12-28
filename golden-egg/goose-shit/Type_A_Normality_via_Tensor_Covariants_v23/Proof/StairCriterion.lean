import Proof.StairEliminate
import Proof.StairZero
import Proof.StairBasis
import Proof.Polarization
import Proof.Multilinear

/-!
# A triangular criterion for Theorem 1.1

The vanishing order along each pair is measured by crossings in a
balanced path. The two-sided elimination on the segment with no first
coordinates is unconditional.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ}

theorem no_first_coordinates {S : Finset (Idx n m)} {F : Idx n m → Y n}
    (hp : PairDivisible d (poly S F)) (hs : ∀ z ∈ S, ∀ i, degree z.2 i = d)
    (hz : ∀ z ∈ S, z.1 = 0) : Generated d (poly S F) := by
  refine eliminate (B := fun z => z.1 = 0) ?_ ?_ hp hs hz
  · intro a z h hl
    rcases hl with ⟨i,hi,_⟩|⟨he,_⟩
    · rw [ht_lt,h] at hi
      exact (Nat.not_lt_zero _ hi).elim
    exact he.trans h
  · rintro ⟨x,c⟩ hx hc
    change x = 0 at hx
    subst x
    exact realize_zero hc

theorem interpolation_of_realize
    (h : ∀ a : Idx n (n*d), (∀ i, degree a.2 i = d) → Realize d a) (r : ℕ) :
    Interpolation n r d := by
  apply interpolation_of_polar n d _ r
  intro P hw hp hr
  obtain ⟨S,F,hs,rfl⟩ := poly_exists hw hr
  exact eliminate (B := fun _ => True) (fun _ _ _ _ => trivial) (fun a _ => h a)
    hp hs (fun _ _ => trivial)

theorem theorem11_of_realize
    (h : ∀ n, 3 < n → ∀ d, 2 ≤ d → ∀ a : Idx n (n*d),
      (∀ i, degree a.2 i = d) → (¬ ∀ i j, a.1 i = a.1 j) → Realize d a) :
    Theorem11 := by
  apply theorem11_of_higher
  intro n hn d
  apply interpolation_of_realize
  intro a hc
  by_cases hx : ∀ i j, a.1 i = a.1 j
  · exact realize_constant hc hx
  exact h _ (by omega) _ (by omega) a hc hx

end IsoComm.Chart.Stair
