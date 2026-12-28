import Proof.Polygraph
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Diagonal strata, ranks and incidence counts

A stratum is determined by the equality pattern of two lists in an arbitrary
label set. In particular, labels may be pairs of residue classes at any prime.
We work with half codimensions, i.e. numbers of independent point equalities.
-/

noncomputable section
namespace IsoComm.V19
open MvPolynomial Coloring

structure Stratum (n m : ℕ) (α : Type*) where
  z : Fin n → α
  p : Fin m → α

variable {n m : ℕ}

def PrimeStratum (P : Ideal (TestPoly n m)) :
    Stratum n m ((TestPoly n m ⧸ P) × (TestPoly n m ⧸ P)) where
  z i := (Ideal.Quotient.mk P (X (.inl (.inl i))), Ideal.Quotient.mk P (X (.inl (.inr i))))
  p k := (Ideal.Quotient.mk P (X (.inr (.inl k))), Ideal.Quotient.mk P (X (.inr (.inr k))))

namespace Stratum
variable {α : Type*} (s : Stratum n m α)

def swap : Stratum m n α := ⟨s.p,s.z⟩
@[simp] lemma swap_swap : s.swap.swap = s := rfl

variable [DecidableEq α]

def zs := Finset.univ.image s.z
def ps := Finset.univ.image s.p
def points := s.zs ∪ s.ps
def rank := n + m - s.points.card
def hits := Finset.univ.filter fun k => s.p k ∈ s.zs
def pfiber := m - s.ps.card
def zfiber := n - s.zs.card

@[simp] lemma mem_zs (x : α) : x ∈ s.zs ↔ ∃ i, s.z i = x := by simp [zs]
@[simp] lemma mem_ps (x : α) : x ∈ s.ps ↔ ∃ k, s.p k = x := by simp [ps]
@[simp] lemma mem_hits (k : Fin m) : k ∈ s.hits ↔ ∃ i, s.z i = s.p k := by simp [hits]

@[simp] lemma swap_rank : s.swap.rank = s.rank := by
  simp only [rank, points, zs, ps, swap, Finset.union_comm, Nat.add_comm]

lemma zs_card : s.zs.card ≤ n := by
  simpa [zs] using Finset.card_image_le (f := s.z) (s := Finset.univ)

lemma ps_card : s.ps.card ≤ m := s.swap.zs_card
lemma points_card : s.points.card ≤ n + m :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add s.zs_card s.ps_card)

lemma compl_image : s.hitsᶜ.image s.p = s.ps \ s.zs := by
  ext x
  simp only [Finset.mem_image,Finset.mem_compl,Finset.mem_sdiff,s.mem_ps,hits,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,h,rfl⟩
    exact ⟨⟨k,rfl⟩,h⟩
  · rintro ⟨⟨k,rfl⟩,h⟩
    exact ⟨k,h,rfl⟩

lemma point_split : s.points.card = s.zs.card + (s.hitsᶜ.image s.p).card := by
  rw [s.compl_image, Nat.add_comm, Finset.card_sdiff_add_card,points,Finset.union_comm]

lemma hit_split : s.hits.card + s.hitsᶜ.card = m := by
  simp

lemma rank_split :
    s.rank = s.hits.card + s.zfiber + (s.hitsᶜ.card - (s.hitsᶜ.image s.p).card) := by
  have hx := s.hit_split
  have hz := s.zs_card
  have hp : (s.hitsᶜ.image s.p).card ≤ s.hitsᶜ.card := Finset.card_image_le
  rw [rank,s.point_split,zfiber]
  omega

lemma hits_le : s.hits.card ≤ s.rank := by rw [s.rank_split]; omega

lemma z_injective (h : s.hits.card = s.rank) : Function.Injective s.z := by
  have hz := s.zs_card
  rw [s.rank_split,zfiber] at h
  have he : s.zs.card = n := by omega
  have hi : Set.InjOn s.z ↑(Finset.univ : Finset (Fin n)) :=
    Finset.card_image_iff.mp (by simpa [zs] using he)
  simpa using hi

lemma p_injective (h : s.hits.card = s.rank) : Set.InjOn s.p ↑s.hitsᶜ := by
  have hp : (s.hitsᶜ.image s.p).card ≤ s.hitsᶜ.card := Finset.card_image_le
  rw [s.rank_split] at h
  exact Finset.card_image_iff.mp (by omega)

lemma hits_pos (h : ∃ k i, s.p k = s.z i) : 0 < s.hits.card := by
  obtain ⟨k,i,he⟩ := h
  exact Finset.card_pos.mpr ⟨k,(s.mem_hits k).mpr ⟨i,he.symm⟩⟩

/-- Equation (7), given the fiber formula (4). The second summand is the
number of labels i for which the universal ideal may be proper. -/
theorem inequality7 : s.pfiber + s.swap.hits.card ≤ s.rank := by
  rw [← s.swap_rank,s.swap.rank_split]
  change s.pfiber + _ ≤ _ + s.pfiber + _
  omega

lemma fiber_lt (h : ∃ k i, s.p k = s.z i) : s.pfiber < s.rank := by
  obtain ⟨k,i,he⟩ := h
  have h1 := s.swap.hits_pos ⟨i,k,he.symm⟩
  have h2 := s.inequality7
  omega

end Stratum
end IsoComm.V19
