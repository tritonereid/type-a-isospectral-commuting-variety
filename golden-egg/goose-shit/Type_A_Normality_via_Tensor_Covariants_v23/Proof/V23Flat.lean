import Proof.V23Rank

/-! # Depth of the geometric complex after exchange of the two lists -/

noncomputable section
namespace IsoComm.V23.Symmetric
open V19 V19.Stratum V19.Hilb V19.Hilb.Incidence V19.Cx V19.Hyper
open CategoryTheory DerivedCategory Reindex
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
variable {n m r : ℕ}

lemma depth_chart (p : PrimeSpectrum (R n m)) (M : Type) [AddCommGroup M]
    [Module (B m n) M] [Module (R m n) M] [IsScalarTower (B m n) (R m n) M]
    [Module.Flat (B m n) M] :
    ((PrimeStratum p.asIdeal).rank : ℕ∞) ≤
      p.asIdeal.depth ((res (switch n m)).obj (ModuleCat.of (R m n) M)) := by
  let q := Reindex.move (switch n m) p
  let s := PrimeStratum q.asIdeal
  have hr := s.regular_of_byFlat M
  have hm : ∀ b ∈ s.equations.map (byMap m n), b ∈ q.asIdeal := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    exact prime_diagonal_le q.asIdeal (s.equations_mem hu)
  have h := Reindex.depth (switch n m) p (ModuleCat.of (R m n) M) _ hm hr
  rw [List.length_map,equations_length] at h
  rw [← move_rank p]
  exact h

lemma primeG (p : PrimeSpectrum (R n m)) (j : ℕ) :
    ((PrimeStratum p.asIdeal).rank : ℕ∞) ≤ p.asIdeal.depth ((G n m).X j) := by
  let L := plain n (Finset.univ : Finset (Fin m))
  apply Edge.flat_pi p.asIdeal (fun D : Cell (count m n) (j+1) =>
    ↥((res (switch n m)).obj (ModuleCat.of (R m n) ↥(L.part D.val))))
  intro D
  have hD : D.val.Nonempty := Finset.card_pos.mp (by rw [D.property]; omega)
  rw [Cech.Cover.part_eq _ hD]
  have := flat_sections D.val hD (Finset.univ : Finset (Fin m))
  exact depth_chart p (sections D.val Finset.univ)

theorem lowerG (N : ModuleCat.{0} (R n m))
    (hs : ∀ p ∈ Module.support (R n m) N, r ≤ (PrimeStratum p.asIdeal).rank)
    (a : ℤ) (ha : a < r) :
    Subsingleton ((singleFunctor _ a).obj N ⟶ image (G n m)) := by
  apply Edge.global_lower N _ _ a ha
  intro j
  apply Hull.depth_of_support
  intro p hp
  exact (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (hs p hp))).trans (primeG p j)

end IsoComm.V23.Symmetric
