import Proof.V23Reindex

/-! # Rank and support after exchanging the two lists of plane points -/

noncomputable section
namespace IsoComm.V23.Symmetric
open V19 V19.Stratum V19.Hilb V19.Hilb.Incidence V19.Cx V19.Hyper
open CategoryTheory DerivedCategory MvPolynomial Reindex
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

lemma move_label (p : PrimeSpectrum (R n m)) (u v : Label m n) :
    (PrimeStratum (Reindex.move (switch n m) p).asIdeal).label u =
      (PrimeStratum (Reindex.move (switch n m) p).asIdeal).label v ↔
    (PrimeStratum p.asIdeal).swap.label u = (PrimeStratum p.asIdeal).swap.label v := by
  have h (i : Label m n) : (PrimeStratum p.asIdeal).swap.label i =
      (PrimeStratum p.asIdeal).label i.swap := by cases i <;> rfl
  have hX (i : Label m n) : (switch n m).symm (X (varX i)) = X (varX i.swap) := by
    cases i <;> exact rename_X _ _
  have hY (i : Label m n) : (switch n m).symm (X (varY i)) = X (varY i.swap) := by
    cases i <;> exact rename_X _ _
  rw [h,h]
  simp only [label_residue,residue,Prod.mk.injEq,Ideal.Quotient.eq]
  change ((switch n m).symm (_ - _) ∈ p.asIdeal ∧
      (switch n m).symm (_ - _) ∈ p.asIdeal) ↔ _
  rw [map_sub,map_sub,hX,hX,hY,hY]

lemma move_rank (p : PrimeSpectrum (R n m)) :
    (PrimeStratum (Reindex.move (switch n m) p).asIdeal).rank = (PrimeStratum p.asIdeal).rank := by
  rw [← (PrimeStratum p.asIdeal).swap_rank]
  refine le_antisymm (rank_mono _ ((diagonal_le_diagonal _ _).mpr ?_))
    (rank_mono _ ((diagonal_le_diagonal _ _).mpr ?_))
  · exact fun u v => (move_label p u v).mp
  · exact fun u v => (move_label p u v).mpr

abbrev P (n m : ℕ) := (polyCube n m).complex
abbrev plainSwap (n m : ℕ) := (plain n (Finset.univ : Finset (Fin m))).complex
abbrev G (n m : ℕ) := Reindex.change (switch n m) (plainSwap n m)

theorem supportG (i : ℕ) (hi : 0 < i) :
    ∀ p ∈ Module.support (R n m) (Hyper.H (G n m) i),
      i + 2 ≤ (PrimeStratum p.asIdeal).rank := by
  intro p hp
  rw [← move_rank p]
  exact Edge.plain_support (n := m) (m := n) i hi (Reindex.move (switch n m) p)
    (Reindex.support (switch n m) p (Hyper.H (G n m) i) (Hyper.H (plainSwap n m) i)
    (cohomology (switch n m) (plainSwap n m) i) hp)

theorem leG (n m : ℕ) : (image (G n m)).IsLE (count m n) := by
  apply le_image
  intro i hi
  exact (res (switch n m)).map_isZero
    (show CategoryTheory.Limits.IsZero ((plainSwap n m).X i) from
      ModuleCat.isZero_iff_subsingleton.mpr
        (subsingleton_above (plain n (Finset.univ : Finset (Fin m))).cube (i+1) (by omega)))

end IsoComm.V23.Symmetric
