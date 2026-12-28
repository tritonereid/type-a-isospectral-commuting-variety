import Proof.V19DepthOpenRees
import Proof.V19CovProjective

/-! # The geometry of the determinant correspondence in Theorem 3.2 -/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical

theorem projective (n m : ℕ) :
    ∃ e : ordered n m ⟶ Rees.space (Fin (count n m)) (R n m),
      IsClosedImmersion e ∧
      e ≫ Rees.projection (Fin (count n m)) (R n m) = pr₂ n m := by
  obtain ⟨i,hi,hp⟩ := OrderedProj.projective n m
  refine ⟨toProj n m ≫ i, inferInstance,?_⟩
  rw [Category.assoc,hp,toProj_pr₂]

/-- Smoothness of the Hilbert charts, finite flatness of the ordered
cover, and projectivity over the ordered plane. -/
theorem geometry32 (n m : ℕ) :
    AlgebraicGeometry.Smooth (structureMap n m) ∧
    IsFinite (pr₁ n m) ∧ Flat (pr₁ n m) ∧
    IsProper (pr₂ n m) ∧
    ∃ e : ordered n m ⟶ Rees.space (Fin (count n m)) (R n m),
      IsClosedImmersion e ∧
      e ≫ Rees.projection (Fin (count n m)) (R n m) = pr₂ n m :=
  ⟨smooth n m,finite n m,flat n m,proper n m,projective n m⟩

end IsoComm.V19.Hilb.Glued
