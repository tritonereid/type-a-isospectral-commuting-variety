import Proof.V19CovReesProj
import Proof.V19CovReesEmbed

/-!
# Projectivity of the second projection in Theorem 3.2

Here projectivity is exhibited by a closed embedding into the finite
projective space of maximal minors over the space of ordered points.
-/

noncomputable section
namespace IsoComm.V19.Hilb.OrderedProj
open AlgebraicGeometry CategoryTheory
open scoped Classical

def placement (n m : ℕ) : scheme n m ⟶ Rees.space (Fin (count n m)) (R n m) :=
  Rees.embedding (span_minor n m)

instance placement_closed (n m : ℕ) : IsClosedImmersion (placement n m) :=
  Rees.closed_embedding (span_minor n m)

lemma placement_over (n m : ℕ) :
    placement n m ≫ Rees.projection (Fin (count n m)) (R n m) = pr₂ n m :=
  Rees.embedding_projection (span_minor n m)

theorem projective (n m : ℕ) :
    ∃ i : scheme n m ⟶ Rees.space (Fin (count n m)) (R n m),
      IsClosedImmersion i ∧ i ≫ Rees.projection (Fin (count n m)) (R n m) = pr₂ n m :=
  ⟨placement n m, placement_closed n m, placement_over n m⟩

end IsoComm.V19.Hilb.OrderedProj
