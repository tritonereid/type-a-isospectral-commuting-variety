import Proof.V19DepthCurveDiagonal

/-! # The x-chart transition section on a basic ordered open -/

noncomputable section
namespace IsoComm.V19.Hilb.Curve
variable {n m : ℕ}

def ratioAt {S : Finset (Fin (count n m))} (a : ↥S) : U S :=
  ⟨ratio (powers m) (index n m a.val),ratio_mem _ a.property⟩

def ratioX (a : Fin (count n m)) : U {a} :=
  ratioAt (S:={a}) ⟨a,Finset.mem_singleton_self _⟩

lemma ratioX_val (a : Fin (count n m)) :
    (ratioX a).val = ratio (powers m) (index n m a) := rfl

end IsoComm.V19.Hilb.Curve
