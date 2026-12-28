import Proof.V24SwapImage

/-! # Lemma 3.6 with both geometric targets

The first and second comparisons are isomorphisms of bounded coherent
objects on the same affine scheme. The second one can be read either
as transport of the reversed transform or as the derived direct image
along the composite geometric map.
-/

noncomputable section
namespace IsoComm.V23.Sheaves
open AlgebraicGeometry CategoryTheory DerivedCategory
open V19 V19.Hyper V19.Hilb V19.Hilb.Glued V19.Cx V19.Hilb.External V19.Hilb.Incidence
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The second comparison after transporting the reversed direct image. -/
theorem fixed_transported6 (n m : ℕ) [NeZero n] :
    Nonempty (object (fixedCube n m).complex ≅ transported6 n m) ∧
      Affine.coherent (R:=ring n m) (transported6 n m) m := by
  obtain ⟨_,⟨e⟩,_,h⟩ := lemma36 n m
  exact ⟨⟨e ≪≫ identifyTransported6 n m⟩,
    Affine.coherent_iso (R:=ring n m) (identifyTransported6 n m) h⟩

/-- Lemma 3.6 with both invariant objects compared to actual right derived direct images. -/
theorem lemma36_push (n m : ℕ) [NeZero n] :
    Nonempty (object (tensorFixedComplex m (Finset.univ : Finset (Fin n))) ≅ push6 n m) ∧
    Nonempty (object (fixedCube n m).complex ≅ push6Swap n m) ∧
    Affine.coherent (R:=ring n m) (push6 n m) m ∧
    Affine.coherent (R:=ring n m) (push6Swap n m) m := by
  obtain ⟨a,ha⟩ := fixed_push6 n m
  obtain ⟨⟨b⟩,hb⟩ := fixed_transported6 n m
  exact ⟨a,⟨b ≪≫ transported6Iso n m⟩,ha,
    Affine.coherent_iso (R:=ring n m) (transported6Iso n m) hb⟩

end IsoComm.V23.Sheaves
