import Proof.V24DepthInputOpenIdeal
import Proof.V19DepthFamUniversal
import Proof.V23GeometricOrdered

/-!
# Projective dimension of the actual universal ideal

The stalk is taken on the product with the plane at each point of the
universal subscheme. We also compute the projective dimension for every
marked factor on the base and for its pullback to the ordered scheme.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
open V19 V19.Hilb V19.Cx V19.Hilb.Smooth V19.Hilb.Frame
variable {n m : ℕ} {S : Finset (Fin (count n m))}
open AlgebraicGeometry Scheme.Modules Frame.Global Geometric Glued External V19.Hilb.Affine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem factor_dimension (i : Fin n) (x : Glued.base n m) :
    projectiveDimension ((Support.linearStalk x).obj (factor m i)) =
      if x ∈ (Izi m i).support then 1 else 0 := by
  obtain ⟨S,hS,p,rfl⟩ := (bAtlas n m).chart_cover x
  have := noetherian_base hS
  exact geometric_dimension (baseMap S hS) p (factor m i) (Izi m i) (baseUniversal S i)
    (Izi_chart i hS) (factorChart hS i) (base_ideal hS i)

theorem universal_dimension (x : Glued.base 1 m) (h : x ∈ (Iuniv m).support) :
    projectiveDimension ((Support.linearStalk x).obj (universalIdeal m)) = 1 := by
  unfold Iuniv at h
  rw [universalIdeal, factor_dimension, ite_eq_left h]

theorem universal_family_point (y : Universal.scheme m) :
    projectiveDimension ((Support.linearStalk (Universal.into m y)).obj (universalIdeal m)) = 1 := by
  apply universal_dimension
  change Universal.into m y ∈ (↑(Iuniv m).support : Set (Glued.base 1 m))
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self y

def ordered_chart (hS : S.Nonempty) (i : Fin n) :
    Sec (orderedMap S hS) (orderedSheaf (incidenceDiagram m i)) ≃ₗ[U S] universal S i := by
  have := Procesi.flat hS
  exact (readOrdered (incidenceDiagram m i) hS).symm.trans
    ((External.pull (U S) (baseUniversal S i)).trans
      (LinearEquiv.ofEq _ _ (External.pull_universal hS i)))

theorem pull_dimension (i : Fin n) (x : Glued.ordered n m) :
    projectiveDimension ((Support.linearStalk x).obj
      ((Scheme.Modules.pullback (pr₁ n m)).obj (factor m i))) =
      if pr₁ n m x ∈ (Izi m i).support then 1 else 0 := by
  have hs : pr₁ n m x ∈ (Izi m i).support ↔ x ∈ ((Izi m i).comap (pr₁ n m)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  rw [hs]
  obtain ⟨S,hS,p,rfl⟩ := (uAtlas n m).chart_cover x
  have := noetherian_ordered S
  exact geometric_dimension (orderedMap S hS) p (orderedSheaf (incidenceDiagram m i))
    ((Izi m i).comap (pr₁ n m)) (universal S i) (Izi_ordered i hS)
    (ordered_chart hS i) (ordered_ideal hS i)


end IsoComm.V23.DepthInput
