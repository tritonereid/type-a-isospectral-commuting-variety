import Proof.V23GeometricOrdered
import Proof.V23GeometricIdeals
import Proof.V23GeometricDual
import Proof.V19CxTwistRes

/-!
# Sheaves for (5) and (6)

The two inputs are constructed by descent on the Hilbert scheme with
spectator coordinates, followed by the actual sheaf pullback along the
first projection. Their affine sections give the exterior tensor models,
compatibly with restrictions and both input actions.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open scoped Classical
open Scheme.Modules Glued IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent External Smooth Cx Coloring
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

abbrev baseSix (n m : ℕ) := idealDiagram m (Finset.univ : Finset (Fin n))
abbrev baseFive (n m : ℕ) := (Procesi.dualDiagram n m).tensor (baseSix n m)

abbrev five (n m : ℕ) : (Glued.ordered n m).Modules := orderedSheaf (baseFive n m)
abbrev six (n m : ℕ) : (Glued.ordered n m).Modules := orderedSheaf (baseSix n m)

instance five_qc (n m : ℕ) : (five n m).IsQuasicoherent := orderedSheaf_qc (baseFive n m)
instance six_qc (n m : ℕ) : (six n m).IsQuasicoherent := orderedSheaf_qc (baseSix n m)

def fiveChart (hS : S.Nonempty) :
    Twisted S Finset.univ ≃ₗ[U S] Sec (orderedMap S hS) (five n m) :=
  readOrdered (baseFive n m) hS

def sixChart (hS : S.Nonempty) :
    Plain S Finset.univ ≃ₗ[U S] Sec (orderedMap S hS) (six n m) :=
  readOrdered (baseSix n m) hS

theorem five_natural (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : Twisted S Finset.univ) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Diagram.openInclusion (uAtlas n m) h hS
    openStep (five n m) (orderedMap_comp h hS hT) (fiveChart hS x) =
      fiveChart hT (twistRes hS h Finset.univ x) :=
  readOrdered_natural (baseFive n m) h hS hT x

theorem six_natural (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : Plain S Finset.univ) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Diagram.openInclusion (uAtlas n m) h hS
    openStep (six n m) (orderedMap_comp h hS hT) (sixChart hS x) =
      sixChart hT (plainRes h Finset.univ x) :=
  readOrdered_natural (baseSix n m) h hS hT x

def perm (n : ℕ) (σ : Orderings m) : five n m ⟶ five n m :=
  onOrdered ((dualPermutation n σ).tensorRight (baseSix n m))

def poly (p : R n m) : five n m ⟶ five n m :=
  onOrdered ((dualPolynomial p).tensorRight (baseSix n m))

theorem five_perm (hS : S.Nonempty) (σ : Orderings m) (x : Twisted S Finset.univ) :
    (perm n σ).app (orderedMap S hS ''ᵁ ⊤) (fiveChart hS x) =
      fiveChart hS (onDual Finset.univ (dualS S σ) x) :=
  readOrdered_map ((dualPermutation n σ).tensorRight (baseSix n m)) hS x

theorem five_poly (hS : S.Nonempty) (p : R n m) (x : Twisted S Finset.univ) :
    (poly p).app (orderedMap S hS ''ᵁ ⊤) (fiveChart hS x) =
      fiveChart hS (onDual Finset.univ (dualQ S p) x) :=
  readOrdered_map ((dualPolynomial p).tensorRight (baseSix n m)) hS x

end IsoComm.V19.Hilb.Geometric
