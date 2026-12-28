import Proof.V24FixedTerms
import Proof.V23Sheaves

/-!
# Invariants in the ambient derived category of sheaves

Realizing the two split Reynolds operators makes their universal properties
available for every source or target in the derived category. In particular
no representation of an arbitrary derived morphism by a chain map on the
chosen complexes is required.
-/

noncomputable section
namespace IsoComm.V23.Sheaves
open AlgebraicGeometry CategoryTheory DerivedCategory
open V19 V19.Hyper V19.Hilb V19.Cx V19.Hilb.External V19.Hilb.Compare
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 110000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The additive functor used in the definitions of the objects and operators. -/
def toSheaves (A : CommRingCat.{0}) :
    Hyper.Complex A ⥤ DerivedCategory (Spec A).Modules :=
  ComplexShape.embeddingUpNat.extendFunctor _ ⋙
    (tilde.functor A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q

instance (A : CommRingCat.{0}) : (toSheaves A).Additive := by
  unfold toSheaves
  infer_instance

def realizeFixed (A : CommRingCat.{0}) {X I : Hyper.Complex A} {G : Type}
    [Group G] [Fintype G] {ρ : G → (X ⟶ X)} (s : Fixed.Reynolds ρ I) :
    Fixed.Reynolds (fun g => (toSheaves A).map (ρ g)) ((toSheaves A).obj I) :=
  s.map (toSheaves A)

variable {m : ℕ}

/-- Permuting the input slots in the complex of covariants. -/
abbrev covariantS (n : ℕ) (σ : Orderings m) : covariants n m ⟶ covariants n m :=
  operator (permute n σ).map

/-- The action on the affine Čech representative of the first transform. -/
abbrev tensorSMap (n : ℕ) (σ : Orderings m) : formula n m ⟶ formula n m :=
  operator ((model5 n m).chainEnd (inputS Finset.univ σ))

/-- The derived fixed part on the dual Procesi side in Čech coordinates. -/
def tensorFixed (n m : ℕ) : Fixed.Reynolds (tensorSMap (m := m) n)
    (object (tensorFixedComplex m (Finset.univ : Finset (Fin n)))) :=
  realizeFixed (ring n m) (Fixed.tensorReynolds m (Finset.univ : Finset (Fin n)))

/-- The derived fixed part of the evaluation complex. -/
def covariantFixed (n m : ℕ) : Fixed.Reynolds (covariantS (m := m) n)
    (object (fixedCube n m).complex) :=
  realizeFixed (ring n m) (Fixed.covariantReynolds n m)

/-- The universal map is obtained from the degreewise subtype inclusions. -/
theorem tensorFixed_incl (n m : ℕ) :
    (tensorFixed n m).incl =
      Q.map (Affine.onChains (R := ring n m)
        (Fixed.tensorIncl m (Finset.univ : Finset (Fin n)))) := rfl

/-- The universal map comes from the inclusions on the faces of the cube. -/
theorem covariantFixed_incl (n m : ℕ) :
    (covariantFixed n m).incl =
      Q.map (Affine.onChains (R := ring n m) (Fixed.cubeIncl n m).map) := rfl

end IsoComm.V23.Sheaves
