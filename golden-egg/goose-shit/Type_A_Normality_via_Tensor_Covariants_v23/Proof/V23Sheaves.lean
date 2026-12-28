import Proof.V23SheafRead
import Proof.V19CxTensorCompare
import Proof.V19CxTensorLemma36

/-! # Comparisons in the derived category of sheaves, §§3 and 5 -/

noncomputable section
namespace IsoComm.V23.Sheaves
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedCategory
open V19 V19.Hyper V19.Hilb V19.Cx V19.Hilb.External V19.Hilb.Compare
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 65000
attribute [local instance] HasDerivedCategory.standard
variable {n m : ℕ}

abbrev ring (n m : ℕ) : CommRingCat.{0} := .of (R n m)
abbrev ambient (n m : ℕ) := Spec (ring n m)
abbrev object (K : Hyper.Complex (R n m)) : DerivedCategory (ambient n m).Modules :=
  Affine.associated (R := ring n m) K

abbrev operator {K : Hyper.Complex (R n m)} (f : K ⟶ K) : object K ⟶ object K :=
  Q.map (Affine.onChains (R := ring n m) f)

abbrev covariants (n m : ℕ) := object (C n m)
abbrev formula (n m : ℕ) := object (model5 n m).complex

def comparison (n m : ℕ) : covariants n m ≅ formula n m :=
  Affine.sendIso (R := ring n m) (compareTensor n m)

/-- On global sections of the degree zero cohomology sheaves, use the
canonical chart identification for the output and extend scalars. -/
def specialize (A : Type*) [CommRing A] [Algebra (R n m) A]
    (e : covariants n m ≅ formula n m) :
    A ⊗[R n m] H (C n m) 0 →ₗ[A] A ⊗[R n m] H (T n m) 0 :=
  LinearMap.baseChange A
    ((Affine.read (R := ring n m) (K := C n m) (L := (model5 n m).complex) 0 e.hom) ≫
      (homologyFunctor _ 0).map (model5 n m).derived.hom).hom

theorem specialize_comparison (A : Type*) [CommRing A] [Algebra (R n m) A] :
    specialize A (comparison n m) =
      Compare.specialize A (compareTensor n m ≪≫ (model5 n m).derived) := by
  have hr := Affine.read_send (R := ring n m) 0 (compareTensor n m).hom
  unfold specialize Compare.specialize
  erw [show (comparison n m).hom = Affine.send (R := ring n m) (compareTensor n m).hom
    from rfl,hr,← Functor.map_comp]
  rfl

theorem compare_S (n : ℕ) (τ : Orderings m) :
    operator (permute n τ).map ≫ (comparison n m).hom =
      (comparison n m).hom ≫ operator ((model5 n m).chainEnd (inputS Finset.univ τ)) :=
  Affine.intertwine (R := ring n m) _ _ _ (compareTensor_S n τ)

theorem compare_Q (p : R n m) :
    operator (Cx.multiply p).map ≫ (comparison n m).hom =
      (comparison n m).hom ≫ operator ((model5 n m).chainEnd (inputQ Finset.univ p)) :=
  Affine.intertwine (R := ring n m) _ _ _ (compareTensor_Q p)

theorem evaluation (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
    (σ : Orderings m) (f : Orderings m → A) :
    evalOrdering A h (specialize A (comparison n m)
      (Compare.tensor A h (tensorLabel σ))) f = f σ := by
  rw [specialize_comparison]
  exact compareTensor_evaluation A h σ f

end IsoComm.V23.Sheaves
