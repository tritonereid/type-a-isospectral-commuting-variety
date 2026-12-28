import Proof.V23AtlasFormula

/-!
# The comparison with the geometric direct images

The actions on the right of the comparison are right derived direct images
of endomorphisms of the pullback sheaf. For the evaluation formula we use
the fixed chart trivialization on global sections of degree zero.
-/
noncomputable section
namespace IsoComm.V23.Sheaves
open AlgebraicGeometry CategoryTheory DerivedCategory
open V19 V19.Hyper V19.Hilb V19.Hilb.Glued V19.Cx V19.Hilb.External V19.Hilb.Compare
open scoped Classical TensorProduct
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 115000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n m : ℕ}

def geometricComparison (n m : ℕ) : covariants n m ≅ push5 n m :=
  comparison n m ≪≫ identify5 n m

abbrev geometricS (n : ℕ) (σ : Orderings m) : push5 n m ⟶ push5 n m :=
  Cech.Balance.singleMap (Scheme.Modules.pushforward (pr₂ n m)) (Geometric.perm n σ)
abbrev geometricQ (p : R n m) : push5 n m ⟶ push5 n m :=
  Cech.Balance.singleMap (Scheme.Modules.pushforward (pr₂ n m)) (Geometric.poly p)

theorem geometricComparison_S (n : ℕ) (σ : Orderings m) :
    operator (permute n σ).map ≫ (geometricComparison n m).hom =
      (geometricComparison n m).hom ≫ geometricS n σ := by
  have h : operator ((model5 n m).chainEnd (inputS Finset.univ σ)) ≫ (identify5 n m).hom =
      (identify5 n m).hom ≫ geometricS n σ :=
    Affine.pushComparison_natural (presentation5 n m) (respectsS n σ)
  rw [geometricComparison,Iso.trans_hom,← Category.assoc,compare_S,Category.assoc,h,Category.assoc]

theorem geometricComparison_Q (p : R n m) :
    operator (Cx.multiply p).map ≫ (geometricComparison n m).hom =
      (geometricComparison n m).hom ≫ geometricQ p := by
  have h : operator ((model5 n m).chainEnd (inputQ Finset.univ p)) ≫ (identify5 n m).hom =
      (identify5 n m).hom ≫ geometricQ p :=
    Affine.pushComparison_natural (presentation5 n m) (respectsQ p)
  rw [geometricComparison,Iso.trans_hom,← Category.assoc,compare_Q,Category.assoc,h,Category.assoc]

def geometricSpecialize (A : Type*) [CommRing A] [Algebra (R n m) A]
    (e : covariants n m ≅ push5 n m) :
    A ⊗[R n m] H (C n m) 0 →ₗ[A] A ⊗[R n m] H (T n m) 0 :=
  specialize A (e ≪≫ (identify5 n m).symm)

theorem geometricEvaluation (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
    (σ : Orderings m) (f : Orderings m → A) :
    evalOrdering A h (geometricSpecialize A (geometricComparison n m)
      (Compare.tensor A h (tensorLabel σ))) f = f σ := by
  have he : geometricComparison n m ≪≫ (identify5 n m).symm = comparison n m := by
    apply Iso.ext
    rw [geometricComparison,Iso.trans_hom,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      Iso.hom_inv_id,Category.comp_id]
  rw [geometricSpecialize,he]
  exact evaluation A h σ f

/-- Proposition 5.1 with the geometric target of formula (5). -/
theorem proposition51_push (n m : ℕ) :
    Affine.coherent (R := ring n m) (covariants n m) m ∧
    Affine.coherent (R := ring n m) (push5 n m) m ∧
    ∃ e : covariants n m ≅ push5 n m,
      (∀ σ : Orderings m, operator (permute n σ).map ≫ e.hom = e.hom ≫ geometricS n σ) ∧
      (∀ p : R n m, operator (Cx.multiply p).map ≫ e.hom = e.hom ≫ geometricQ p) ∧
      ∀ (A : Type*) [CommRing A] [Algebra (R n m) A] (h : Off n m A)
        (σ : Orderings m) (f : Orderings m → A),
        evalOrdering A h (geometricSpecialize A e (Compare.tensor A h (tensorLabel σ))) f = f σ :=
  ⟨(proposition51.{0} n m).1,
    Affine.coherent_iso (R := ring n m) (identify5 n m) (proposition51.{0} n m).2.1,
    geometricComparison n m,geometricComparison_S n,geometricComparison_Q,
    fun A _ _ => geometricEvaluation A⟩

theorem fixed_push6 (n m : ℕ) [NeZero n] :
    Nonempty (object (tensorFixedComplex m (Finset.univ : Finset (Fin n))) ≅ push6 n m) ∧
    Affine.coherent (R := ring n m) (push6 n m) m := by
  obtain ⟨⟨e⟩,_,h,_⟩ := lemma36 n m
  exact ⟨⟨e ≪≫ identify6 n m⟩,Affine.coherent_iso (R := ring n m) (identify6 n m) h⟩

end IsoComm.V23.Sheaves
