import Proof.V24DepthInputLocal
import Proof.V24DepthInputTensor

/-!
# Projective dimension of products of independent ideals

A projective resolution of the product costs at most one degree per
factor. At a prime, only the factors supported there contribute.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open V19.Hilb.External
variable {ι : Type} (I : ι → Ideal R) (J : Finset ι)

lemma product_bound (hi : Independent I)
    (hp : ∀ i, HasProjectiveDimensionLE (ModuleCat.of R (I i)) 1) :
    HasProjectiveDimensionLE (ModuleCat.of R ↥(∏ j ∈ J, I j)) J.card := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, Finset.card_empty]
    have : HasProjectiveDimensionLE (ModuleCat.of R R) 0 := by
      rw [← projective_iff_hasProjectiveDimensionLE_zero]
      infer_instance
    exact hasProjectiveDimensionLE_of_linearEquiv (M:=ModuleCat.of R R)
      (Submodule.topEquiv (R:=R) (M:=R)).symm 0
  | @insert i J hij ih =>
    rw [Finset.prod_insert hij, Finset.card_insert_of_notMem hij]
    have := tensor_ideal (ModuleCat.of R (I i)) _ (hp i) ih
    exact hasProjectiveDimensionLE_of_linearEquiv
      (M:=ModuleCat.of R (I i ⊗[R] ↥(∏ j ∈ J, I j))) (multiply _ _ (hi i J hij)) _

variable (P : Ideal R) [P.IsPrime]

lemma proper_at_iff (K : Ideal R) : atPoint P K ≠ ⊤ ↔ K ≤ P := by
  refine ⟨fun h x hx => ?_, proper_at P⟩
  by_contra hn
  exact h (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx)
    ((IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mpr hn))

variable [DecidableEq ι]

lemma product_at (D : Finset ι) (h : ∀ i, i ∈ D ↔ I i ≤ P) :
    atPoint P (∏ j ∈ J, I j) = atPoint P (∏ j ∈ J ∩ D, I j) := by
  let f := Ideal.mapHom (algebraMap R (Localization.AtPrime P))
  change f (∏ j ∈ J, I j) = f (∏ j ∈ J ∩ D, I j)
  rw [map_prod, map_prod]
  refine (Finset.prod_subset Finset.inter_subset_left (fun i hi hni => ?_)).symm
  rw [Ideal.one_eq_top]
  exact not_ne_iff.mp fun hh => hni
    (Finset.mem_inter.mpr ⟨hi,(h i).mpr ((proper_at_iff P (I i)).mp hh)⟩)

theorem localized_product_bound (hi : Independent I)
    (hp : ∀ i, HasProjectiveDimensionLE (ModuleCat.of R (I i)) 1)
    (D : Finset ι) (h : ∀ i, i ∈ D ↔ I i ≤ P) :
    HasProjectiveDimensionLE
      (ModuleCat.of (Localization.AtPrime P) (atPoint P (∏ j ∈ J, I j))) (J ∩ D).card := by
  rw [product_at I J P D h]
  exact flat_ideal (product_bound I (J ∩ D) hi hp)

end IsoComm.V23.DepthInput
