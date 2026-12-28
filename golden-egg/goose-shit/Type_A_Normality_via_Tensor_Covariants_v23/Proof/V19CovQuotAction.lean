import Proof.V19CovQuotMain
import Proof.V19CxTensorAction

/-!
# The permutation action on the isospectral Hilbert scheme

An ordering of the support is relabelled on the second projection and
fixed on the first projection. The induced maps on affine sections are
the input permutations of Definition 3.5.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Glued
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Cx Coloring Hilb.External
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
variable {n m : ℕ}

lemma joint_ext {X : Scheme.{0}} {f g : X ⟶ ordered n m}
    (e₁ : f ≫ pr₁ n m = g ≫ pr₁ n m) (e₂ : f ≫ pr₂ n m = g ≫ pr₂ n m) : f = g := by
  apply (cancel_mono (joint n m)).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,joint_fst,e₁]
  · rw [Category.assoc,Category.assoc,joint_snd,e₂]

def reindexed (n : ℕ) (σ : Orderings m) : ordered n m ⟶ product n m :=
  pullback.lift (pr₁ n m) (pr₂ n m ≫ Symmetric.action n σ)
    (by rw [Category.assoc,Symmetric.action_quotient,pr₁_hilbertChow])

def relabel (n : ℕ) (σ : Orderings m) : ordered n m ⟶ ordered n m :=
  IsClosedImmersion.lift (joint n m) (reindexed n σ)
    (by rw [Symmetric.ker_reduced];exact Punctual.le_kernel _)

@[reassoc] lemma relabel_joint (n : ℕ) (σ : Orderings m) :
    relabel n σ ≫ joint n m = reindexed n σ := IsClosedImmersion.lift_fac _ _ _

@[reassoc] lemma relabel_pr₁ (n : ℕ) (σ : Orderings m) :
    relabel n σ ≫ pr₁ n m = pr₁ n m := by
  rw [← joint_fst,← Category.assoc,relabel_joint,joint_fst,reindexed,pullback.lift_fst]

@[reassoc] lemma relabel_pr₂ (n : ℕ) (σ : Orderings m) :
    relabel n σ ≫ pr₂ n m = pr₂ n m ≫ Symmetric.action n σ := by
  rw [← joint_snd,← Category.assoc,relabel_joint,joint_snd,reindexed,pullback.lift_snd]

lemma relabel_id (n m : ℕ) : relabel n (1 : Orderings m) = 𝟙 _ := by
  apply joint_ext
  · rw [relabel_pr₁,Category.id_comp]
  · have e : Symmetric.action n (1 : Orderings m) = 𝟙 _ := by
      rw [Symmetric.action,← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext q_id))
    rw [relabel_pr₂,e,Category.id_comp,Category.comp_id]

lemma relabel_mul (n : ℕ) (σ τ : Orderings m) :
    relabel n (σ * τ) = relabel n σ ≫ relabel n τ := by
  apply joint_ext
  · rw [Category.assoc,relabel_pr₁,relabel_pr₁,relabel_pr₁]
  · have e : Symmetric.action n (σ * τ) = Symmetric.action n σ ≫ Symmetric.action n τ := by
      rw [Symmetric.action,Symmetric.action,Symmetric.action,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (qPoly_mul σ τ)))
    rw [Category.assoc,relabel_pr₂,relabel_pr₂,relabel_pr₂_assoc,e]

def relabelIso (n : ℕ) (σ : Orderings m) : ordered n m ≅ ordered n m :=
  ⟨relabel n σ,relabel n σ⁻¹,by rw [← relabel_mul,mul_inv_cancel,relabel_id],
    by rw [← relabel_mul,inv_mul_cancel,relabel_id]⟩

@[reassoc] theorem relabel_chart (S : Finset (Fin (count n m))) (hS : S.Nonempty)
    (σ : Orderings m) :
    orderedMap S hS ≫ relabel n σ =
      Spec.map (CommRingCat.ofHom (reorder S σ)) ≫ orderedMap S hS := by
  apply joint_ext
  · rw [Category.assoc,Category.assoc,relabel_pr₁,orderedMap_pr₁,← Category.assoc]
    congr 1
    rw [forgetOrder,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x =>
      Subtype.ext (x.property.2 σ).symm))
  · rw [Category.assoc,Category.assoc,relabel_pr₂,orderedMap_pr₂_assoc,orderedMap_pr₂,
      support,Symmetric.action,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (reorder_inc σ x).symm))

end IsoComm.V19.Hilb.Glued
