import Proof.V24FixedChains
import Proof.V19CxTensorFixed

/-!
# The two input actions and their invariant subcomplexes

The first inclusion is the degreewise inclusion of invariant tensor
cochains. The second one includes the fixed part separately on each
face of the evaluation cube. Both have genuine averaging retractions
in the category of complexes.
-/

noncomputable section
namespace IsoComm.V23.Fixed
open CategoryTheory
open V19 V19.Cx V19.Hilb V19.Hilb.External
open scoped Classical
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Input
variable {n : ℕ} (m : ℕ) (J : Finset (Fin n))

/-- On the twisted tensor product the symmetric group acts on the dual factor. -/
theorem tensorLaws :
    Laws (fun σ : Orderings m => (twistModel m J).chainEnd (inputS J σ)) where
  one := by
    refine HomologicalComplex.hom_ext _ _ (fun q => ModuleCat.hom_ext (LinearMap.ext ?_))
    intro x
    apply ((twistModel m J).atDegree (q+1)).injective
    refine ((twistModel m J).map_degree (inputS J 1) (q+1) x).trans ?_
    change (inputS J (1 : Orderings m)).degree (q+1) _ =
      (twistModel m J).atDegree (q+1) x
    funext D
    exact Subtype.ext (opS_one _)
  mul σ τ := by
    refine HomologicalComplex.hom_ext _ _ (fun q => ModuleCat.hom_ext (LinearMap.ext ?_))
    intro x
    apply ((twistModel m J).atDegree (q+1)).injective
    change (twistModel m J).atDegree (q+1) ((tensorS J (σ * τ)).degree (q+1) x) =
      (twistModel m J).atDegree (q+1) ((tensorS J σ).degree (q+1)
        ((tensorS J τ).degree (q+1) x))
    rw [tensorS, tensorS, tensorS, Model.map_degree, Model.map_degree, Model.map_degree]
    funext D
    exact Subtype.ext (opS_mul σ τ _)

/-- Literal inclusion of invariant tensor cochains. -/
def tensorIncl : tensorFixedComplex m J ⟶ (twistModel m J).complex where
  f q := ModuleCat.ofHom (tensorFixedTerm m J (q+1)).subtype
  comm' := by
    intro q r h
    change q + 1 = r at h
    subst r
    dsimp only [tensorFixedComplex, Model.complex, CochainComplex.of]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    rfl

/-- Averaging splits the tensor inclusion as a map of complexes. -/
def tensorReynolds :
    Reynolds (fun σ : Orderings m => (twistModel m J).chainEnd (inputS J σ))
      (tensorFixedComplex m J) :=
  ofComplex (tensorLaws m J) (weigh n m) (weigh_mul n m) (tensorIncl m J)
    (fun _ _ _ h => Subtype.ext h)
    (fun _ σ y => y.property σ)
    (fun _ x h => ⟨⟨x, h⟩, rfl⟩)

end Input

section Evaluation
variable (n m : ℕ)

/-- The permutations on the covariant cube act on the whole complex. -/
theorem covariantLaws : Laws (fun σ : Orderings m => (permute n σ).map) where
  one := by
    refine HomologicalComplex.hom_ext _ _ (fun q => ModuleCat.hom_ext (LinearMap.ext ?_))
    intro x
    change termS n q (1 : Orderings m) x = x
    funext D
    exact actS_one (x D)
  mul σ τ := by
    refine HomologicalComplex.hom_ext _ _ (fun q => ModuleCat.hom_ext (LinearMap.ext ?_))
    intro x
    change termS n q (σ * τ) x = termS n q σ (termS n q τ x)
    funext D
    exact actS_mul σ τ (x D)

/-- The inclusion on the fixed spaces of the evaluation cube. -/
def cubeIncl : (fixedCube n m).Hom (covCube n m) where
  app D := (fixedFace n D).subtype
  natural := by intro D E h x; rfl

/-- Averaging splits the inclusion of the fixed cube as a map of complexes. -/
def covariantReynolds :
    Reynolds (fun σ : Orderings m => (permute n σ).map) (fixedCube n m).complex := by
  refine ofComplex (covariantLaws n m) (weigh n m) (weigh_mul n m) (cubeIncl n m).map
    ?_ ?_ ?_
  · intro q x y h
    change (cubeIncl n m).degree q x = (cubeIncl n m).degree q y at h
    exact funext (fun D => Subtype.ext (congrFun h D))
  · intro q σ y
    exact funext (fun D => (y D).property σ)
  · intro q x h
    change ∀ σ : Orderings m, termS n q σ x = x at h
    exact ⟨fun D => ⟨x D, fun σ => congrFun (h σ) D⟩, rfl⟩

end Evaluation
end IsoComm.V23.Fixed
