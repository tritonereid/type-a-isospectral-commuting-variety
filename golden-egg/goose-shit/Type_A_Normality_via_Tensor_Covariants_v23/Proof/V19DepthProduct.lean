import Proof.V19DepthShiftY
import Proof.V19DepthOrdered

/-!
# Flatness of all ordered-chart universal ideal products

At each added slot the new ideal is a split summand over the polynomial
base of a finite direct sum of copies of the previous one. The inclusion
records a section together with the coordinates of its divided difference.
-/

noncomputable section
namespace IsoComm.V19.Hilb
set_option synthInstance.maxHeartbeats 100000
variable {n m : ℕ} {S : Finset (Fin (count n m))}

lemma by_smul (r : B n m) (x : U S) : r • x = inc S (byMap n m r) * x := by
  rw [← IsScalarTower.algebraMap_smul (R n m) r,Algebra.smul_def]
  rfl

namespace Interpolation
variable (a : ↥S) {i : Fin n} {J : Finset (Fin n)} (hi : i ∉ J)

def extendSection : idealProduct S (insert i J) →ₗ[B n m]
    (Option (Fin m) → idealProduct S J) where
  toFun x
    | none => ⟨x.val, ((mem_product_insert a hi).mp x.property).1⟩
    | some j => ⟨gamma a i x.val j,gamma_mem a
        (expanded_product a hi ((mem_product_insert a hi).mp x.property).1) j⟩
  map_add' x y := by
    funext t
    cases t with
    | none => rfl
    | some j => exact Subtype.ext (congrFun (gamma_add a i x.val y.val) j)
  map_smul' r x := by
    funext t
    cases t with
    | none => rfl
    | some j =>
      apply Subtype.ext
      change gamma a i (r • x.val) j = r • gamma a i x.val j
      rw [by_smul,by_smul,gamma_mul a _ (fun k => evalX_base S i k r)
        ((mem_product_insert a hi).mp x.property).2]

def contractSection : (Option (Fin m) → idealProduct S J) →ₗ[B n m]
    idealProduct S (insert i J) where
  toFun z := ⟨retract a i (z none).val (fun j => (z (some j)).val),
    retract_mem a hi (z none).property (fun j => (z (some j)).property)⟩
  map_add' x y := Subtype.ext (retract_add a i (x none).val (y none).val
    (fun j => (x (some j)).val) (fun j => (y (some j)).val))
  map_smul' r z := by
    apply Subtype.ext
    change retract a i (r • (z none).val) (fun j => r • (z (some j)).val) =
      r • retract a i (z none).val (fun j => (z (some j)).val)
    simp only [by_smul]
    exact retract_mul a _ (fun k => evalX_base S i k r) _ _

include hi in
theorem contract_extend : (contractSection a hi).comp (extendSection a hi) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (retract_gamma a ((mem_product_insert a hi).mp x.property).2)

lemma flat_fun (A M ι : Type) [CommRing A] [AddCommGroup M] [Module A M] [Fintype ι]
    [Module.Flat A M] : Module.Flat A (ι → M) :=
  Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι (fun _ => M)).symm

lemma flat_fun_retract (A M N ι : Type) [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Fintype ι] (hM : Module.Flat A M)
    (f : N →ₗ[A] (ι → M)) (g : (ι → M) →ₗ[A] N) (he : g.comp f = LinearMap.id) :
    Module.Flat A N := by
  have := flat_fun A M ι
  exact Module.Flat.of_retract f g he

include a in
theorem flat_product (J : Finset (Fin n)) : Module.Flat (B n m) (idealProduct S J) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [idealProduct,Finset.prod_empty,Ideal.one_eq_top]
    have := flat_ordered_all S
    exact Module.Flat.of_linearEquiv ((Submodule.topEquiv : (⊤ : Ideal (U S)) ≃ₗ[U S] U S).restrictScalars (B n m))
  | @insert i J hi ih =>
    exact flat_fun_retract (B n m) (idealProduct S J) (idealProduct S (insert i J))
      (Option (Fin m)) ih (extendSection a hi) (contractSection a hi) (contract_extend a hi)

end Interpolation

theorem flat_idealProduct (S : Finset (Fin (count n m))) (hS : S.Nonempty)
    (J : Finset (Fin n)) : Module.Flat (B n m) (idealProduct S J) :=
  Interpolation.flat_product (⟨hS.choose,hS.choose_spec⟩ : ↥S) J

def toSections (J : Finset (Fin n)) : idealProduct S J →ₗ[R n m] sections S J where
  toFun x := ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sectionsEquiv (J : Finset (Fin n)) : idealProduct S J ≃ₗ[R n m] sections S J :=
  LinearEquiv.ofBijective (toSections J)
    ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : sections S J => z.val) h)),fun x => by
      obtain ⟨y,hy,he⟩ := in_sections.mp x.property
      exact ⟨⟨y,hy⟩,Subtype.ext he⟩⟩

theorem flat_sections (S : Finset (Fin (count n m))) (hS : S.Nonempty)
    (J : Finset (Fin n)) : Module.Flat (B n m) (sections S J) := by
  have := flat_idealProduct S hS J
  exact Module.Flat.of_linearEquiv ((sectionsEquiv (S:=S) J).symm.restrictScalars (B n m))

end IsoComm.V19.Hilb
