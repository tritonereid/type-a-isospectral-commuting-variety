import Proof.V24TestsChange

/-! # Split cokernels and their change of coordinates -/

noncomputable section
namespace IsoComm.V23.Tests
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open V19 V19.Hilb V19.Hilb.Smooth V19.Cx V19.Hilb.External V19.Hilb.Glued
open V19.Hilb.Affine V19.Hilb.Affine.Descent
open scoped Classical TensorProduct
set_option synthInstance.maxHeartbeats 93000
set_option maxHeartbeats 570000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D E L M L' M' : Type} [CommRing D] [CommRing E] {r : D →+* E}
  [AddCommGroup L] [Module D L] [AddCommGroup M] [Module D M]
  [AddCommGroup L'] [Module E L'] [AddCommGroup M'] [Module E M']

abbrev Coker (f : L →ₗ[D] M) := M ⧸ LinearMap.range f
abbrev drop (f : L →ₗ[D] M) : M →ₗ[D] Coker f := (LinearMap.range f).mkQ

lemma drop_exact (f : L →ₗ[D] M) : Function.Exact f (drop f) :=
  fun _ => Submodule.Quotient.mk_eq_zero _

lemma drop_surjective (f : L →ₗ[D] M) : Function.Surjective (drop f) :=
  (LinearMap.range f).mkQ_surjective

def sectionOf (f : L →ₗ[D] M) (g : M →ₗ[D] L) (h : ∀ x, g (f x) = x) :
    Coker f →ₗ[D] M :=
  (LinearMap.range f).liftQ (LinearMap.id - f.comp g) (by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,h,sub_self])

lemma section_split (f : L →ₗ[D] M) (g : M →ₗ[D] L) (h : ∀ x, g (f x) = x) :
    (drop f).comp (sectionOf f g h) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := drop_surjective f x
  change drop f (y - f (g y)) = drop f y
  rw [map_sub,(drop_exact f _).mpr ⟨g y,rfl⟩,sub_zero]

def transition (f : L →ₗ[D] M) (f' : L' →ₗ[E] M') (u : L →ₛₗ[r] L') (v : M →ₛₗ[r] M')
    (h : ∀ x, v (f x) = f' (u x)) : Coker f →ₛₗ[r] Coker f' :=
  (LinearMap.range f).mapQ (LinearMap.range f') v (by
    rintro _ ⟨x,rfl⟩
    exact ⟨u x,(h x).symm⟩)

lemma change_transition (f : L →ₗ[D] M) (f' : L' →ₗ[E] M') (u : L →ₛₗ[r] L') (v : M →ₛₗ[r] M')
    (h : ∀ x, v (f x) = f' (u x)) (hu : change u) (hv : change v) :
    change (transition f f' u v h) :=
  change_right hu hv h (fun _ => rfl) (drop_exact f) (drop_surjective f)
    (drop_exact f') (drop_surjective f')

end IsoComm.V23.Tests
