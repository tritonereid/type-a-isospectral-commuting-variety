import Proof.V24GlueForms
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-! # The cokernel of a morphism of cartesian charts commutes with scalar extension -/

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

open Pair.Point
variable {D E L M N L' M' N' : Type} [CommRing D] [CommRing E] {r : D →+* E}
  [AddCommGroup L] [Module D L] [AddCommGroup M] [Module D M]
  [AddCommGroup N] [Module D N] [AddCommGroup L'] [Module E L']
  [AddCommGroup M'] [Module E M'] [AddCommGroup N'] [Module E N']

abbrev change (u : M →ₛₗ[r] M') :=
  Extends (V:=ModuleCat.of D M) (W:=ModuleCat.of E M') (CommRingCat.ofHom r) u

theorem change_right {u : L →ₛₗ[r] L'} {v : M →ₛₗ[r] M'} {w : N →ₛₗ[r] N'}
    {f : L →ₗ[D] M} {g : M →ₗ[D] N} {f' : L' →ₗ[E] M'} {g' : M' →ₗ[E] N'}
    (hu : change u) (hv : change v) (h₁ : ∀ x, v (f x) = f' (u x))
    (h₂ : ∀ x, w (g x) = g' (v x))
    (e : Function.Exact f g) (s : Function.Surjective g)
    (e' : Function.Exact f' g') (s' : Function.Surjective g') : change w := by
  let := r.toAlgebra
  let := Module.compHom L' r
  let := Module.compHom M' r
  let := Module.compHom N' r
  let t₁ : IsScalarTower D E L' := IsScalarTower.of_compHom _ _ _
  let t₂ : IsScalarTower D E M' := IsScalarTower.of_compHom _ _ _
  let t₃ : IsScalarTower D E N' := IsScalarTower.of_compHom _ _ _
  apply extends_base r t₃ (asLinear w) w (fun _ => rfl)
  exact IsBaseChange.of_right_exact E (asLinear u) (asLinear v) (asLinear w)
    (LinearMap.ext h₁) (LinearMap.ext h₂)
    (base_of_extends u hu) (base_of_extends v hv) e s e' s'

def powers (r : D →+* E) (ι : Type) : (ι → D) →ₛₗ[r] (ι → E) where
  toFun x i := r (x i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_mul _ _ _

theorem power_change (r : D →+* E) (ι : Type) [Finite ι] : change (powers r ι) := by
  let := r.toAlgebra
  apply extends_base r (inferInstance : IsScalarTower D E (ι → E))
    ((Algebra.linearMap D E).compLeft ι) (powers r ι) (fun _ => rfl)
  exact IsBaseChange.finitePow ι (IsBaseChange.linearMap D E)

end IsoComm.V23.Tests
