import Proof.V23KoszulAction
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Base change of a Koszul term

The description by alternating maps is functorial even for a non-flat
scalar extension. The exterior power of a finite free module is finite
free, so extending the coefficients commutes with the Hom out of it.
-/

noncomputable section
namespace IsoComm.V23.Koszul
open scoped TensorProduct
open exteriorPower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000

section Exterior

variable {S V W : Type} [CommRing S] [AddCommGroup V] [Module S V]
  [AddCommGroup W] [Module S W]

def exteriorEquiv (q : ℕ) (e : V ≃ₗ[S] W) : (⋀[S]^q V) ≃ₗ[S] (⋀[S]^q W) :=
  LinearEquiv.ofLinearMap (exteriorPower.map q e.toLinearMap)
    (exteriorPower.map q e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp [LinearEquiv.comp_coe,exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp]; simp [LinearEquiv.comp_coe,exteriorPower.map_id])

end Exterior

variable (D S ι : Type) [CommRing D] [CommRing S] [Algebra D S] [Fintype ι]

abbrev scalar : (ι → D) →ₗ[D] (ι → S) := (Algebra.linearMap D S).compLeft ι

lemma scalar_base : IsBaseChange S (scalar D S ι) :=
  IsBaseChange.finitePow ι (IsBaseChange.linearMap D S)

def exteriorBase (q : ℕ) :
    S ⊗[D] (⋀[D]^q (ι → D)) ≃ₗ[S] (⋀[S]^q (ι → S)) :=
  (exteriorPower.baseChangeEquiv D (ι → D) S q).trans
    (exteriorEquiv q (scalar_base D S ι).equiv)

def exteriorMap (q : ℕ) :
    (⋀[D]^q (ι → D)) →ₗ[D] (⋀[S]^q (ι → S)) :=
  ((exteriorBase D S ι q).restrictScalars D).toLinearMap.comp (TensorProduct.mk D S _ 1)

lemma exteriorMap_base (q : ℕ) : IsBaseChange S (exteriorMap D S ι q) :=
  IsBaseChange.of_equiv (exteriorBase D S ι q) fun _ => rfl

lemma exteriorMap_apply (q : ℕ) (v : Fin q → ι → D) :
    exteriorMap D S ι q (ιMulti D q v) = ιMulti S q (scalar D S ι ∘ v) := by
  change exteriorEquiv q (scalar_base D S ι).equiv
    (exteriorPower.baseChangeEquiv D (ι → D) S q ((1 : S) ⊗ₜ[D] ιMulti D q v)) = _
  rw [baseChangeEquiv_tmul_ιMulti,one_smul]
  change exteriorPower.map q (scalar_base D S ι).equiv.toLinearMap _ = _
  rw [map_apply_ιMulti]
  congr 1
  funext j
  simp only [Function.comp_apply,LinearEquiv.coe_toLinearMap, IsBaseChange.equiv_tmul,one_smul]

variable {D ι} {M N : Type} [AddCommGroup M] [Module D M]
  [AddCommGroup N] [Module D N] [Module S N] [IsScalarTower D S N]

scoped instance formTower (q : ℕ) : IsScalarTower D S (Form S ι N q) where
  smul_assoc a b z := AlternatingMap.ext fun v => smul_assoc a b (z v)

/-- Extension on forms induced by any linear map to a module over the new ring. -/
def extendForm (f : M →ₗ[D] N) (q : ℕ) : Form D ι M q →ₗ[D] Form S ι N q :=
  ((alternatingMapLinearEquiv.symm.restrictScalars D).toLinearMap).comp
    (((exteriorMap_base D S ι q).linearMapLeftRightHom f).comp
      alternatingMapLinearEquiv.toLinearMap)

lemma extendForm_apply (f : M →ₗ[D] N) (q : ℕ)
    (z : Form D ι M q) (v : Fin q → ι → D) :
    extendForm S f q z (scalar D S ι ∘ v) = f (z v) := by
  change ((exteriorMap_base D S ι q).linearMapLeftRightHom f)
      (alternatingMapLinearEquiv z) (ιMulti S q (scalar D S ι ∘ v)) = _
  rw [← exteriorMap_apply,IsBaseChange.linearMapLeftRightHom_comp_apply,
    alternatingMapLinearEquiv_apply_ιMulti]

lemma extendForm_base (f : M →ₗ[D] N) (hf : IsBaseChange S f) (q : ℕ) :
    IsBaseChange S (extendForm (ι := ι) S f q) := by
  let a := alternatingMapLinearEquiv (R := D) (M := ι → D) (N := M) (n := q)
  let b := alternatingMapLinearEquiv (R := S) (M := ι → S) (N := N) (n := q)
  let g := (exteriorMap_base D S ι q).linearMapLeftRightHom f
  have h : g.comp a.toLinearMap =
      (b.restrictScalars D).toLinearMap.comp (extendForm S f q) := by
    apply LinearMap.ext
    intro z
    exact (b.apply_symm_apply (g (a z))).symm
  exact (IsBaseChange.iff_of_equiv_comm a b h).mpr
    ((exteriorMap_base D S ι q).linearMapLeftRight hf)

lemma ext_form {q : ℕ} {z w : Form S ι N q}
    (h : ∀ v : Fin q → ι → D, z (scalar D S ι ∘ v) = w (scalar D S ι ∘ v)) : z = w := by
  apply alternatingMapLinearEquiv.injective
  apply (exteriorMap_base D S ι q).algHom_ext'
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,
    LinearMap.restrictScalars_apply,exteriorMap_apply,alternatingMapLinearEquiv_apply_ιMulti,h]

end IsoComm.V23.Koszul
