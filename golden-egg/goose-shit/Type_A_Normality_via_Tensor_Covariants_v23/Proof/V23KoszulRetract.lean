import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Module.Projective

/-! # Base change of a retract and of the dual of a finite projective module -/

noncomputable section
namespace IsoComm.V23.Koszul

variable {D S V W M N : Type} [CommRing D] [CommRing S] [Algebra D S]
  [AddCommGroup V] [Module D V]
  [AddCommGroup W] [Module D W] [Module S W] [IsScalarTower D S W]
  [AddCommGroup M] [Module D M]
  [AddCommGroup N] [Module D N] [Module S N] [IsScalarTower D S N]
  {f : V →ₗ[D] W} {g : M →ₗ[D] N}

theorem baseChange_retract (hg : IsBaseChange S g)
    (i : V →ₗ[D] M) (p : M →ₗ[D] V) (j : W →ₗ[S] N) (q : N →ₗ[S] W)
    (hi : ∀ v, p (i v) = v) (hj : ∀ w, q (j w) = w)
    (hij : ∀ v, g (i v) = j (f v)) (hpq : ∀ m, f (p m) = q (g m)) :
    IsBaseChange S f := by
  apply IsBaseChange.of_lift_unique
  intro T _ _ _ _ u
  let v := hg.lift (u.comp p)
  refine ⟨v.comp j,?_,?_⟩
  · apply LinearMap.ext
    intro x
    change v (j (f x)) = u x
    rw [← hij]
    exact (hg.lift_eq (u.comp p) (i x)).trans (congrArg u (hi x))
  intro v' hv'
  have he : v'.comp q = v := by
    apply hg.algHom_ext
    intro m
    change v' (q (g m)) = hg.lift (u.comp p) (g m)
    rw [← hpq,IsBaseChange.lift_eq]
    exact DFunLike.congr_fun hv' (p m)
  apply LinearMap.ext
  intro w
  change v' w = v (j w)
  rw [← he,LinearMap.comp_apply,hj]

theorem baseChange_dual [Module.Finite D V] [Module.Projective D V]
    (hf : IsBaseChange S f) : IsBaseChange S hf.toDual := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' D V
  obtain ⟨i,hi⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.mpr hp)
  let g := (Algebra.linearMap D S).compLeft (Fin n)
  have hg : IsBaseChange S g := IsBaseChange.finitePow _ (IsBaseChange.linearMap D S)
  let j := hf.linearMapLeftRightHom g i
  let q := hg.linearMapLeftRightHom f p
  have hij (v : V) : j (f v) = g (i v) := hf.linearMapLeftRightHom_comp_apply g i v
  have hpq (m : Fin n → D) : q (g m) = f (p m) := hg.linearMapLeftRightHom_comp_apply f p m
  have hj : q.comp j = LinearMap.id := by
    apply hf.algHom_ext
    intro v
    rw [LinearMap.comp_apply,hij,hpq]
    exact congrArg f (DFunLike.congr_fun hi v)
  apply baseChange_retract hg.dual p.dualMap i.dualMap q.dualMap j.dualMap
  · intro l
    ext v
    exact congrArg l (DFunLike.congr_fun hi v)
  · intro l
    ext w
    exact congrArg l (DFunLike.congr_fun hj w)
  · intro l
    apply hg.algHom_ext
    intro m
    rw [IsBaseChange.toDual_comp_apply,LinearMap.dualMap_apply,LinearMap.dualMap_apply,hpq,
      IsBaseChange.toDual_comp_apply]
  · intro l
    apply hf.algHom_ext
    intro v
    rw [IsBaseChange.toDual_comp_apply,LinearMap.dualMap_apply,LinearMap.dualMap_apply,hij,
      IsBaseChange.toDual_comp_apply]

end IsoComm.V23.Koszul
