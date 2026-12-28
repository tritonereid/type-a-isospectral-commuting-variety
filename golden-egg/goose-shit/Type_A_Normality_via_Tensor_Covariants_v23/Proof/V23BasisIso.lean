import Proof.V23Restriction
import Mathlib.Topology.Sheaves.Sheafify

/-! # Sheafification inverts maps invertible on a basis -/

noncomputable section
namespace IsoComm.V23.Affine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum Opposite
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 70000
variable {R : CommRingCat.{0}} {U V : (Spec R).Opens}

open TopCat TopologicalSpace
variable {X : TopCat.{0}} {B : Set (Opens X)}
  {P Q : X.Presheaf AddCommGrpCat.{0}} (hB : Opens.IsBasis B) (u : P ⟶ Q)
  (hu : ∀ U ∈ B, IsIso (u.app (op U)))
include hB hu

lemma basis_stalk (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor _ x).map u) := by
  let f := (TopCat.Presheaf.stalkFunctor _ x).map u
  have hb : ∀ U ∈ B, Function.Bijective (u.app (op U)) :=
    fun U h => @ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ _ (hu U h)
  have h : Function.Bijective f := by
    refine ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hB
      (α := u) (fun U h => (hb U h).1) x,?_⟩
    intro y
    obtain ⟨U,hp,hU,z,rfl⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB Q x y
    obtain ⟨a,rfl⟩ := (hb U hU).2 z
    exact ⟨P.germ U x hp a,TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ u _⟩
  exact (AddEquiv.ofBijective f.hom h).toAddCommGrpIso.isIso_hom

theorem basis_sheaf :
    IsIso ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).map u) := by
  rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
  intro x
  let Z := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x
  have := basis_stalk hB u hu x
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ Q
  have h := congrArg Z.map (toSheafify_naturality (Opens.grothendieckTopology X) u)
  simp only [Functor.map_comp] at h
  exact IsIso.of_isIso_fac_left h.symm

end IsoComm.V23.Affine
