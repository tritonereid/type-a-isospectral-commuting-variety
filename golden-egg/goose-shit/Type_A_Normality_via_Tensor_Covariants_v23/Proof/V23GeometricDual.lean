import Proof.V23GeometricMap
import Proof.V19CovProcesiDualDiagram
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dual Procesi sheaf and its two operators

The dual restriction diagram is effective. On each affine chart its
descended sheaf is the linear dual of sections of the actual finite
direct image. This identification preserves the evaluation pairing
on intersections and identifies both operators with precomposition.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open scoped Classical
open Scheme.Modules Glued IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent External Smooth Cx Coloring
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S T : Finset (Fin (count n m))}

abbrev dualBundle (n m : ℕ) : (Glued.base n m).Modules :=
  (Procesi.dualDiagram n m).glue

def dualChart (hS : S.Nonempty) :
    Sec (baseMap S hS) (dualBundle n m) ≃ₗ[A S] Dual S :=
  (Procesi.dualDiagram n m).sections ⟨S,hS⟩

def dualSections (hS : S.Nonempty) :
    Sec (baseMap S hS) (dualBundle n m) ≃ₗ[A S]
      Module.Dual (A S) (Sec (baseMap S hS) (Procesi.P n m)) :=
  (dualChart hS).trans (Procesi.chartDual S hS).symm

lemma dualSections_value (hS : S.Nonempty) (x : Sec (baseMap S hS) (dualBundle n m))
    (y : Sec (baseMap S hS) (Procesi.P n m)) :
    dualSections hS x y = dualChart hS x (Procesi.chart S hS y) := rfl

lemma dualChart_natural (hS : S.Nonempty) (h : S ⊆ T)
    (x : Sec (baseMap S hS) (dualBundle n m)) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (bAtlas n m) h hS
    dualChart (hS.mono h)
      (openStep (dualBundle n m) (baseMap_comp h hS (hS.mono h)) x) =
      dualRes hS h (dualChart hS x) :=
  (Procesi.dualDiagram n m).sections_natural (i:=⟨S,hS⟩) (j:=⟨T,hS.mono h⟩) h x

theorem dualSections_natural (hS : S.Nonempty) (h : S ⊆ T)
    (x : Sec (baseMap S hS) (dualBundle n m))
    (y : Sec (baseMap S hS) (Procesi.P n m)) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (bAtlas n m) h hS
    dualSections (hS.mono h)
      (openStep (dualBundle n m) (baseMap_comp h hS (hS.mono h)) x)
      (openStep (Procesi.P n m) (baseMap_comp h hS (hS.mono h)) y) =
      inclBase h (dualSections hS x y) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
    Diagram.openInclusion (bAtlas n m) h hS
  rw [dualSections_value,dualSections_value,dualChart_natural,
    Procesi.chart_natural h hS (hS.mono h)]
  exact dualRes_apply hS h (dualChart hS x) (Procesi.chart S hS y)

theorem dualBundle_free (n m : ℕ) :
    (dualBundle n m).IsFiniteType ∧ (dualBundle n m).IsLocallyFree := by
  apply Procesi.of_trivialAt
  intro x
  obtain ⟨S,hS,p,rfl⟩ := (bAtlas n m).chart_cover x
  have := Procesi.finite hS
  have := Procesi.projective hS
  have : Module.Finite (A S) (Sec (baseMap S hS) (dualBundle n m)) :=
    Module.Finite.equiv (dualChart hS).symm
  have : Module.Projective (A S) (Sec (baseMap S hS) (dualBundle n m)) :=
    Module.Projective.of_equiv' (dualChart hS).symm
  exact Procesi.trivialOfProjective (dualBundle n m) (baseMap S hS) p

instance dualBundle_finite (n m : ℕ) : (dualBundle n m).IsFiniteType :=
  (dualBundle_free n m).1

instance dualBundle_locallyFree (n m : ℕ) : (dualBundle n m).IsLocallyFree :=
  (dualBundle_free n m).2

lemma dualS_natural (hS : S.Nonempty) (h : S ⊆ T) (σ : Orderings m) (x : Dual S) :
    dualS T σ (dualRes hS h x) = dualRes hS h (dualS S σ x) := by
  apply dual_ext (hS.mono h)
  intro p
  let y := onChart S p
  change dualRes hS h x (orderedRes h (permMap S σ⁻¹ y)) =
    dualRes hS h (dualS S σ x) (orderedRes h y)
  rw [dualRes_apply,dualRes_apply]
  rfl

lemma dualQ_natural (hS : S.Nonempty) (h : S ⊆ T) (p : R n m) (x : Dual S) :
    dualQ T p (dualRes hS h x) = dualRes hS h (dualQ S p x) := by
  apply dual_ext (hS.mono h)
  intro q
  let y := onChart S q
  change dualRes hS h x (orderedRes h (multMap S p y)) =
    dualRes hS h (dualQ S p x) (orderedRes h y)
  rw [dualRes_apply,dualRes_apply]
  rfl

def dualPermutation (n : ℕ) (σ : Orderings m) :
    Cartesian.Morphism (Procesi.dualDiagram n m) (Procesi.dualDiagram n m) where
  app i := dualS i.val σ
  natural := fun {i _} h => dualS_natural i.property h σ

def dualPolynomial (p : R n m) :
    Cartesian.Morphism (Procesi.dualDiagram n m) (Procesi.dualDiagram n m) where
  app i := dualQ i.val p
  natural := fun {i _} h => dualQ_natural i.property h p

theorem dualSections_perm (hS : S.Nonempty) (σ : Orderings m)
    (x : Sec (baseMap S hS) (dualBundle n m)) :
    dualSections hS ((dualPermutation n σ).descend.app (baseMap S hS ''ᵁ ⊤) x) =
      (Procesi.endSection S hS (Procesi.permutation n σ⁻¹)).dualMap (dualSections hS x) := by
  apply (Procesi.chartDual S hS).injective
  rw [Procesi.chartDual_perm,dualSections,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact (dualPermutation n σ).on_sections ⟨S,hS⟩ x

theorem dualSections_poly (hS : S.Nonempty) (p : R n m)
    (x : Sec (baseMap S hS) (dualBundle n m)) :
    dualSections hS ((dualPolynomial p).descend.app (baseMap S hS ''ᵁ ⊤) x) =
      (Procesi.endSection S hS (Procesi.polynomial p)).dualMap (dualSections hS x) := by
  apply (Procesi.chartDual S hS).injective
  rw [Procesi.chartDual_poly,dualSections,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact (dualPolynomial p).on_sections ⟨S,hS⟩ x

end IsoComm.V19.Hilb.Geometric
