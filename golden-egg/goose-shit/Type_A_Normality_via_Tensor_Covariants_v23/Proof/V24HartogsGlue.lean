import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Gluing local extensions of regular functions

If restriction across an open is bijective on a basis, then it is bijective
on all open sets. Injectivity on overlaps is proved first. It gives the
compatibility of the local extensions needed for the sheaf condition.
-/

noncomputable section
namespace IsoComm.V23.Hartogs

open AlgebraicGeometry TopologicalSpace CategoryTheory Opposite
open scoped Classical
universe u v
variable {X Y : Scheme.{u}}
variable {U V W Z : X.Opens}

/-- The ring homomorphism of restriction. -/
abbrev res (h : V ≤ W) : Γ(X, W) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

lemma res_res (h : V ≤ W) (k : Z ≤ V) (s : Γ(X, W)) :
    res k (res h s) = res (k.trans h) s :=
  (X.presheaf.map_comp_apply (homOfLE h).op (homOfLE k).op s).symm

/-- Every point has arbitrarily small neighborhoods on which all sections
from the intersection with `U` extend uniquely. -/
def LocalExtension (U : X.Opens) : Prop :=
  ∀ (W : X.Opens) (x : W), ∃ V : X.Opens, V ≤ W ∧ x.val ∈ V ∧
    Function.Bijective (res (show V ⊓ U ≤ V from inf_le_left))

lemma LocalExtension.injective (h : LocalExtension U) (W : X.Opens) :
    Function.Injective (res (show W ⊓ U ≤ W from inf_le_left)) := by
  choose V hw hx hb using h W
  intro s t he
  have hc : W ≤ ⨆ i, V i := fun x h => Opens.mem_iSup.mpr ⟨⟨x, h⟩, hx _⟩
  apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf V W (fun i => homOfLE (hw i)) hc
  intro i
  change res (hw i) s = res (hw i) t
  apply (hb i).injective
  have hv : V i ⊓ U ≤ W ⊓ U := inf_le_inf (hw i) le_rfl
  have e := congrArg (res hv) he
  rw [res_res, res_res] at e ⊢
  exact e

theorem LocalExtension.bijective (h : LocalExtension U) (W : X.Opens) :
    Function.Bijective (res (show W ⊓ U ≤ W from inf_le_left)) := by
  refine ⟨h.injective W, ?_⟩
  intro t
  choose V hw hx hb using h W
  have hc : W ≤ ⨆ i, V i := fun x h => Opens.mem_iSup.mpr ⟨⟨x, h⟩, hx _⟩
  have hv (i : W) : V i ⊓ U ≤ W ⊓ U := inf_le_inf (hw i) le_rfl
  choose s hs using fun i => (hb i).surjective (res (hv i) t)
  have he (i : W) {B : X.Opens} (k : B ≤ V i) :
      res (show B ⊓ U ≤ V i from inf_le_left.trans k) (s i) =
        res (show B ⊓ U ≤ W ⊓ U from inf_le_inf (k.trans (hw i)) le_rfl) t := by
    have e := congrArg (res (inf_le_inf k (le_refl U))) (hs i)
    rw [res_res, res_res] at e
    exact e
  have compat (i j : W) :
      res (show V i ⊓ V j ≤ V i from inf_le_left) (s i) = res inf_le_right (s j) := by
    apply h.injective (V i ⊓ V j)
    rw [res_res, res_res]
    exact (he i inf_le_left).trans (he j inf_le_right).symm
  obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf V W
    (fun i => homOfLE (hw i)) hc s compat
  have hc' : W ⊓ U ≤ ⨆ i, V i ⊓ U := by
    intro x h
    exact Opens.mem_iSup.mpr ⟨⟨x, h.1⟩, hx _, h.2⟩
  refine ⟨a, ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun i => V i ⊓ U) _
    (fun i => homOfLE (hv i)) hc'
  intro i
  change res (hv i) (res inf_le_left a) = res (hv i) t
  have hai : res (hw i) a = s i := ha i
  have e := hs i
  rw [← hai, res_res] at e
  rw [res_res]
  exact e

end IsoComm.V23.Hartogs
