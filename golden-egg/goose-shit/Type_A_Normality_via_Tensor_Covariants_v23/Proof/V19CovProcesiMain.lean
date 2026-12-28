import Proof.V19CovProcesiDirect
import Proof.V19DepthModDiagram

/-!
# The Procesi bundle as a direct image on the actual determinant atlas
-/

noncomputable section
namespace IsoComm.V19.Hilb.Procesi
open AlgebraicGeometry CategoryTheory
open Hilb.Affine Hilb.Smooth Scheme.Modules Glued
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

lemma sections_restrict {X : Scheme.{0}} {R S : CommRingCat.{0}}
    {f : Spec S ⟶ X} [IsOpenImmersion f] {g : Spec R ⟶ X} [IsOpenImmersion g]
    {U V : X.Opens} (e : U = f ''ᵁ ⊤) (e' : V = g ''ᵁ ⊤)
    {F : R ⟶ S} (c : Spec.map F ≫ g = f) (h : U ≤ V) :
    X.presheaf.map (homOfLE h).op ≫ (sections f U e).hom = (sections g V e').hom ≫ F := by
  refine Eq.trans ?_ (sections_natural e e' (𝟙 X) F (by rw [c,Category.comp_id]) h)
  rw [Scheme.Hom.appLE,Scheme.Hom.id_app,Category.id_comp]

abbrev P (n m : ℕ) : (Glued.base n m).Modules := direct (pr₁ n m)

variable {n m : ℕ} (S : Finset (Fin (count n m))) (hS : S.Nonempty)

abbrev baseOpen := baseMap S hS ''ᵁ ⊤

abbrev overOpen := pr₁ n m ⁻¹ᵁ baseOpen S hS

lemma overOpen_eq : overOpen S hS = orderedMap S hS ''ᵁ ⊤ :=
  (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (cartesian S hS) ⊤).symm

def chartIso : Γ(Glued.ordered n m, overOpen S hS) ≅ CommRingCat.of (U S) :=
  sections (orderedMap S hS) _ (overOpen_eq S hS)

def chart : Sec (baseMap S hS) (P n m) ≃ₗ[A S] U S :=
  affineEquiv (orderedMap S hS) (baseMap S hS) (pr₁ n m) (overOpen_eq S hS)
    (orderedMap_pr₁ S hS)

variable {S} {T : Finset (Fin (count n m))}

theorem chart_natural (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : Sec (baseMap S hS) (P n m)) :
    letI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (inclBase h))) :=
      Diagram.openInclusion (bAtlas n m) h hS
    chart T hT (openStep (P n m) (f:=CommRingCat.ofHom (inclBase h))
      (baseMap_comp h hS hT) x) =
      Subalgebra.inclusion (ordered_mono h) (chart S hS x) := by
  dsimp only
  rw [openStep_apply]
  have hU : overOpen T hT ≤ overOpen S hS := by
    rw [overOpen_eq,overOpen_eq]
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (ordered_mono h)).toRingHom)) :=
      Diagram.openInclusion (uAtlas n m) h hS
    exact Affine.range_mono (orderedMap_comp h hS hT)
  have he := sections_restrict (overOpen_eq T hT) (overOpen_eq S hS)
    (orderedMap_comp h hS hT) hU
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x

end IsoComm.V19.Hilb.Procesi
