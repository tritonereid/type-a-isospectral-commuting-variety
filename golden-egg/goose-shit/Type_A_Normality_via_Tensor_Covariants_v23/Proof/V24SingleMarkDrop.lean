import Proof.V24SingleMarkOpen
import Proof.V24SingleMarkStalk

/-!
# Removing factors outside the incidence locus

On the inverse image of the open, all discarded factors become unit
ideals. The comparison is the sheaf map obtained by dropping factors.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 300000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}
open AlgebraicGeometry CategoryTheory TensorProduct V19.Hilb.Glued V19.Hilb.Geometric
  V19.Hilb.Smooth V19.Hilb.Affine.Descent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsoComm.V23.Taut

open Scheme.Modules Hilb.Affine

lemma drop_value (hS : S.Nonempty) (h : D ⊆ E) (x : idealProduct S E) :
    sectionsMap (dropMap n h) (orderedMap S hS) (productRead hS E x) =
      productRead hS D (includeIdeal S h x) := productRead_map hS h x

lemma drop_injective (hS : S.Nonempty) (h : D ⊆ E) :
    Function.Injective (sectionsMap (dropMap n h) (orderedMap S hS)) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (productRead hS E).surjective x
  obtain ⟨y,rfl⟩ := (productRead hS E).surjective y
  rw [drop_value,drop_value] at e
  have w := congrArg (fun a : idealProduct S D => a.val) ((productRead hS D).injective e)
  exact congrArg (productRead hS E) (Subtype.ext w)

lemma chart_point (hS : S.Nonempty) (p : PrimeSpectrum (U S)) :
    projection n m (orderedMap S hS p) =
      PrimeSpectrum.comap (chartHom S) p := by
  rw [← Scheme.Hom.comp_apply,projection_chart]
  rfl

lemma drop_lift (hS : S.Nonempty) (h : D ⊆ E) (p : PrimeSpectrum (U S))
    (hp : projection n m (orderedMap S hS p) ∈ awayFromOthers n D)
    (y : Sec (orderedMap S hS) (productSheaf n D)) :
    ∃ u ∈ p.asIdeal.primeCompl, ∃ x, sectionsMap (dropMap n h) (orderedMap S hS) x = u • y := by
  rw [chart_point] at hp
  obtain ⟨b,hb,he⟩ := (clearing _).mp hp
  obtain ⟨y,rfl⟩ := (productRead hS D).surjective y
  let u := (chartHom S b) ^ Dᶜ.card
  let x : idealProduct S E := ⟨u * y.val, restore he y⟩
  refine ⟨u,p.asIdeal.primeCompl.pow_mem (show chartHom S b ∈ p.asIdeal.primeCompl from hb) _,
    productRead hS E x,?_⟩
  rw [drop_value,← _root_.map_smul (productRead hS D)]
  rfl

lemma at_ordered_chart (hS : S.Nonempty) (h : D ⊆ E) (p : PrimeSpectrum (U S))
    (hp : projection n m (orderedMap S hS p) ∈ awayFromOthers n D) :
    IsIso ((stalk (orderedMap S hS p)).map (dropMap n h)) := by
  apply transport (restrictStalkNatIso (orderedMap S hS) p)
  have h₁ : ((restrictFunctor (orderedMap S hS)).obj (productSheaf n E)).IsQuasicoherent := by
    have : (productSheaf n E).IsQuasicoherent := orderedSheaf_qc _
    infer_instance
  have h₂ : ((restrictFunctor (orderedMap S hS)).obj (productSheaf n D)).IsQuasicoherent := by
    have : (productSheaf n D).IsQuasicoherent := orderedSheaf_qc _
    infer_instance
  exact at_chart (B := .of (U S)) p ((restrictFunctor (orderedMap S hS)).map (dropMap n h))
    (drop_injective hS h) (drop_lift hS h p hp)

theorem drop_at_stalk (h : D ⊆ E) (x : Glued.ordered m n)
    (hx : projection n m x ∈ awayFromOthers n D) :
    IsIso ((stalk x).map (dropMap n h)) := by
  obtain ⟨S,hS,p,rfl⟩ := (uAtlas m n).chart_cover x
  exact at_ordered_chart hS h p hx

theorem drop_on_open (h : D ⊆ E) {V : (Spec (targetRing n m)).Opens}
    (hV : V ≤ awayFromOthers n D) :
    IsIso ((restrictFunctor (projection n m ⁻¹ᵁ V).ι).map (dropMap n h)) :=
  on_open _ _ fun x hx => drop_at_stalk h x (hV hx)


end IsoComm.V23.SingleMark
