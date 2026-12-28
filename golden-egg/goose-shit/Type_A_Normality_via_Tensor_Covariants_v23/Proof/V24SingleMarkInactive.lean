import Proof.V24SingleMarkStructure
import Proof.V24SingleMarkDrop

/-!
# Inactive universal ideals become the unit ideal

The map to the structure sheaf is multiplication of the actual sections.
It is an isomorphism wherever none of the chosen indices is incident.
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

lemma mult_value (hS : S.Nonempty) (x : idealProduct S E) :
    sectionsMap (multMap n E) (orderedMap S hS) (productRead hS E x) =
      unitChart hS x.val := productRead_mul hS x

lemma mult_injective (hS : S.Nonempty) (E : Finset (Fin m)) :
    Function.Injective (sectionsMap (multMap n E) (orderedMap S hS)) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (productRead hS E).surjective x
  obtain ⟨y,rfl⟩ := (productRead hS E).surjective y
  rw [mult_value,mult_value] at e
  exact congrArg (productRead hS E) (Subtype.ext ((unitChart hS).injective e))

lemma mult_lift (hS : S.Nonempty) (h : E ⊆ Dᶜ) (p : PrimeSpectrum (U S))
    (hp : projection n m (orderedMap S hS p) ∈ awayFromOthers n D)
    (y : Sec (orderedMap S hS) (unmarked n m)) :
    ∃ u ∈ p.asIdeal.primeCompl, ∃ x, sectionsMap (multMap n E) (orderedMap S hS) x = u • y := by
  rw [chart_point] at hp
  obtain ⟨b,hb,he⟩ := (clearing _).mp hp
  obtain ⟨y,rfl⟩ := (unitChart hS).surjective y
  let u := (chartHom S b) ^ Dᶜ.card
  have hu : u ∈ idealProduct S E := smaller (universal S) h (avoid_chart he S)
  let x : idealProduct S E := ⟨u * y,Ideal.mul_mem_right _ _ hu⟩
  refine ⟨u,p.asIdeal.primeCompl.pow_mem (show chartHom S b ∈ p.asIdeal.primeCompl from hb) _,
    productRead hS E x,?_⟩
  rw [mult_value,← _root_.map_smul (unitChart hS)]
  rfl

lemma mult_at_chart (hS : S.Nonempty) (h : E ⊆ Dᶜ) (p : PrimeSpectrum (U S))
    (hp : projection n m (orderedMap S hS p) ∈ awayFromOthers n D) :
    IsIso ((stalk (orderedMap S hS p)).map (multMap n E)) := by
  apply transport (restrictStalkNatIso (orderedMap S hS) p)
  have h₁ : ((restrictFunctor (orderedMap S hS)).obj (productSheaf n E)).IsQuasicoherent := by
    have : (productSheaf n E).IsQuasicoherent := orderedSheaf_qc _
    infer_instance
  have h₂ : ((restrictFunctor (orderedMap S hS)).obj (unmarked n m)).IsQuasicoherent := by
    have : (unmarked n m).IsQuasicoherent := orderedSheaf_qc _
    infer_instance
  exact at_chart (B := .of (U S)) p ((restrictFunctor (orderedMap S hS)).map (multMap n E))
    (mult_injective hS E) (mult_lift hS h p hp)

lemma mult_at_stalk (h : E ⊆ Dᶜ) (x : Glued.ordered m n)
    (hx : projection n m x ∈ awayFromOthers n D) :
    IsIso ((stalk x).map (multMap n E)) := by
  obtain ⟨S,hS,p,rfl⟩ := (uAtlas m n).chart_cover x
  exact mult_at_chart hS h p hx

abbrev includeIntoRing (n : ℕ) (E : Finset (Fin m)) :
    productSheaf n E ⟶ structureModule (Glued.ordered m n) :=
  multMap n E ≫ (structureIso n m).inv

theorem inactive (h : E ⊆ Dᶜ) {V : (Spec (targetRing n m)).Opens}
    (hV : V ≤ awayFromOthers n D) :
    IsIso ((restrictFunctor (projection n m ⁻¹ᵁ V).ι).map (includeIntoRing n E)) := by
  rw [includeIntoRing,Functor.map_comp]
  have := on_open (projection n m ⁻¹ᵁ V) (multMap n E)
    fun x hx => mult_at_stalk h x (hV hx)
  infer_instance


end IsoComm.V23.SingleMark
