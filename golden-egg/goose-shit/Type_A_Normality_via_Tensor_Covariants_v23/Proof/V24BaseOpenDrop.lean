import Proof.V24BaseOpenTensor

/-!
# The factor-removal map with arbitrary coefficients

On the ordered charts a common denominator clears the values of
each dual Procesi operator simultaneously. Thus the map is already
an isomorphism on the relevant local rings before direct image.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
open V19.Hilb.Glued V19.Hilb.Geometric V19.Hilb.External V19.Hilb.Smooth
open V19.Hilb.Affine.Descent V19.Hilb.Affine Interpolation
open TensorProduct
open scoped TensorProduct
variable {n m : ℕ} {S : Finset (Fin (count n m))} {D E : Finset (Fin n)}

section
variable {d : ℕ} {L : Atlas d}
    (P : Cartesian L) {M N : Cartesian L}

def tensorLeft (f : Cartesian.Morphism M N) :
    Cartesian.Morphism (P.tensor M) (P.tensor N) where
  app j := (f.app j).lTensor (P.obj j)
  natural := by
    intro i j h x
    change P.obj i ⊗[L.B i.val] M.obj i at x
    change (f.app j).lTensor (P.obj j) (TensorProduct.map (P.step h) (M.step h) x) =
      TensorProduct.map (P.step h) (N.step h) ((f.app i).lTensor (P.obj i) x)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul x y => rw [map_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,map_tmul,f.natural]

end

abbrev markedDiagram (m : ℕ) (D : Finset (Fin n)) :=
  (Procesi.dualDiagram n m).tensor (idealDiagram m D)

abbrev marked (m : ℕ) (D : Finset (Fin n)) :=
  orderedSheaf (markedDiagram m D)

abbrev dropDual (m : ℕ) (h : D ⊆ E) : marked m E ⟶ marked m D :=
  onOrdered (tensorLeft (Procesi.dualDiagram n m) (SingleMark.dropDiagram m h))

variable (hS : S.Nonempty) (h : D ⊆ E)

abbrev dualRead (hS : S.Nonempty) (D : Finset (Fin n)) :
    Twisted S D ≃ₗ[U S] Sec (orderedMap S hS) (marked m D) :=
  readOrdered (markedDiagram m D) hS

lemma dual_value (a : Twisted S E) :
    sectionsMap (dropDual m h) (orderedMap S hS) (dualRead hS E a) =
      dualRead hS D (dropTensor hS h a) :=
  readOrdered_map (tensorLeft (Procesi.dualDiagram n m) (SingleMark.dropDiagram m h)) hS a

lemma dual_inj : Function.Injective (sectionsMap (dropDual m h) (orderedMap S hS)) := by
  intro x y e
  obtain ⟨x,rfl⟩ := (dualRead hS E).surjective x
  obtain ⟨y,rfl⟩ := (dualRead hS E).surjective y
  rw [dual_value,dual_value] at e
  exact congrArg (dualRead hS E) (drop_inj hS h ((dualRead hS D).injective e))

open Taut
theorem dual_lift (p : PrimeSpectrum (U S))
    (hp : projection m n (orderedMap S hS p) ∈ SingleMark.awayFromOthers m D)
    (y : Sec (orderedMap S hS) (marked m D)) :
    ∃ u ∈ p.asIdeal.primeCompl, ∃ x, sectionsMap (dropDual m h) (orderedMap S hS) x = u • y := by
  rw [SingleMark.chart_point] at hp
  obtain ⟨b,hb,he⟩ := (SingleMark.clearing _).mp hp
  obtain ⟨y,rfl⟩ := (dualRead hS D).surjective y
  let u := (chartHom S b) ^ Dᶜ.card
  let g := External.identify hS D (u • y)
  let f : IdealHom S E :=
    { toFun z := ⟨(g z).val,by
        dsimp only [g]
        rw [identify_mul]
        exact SingleMark.restore he (External.identify hS D y z)⟩
      map_add' x y := Subtype.ext (congrArg (fun a : idealProduct S D => a.val) (map_add g x y))
      map_smul' r x := Subtype.ext (congrArg (fun a : idealProduct S D => a.val) (map_smul g r x)) }
  let x := (External.identify hS E).symm f
  refine ⟨u,p.asIdeal.primeCompl.pow_mem (show chartHom S b ∈ p.asIdeal.primeCompl from hb) _,
    dualRead hS E x,?_⟩
  rw [dual_value,← _root_.map_smul (dualRead hS D)]
  apply congrArg (dualRead hS D)
  apply (External.identify hS D).injective
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  rw [drop_apply]
  unfold x
  rw [LinearEquiv.apply_symm_apply]
  rfl


end IsoComm.V23.BaseOpen
