import Proof.V19CovPuncStalk
import Proof.V19CovGeoFiber

/-!
# The Hilbert–Chow equations in affine test algebras
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Hilb.Frame Hilb.Smooth Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {S : Finset (Fin (count n m))} {T L : Type} [CommRing T]
    [Algebra ℂ T] [Field L] [Algebra ℂ L]

def cycle (F : Global.Points n m T) : Symmetric.B n m →+* T :=
  (Spec.map_surjective (F.val ≫ Glued.hilbertChow n m)).choose.hom

lemma cycle_eq (F : Global.Points n m T) :
    Spec.map (CommRingCat.ofHom (cycle F)) = F.val ≫ Glued.hilbertChow n m :=
  (Spec.map_surjective (F.val ≫ Glued.hilbertChow n m)).choose_spec

lemma spec_inj {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B}
    (h : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g)) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

lemma cycle_pull (F : Global.Points n m T) (g : T →ₐ[ℂ] L) :
    cycle (Global.pull F g) = g.toRingHom.comp (cycle F) := by
  apply spec_inj
  rw [cycle_eq]
  change (Global.contramap g ≫ F.val) ≫ Glued.hilbertChow n m =
    Spec.map (CommRingCat.ofHom (cycle F) ≫ CommRingCat.ofHom g.toRingHom)
  rw [Spec.map_comp,cycle_eq,Category.assoc]

lemma cycle_chart (a : ↥S) (f : A S →ₐ[ℂ] T) :
    cycle (Global.chart a f) = f.toRingHom.comp (Symmetric.chow S) := by
  apply spec_inj
  rw [cycle_eq]
  change (Global.contramap f ≫ Glued.baseMap S (Global.has a)) ≫ Glued.hilbertChow n m = _
  rw [Category.assoc,Glued.baseMap_hilbertChow,Glued.cycle,Global.contramap,← Spec.map_comp]
  rfl

lemma field_chart (F : Global.Points n m L) : Global.OnChart F := by
  let q : PrimeSpectrum L := ⟨⊥,inferInstance⟩
  obtain ⟨S,hS,h⟩ := (Glued.bAtlas n m).chart_cover (F.val q)
  let a : ↥S := ⟨hS.choose,hS.choose_spec⟩
  refine ⟨S,a,Global.chart_of_range F a ?_⟩
  rintro _ ⟨x,rfl⟩
  rw [show x = q from Subsingleton.elim (α:=PrimeSpectrum L) x q]
  exact h

lemma field_condition [IsAlgClosed L] [CharZero L] (F : Global.Points n m L)
    (u : R n m →ₐ[ℂ] L) :
    (∀ r : Symmetric.B n m, cycle F r = u r.val) ↔
      (∀ i, (Global.classify n m L F).val.x i = u (zx m i) ∧
        (Global.classify n m L F).val.y i = u (zy m i)) ∧
      tupleTest (tuple u) (Global.classify n m L F).val.I := by
  obtain ⟨S,a,f,rfl⟩ := field_chart F
  rw [cycle_chart,Global.classify_chart]
  exact field_iff a f u

end IsoComm.V19.Hilb.Punctual
