import Proof.V23GeometricPoints

/-!
# Testing maps from point-supported objects on a single chart

For a map between sheaves the source needs to be quasi-coherent, but
the target may be arbitrary. A section in the source that is supported
where t is invertible has zero image if its image vanishes on D(t).
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Modules IsoComm.V19.Hilb.Affine IsoComm.V19.Hilb.Affine.Descent
open Glued Smooth External Cx Cech.Direct IsoComm.V23.Detection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

variable {X : Scheme.{0}} {R : CommRingCat.{0}} {M N : X.Modules} [M.IsQuasicoherent]

lemma chart_zero (a : Spec R ⟶ X) [IsOpenImmersion a]
    (f : M ⟶ N) (hf : (chartFunctor a).map f = 0)
    (V : X.Opens) (hV : V ≤ a ''ᵁ ⊤) (x : Γ(M,V)) : f.app V x = 0 := by
  have h : Local.global f (a ''ᵁ ⊤) = 0 := by
    apply (Local.readTop a).injective
    rw [map_zero]
    exact congrArg ModuleCat.Hom.hom hf
  exact congrArg (fun k : Local M N (a ''ᵁ ⊤) => Local.app k hV x) h

lemma zero_on_atlas {d : ℕ} {C : Atlas d} {K L : C.scheme.Modules} [K.IsQuasicoherent]
    (f : K ⟶ L) (h : ∀ S hS, (chartFunctor (C.chartMap S hS)).map f = 0) : f = 0 := by
  ext V x
  let U (i : Patch d) := V ⊓ (C.chartMap i.val i.property ''ᵁ ⊤)
  have hu : V ≤ iSup U := by
    intro y hy
    obtain ⟨S,hS,z,rfl⟩ := C.chart_cover y
    exact Opens.mem_iSup.mpr ⟨⟨S,hS⟩,hy,z,trivial,rfl⟩
  change f.app V x = 0
  apply local_eq (M:=L) U (fun _ => inf_le_left) hu
  intro i
  rw [raw_hom,map_zero]
  exact chart_zero _ _ (h i.val i.property) _ inf_le_right _

lemma spec_detect (L : (Spec R).Modules) (t b : R) (z : sect L)
    (h : (1 - b*t) • z = 0)
    (hr : raw L ((Spec R).basicOpen_le ((Scheme.ΓSpecIso R).inv t)) z = 0) :
    z = 0 := by
  apply section_detect L (isAffineOpen_top _) ((Scheme.ΓSpecIso R).inv t) z _ hr
  refine ⟨(Scheme.ΓSpecIso R).inv b,?_⟩
  rw [spec_smul] at h
  simpa only [map_sub,map_one,map_mul] using h

lemma zero_over_chart (a : Spec R ⟶ X) [IsOpenImmersion a]
    (f : M ⟶ N) {B : CommRingCat.{0}} (c : Spec B ⟶ X) [IsOpenImmersion c]
    (hf : (chartFunctor c).map f = 0)
    (t : R) (ht : a ''ᵁ (PrimeSpectrum.basicOpen t) ≤ c ''ᵁ ⊤)
    (hb : ∃ b : R, ∀ x : Sec a M, (1 - b*t) • x = 0) :
    (chartFunctor a).map f = 0 := by
  obtain ⟨b,hb⟩ := hb
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply spec_detect (N.restrict a) t b
  · exact ((_root_.map_smul ((chartFunctor a).map f).hom (1 - b*t) x).symm.trans
      ((congrArg ((chartFunctor a).map f) (hb x)).trans (map_zero _)))
  · change raw (N.restrict a) _ (((restrictFunctor a).map f).app ⊤ x) = 0
    rw [raw_hom]
    apply chart_zero c f hf
    rw [basicOpen_eq_of_affine]
    exact ht

end IsoComm.V19.Hilb.Geometric
