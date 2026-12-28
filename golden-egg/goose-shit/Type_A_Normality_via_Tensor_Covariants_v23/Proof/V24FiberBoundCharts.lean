import Proof.V24FiberBoundFrame
import Proof.V19CovProcesiMain
import Proof.V23AtlasCover
import Proof.V23AtlasSections

/-!
# Coordinate rings of the affine charts

The transition ratios in the determinant atlas are viewed as sections
of the actual structure sheaf. We identify their basic opens and the
restriction maps on intersections.
-/

noncomputable section
namespace IsoComm.V23.FiberBound
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open V19 V19.Cech V19.Cech.Direct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 95000
variable {X : Scheme.{0}} {t : ℕ}
open V19.Hilb.Glued V19.Hilb.Procesi

lemma basic_sections {A : CommRingCat.{0}} (q : Spec A ⟶ X) [IsOpenImmersion q]
    (W : X.Opens) (e : W = q ''ᵁ ⊤) (r : A) :
    X.basicOpen ((sections q W e).inv r) = q ''ᵁ PrimeSpectrum.basicOpen r := by
  subst W
  rw [← basicOpen_eq_of_affine, Scheme.image_basicOpen]
  simp [sections]

lemma scalar_sections {A B : CommRingCat.{0}} {q : Spec B ⟶ X} [IsOpenImmersion q]
    {p : X ⟶ Spec A} {g : A ⟶ B} (h : q ≫ p = Spec.map g)
    (W : X.Opens) (e : W = q ''ᵁ ⊤) (r : A) :
    (sections q W e).hom (ringRes (show W ≤ ⊤ from le_top) (coeff p ⊤ r)) = g r := by
  subst W
  rw [← chart_scalar h]
  simp [sections]

variable (C : Atlas t) {S T : Finset (Fin t)}

abbrev domain (S : Finset (Fin t)) (hS : S.Nonempty) :=
  (C.chartMap S hS).opensRange

def read (S : Finset (Fin t)) (hS : S.Nonempty) :
    Γ(C.scheme,domain C S hS) ≅ C.B S :=
  sections (C.chartMap S hS) _ (by simp [domain])

lemma read_res (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : Γ(C.scheme,domain C S hS)) :
    (read C T hT).hom (ringRes (C.range_le h hS hT) x) =
      C.step h ((read C S hS).hom x) := by
  have e := sections_restrict (f:=C.chartMap T hT) (g:=C.chartMap S hS)
    (U:=domain C T hT) (V:=domain C S hS)
    (by simp [domain]) (by simp [domain]) (F:=CommRingCat.ofHom (C.step h))
    (C.chart_comp h hS hT) (C.range_le h hS hT)
  exact ConcreteCategory.congr_hom e x

lemma intersection (hS : S.Nonempty) (hT : T.Nonempty) :
    domain C S hS ⊓ domain C T hT = domain C (S ∪ T) (hS.mono Finset.subset_union_left) :=
  le_antisymm (fun x hx => C.chart_inter hS hT x hx.1 hx.2)
    (le_inf (C.range_le Finset.subset_union_left hS _) (C.range_le Finset.subset_union_right hT _))

abbrev ratio (i j : Fin t) :=
  C.weight {i} ⟨i, Finset.mem_singleton_self i⟩ j

lemma basic_overlap (i j : Fin t) (h : ratio C i i = 1) :
    C.scheme.basicOpen ((read C {i} (Finset.singleton_nonempty i)).inv (ratio C i j)) =
      C.opens i ⊓ C.opens j := by
  let S : Finset (Fin t) := {i} ∪ {j}
  have hi : ({i} : Finset (Fin t)).Nonempty := Finset.singleton_nonempty i
  have hj : ({j} : Finset (Fin t)).Nonempty := Finset.singleton_nonempty j
  have hsub : ({i} : Finset (Fin t)) ⊆ S := Finset.subset_union_left
  have hS : S.Nonempty := hi.mono hsub
  let a : ↥({i} : Finset (Fin t)) := ⟨i, Finset.mem_singleton_self i⟩
  have eq (x : PrimeSpectrum (C.B {i})) :
      x ∈ Set.range (C.incl hsub) ↔ x ∈ PrimeSpectrum.basicOpen (ratio C i j) := by
    rw [C.in_incl hsub a]
    change (∀ k ∈ S, ratio C i k ∉ x.asIdeal) ↔ ratio C i j ∉ x.asIdeal
    simp [S, h, x.isPrime.one_notMem]
  change C.scheme.basicOpen ((sections (C.chartMap {i} hi) _ _).inv _) =
    domain C {i} hi ⊓ domain C {j} hj
  rw [basic_sections, intersection]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := (eq x).mpr hx
    exact ⟨y,(congrArg (fun f : C.chart S ⟶ C.scheme => f y) (C.chart_comp hsub hi hS)).symm⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨C.incl hsub y, (eq _).mp ⟨y,rfl⟩,
      congrArg (fun f : C.chart S ⟶ C.scheme => f y) (C.chart_comp hsub hi hS)⟩

end IsoComm.V23.FiberBound
