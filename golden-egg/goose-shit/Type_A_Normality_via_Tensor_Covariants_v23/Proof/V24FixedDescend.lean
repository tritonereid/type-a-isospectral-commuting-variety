import Proof.V24FixedUniversal
import Proof.V23DetectionDescend

/-!
# Descent of a normalized averaging operator

This criterion verifies the splitting on the affine intersection modules,
then produces actual sheaf maps with the same identities. No flatness or
local freeness hypotheses are required on the two sheaves.
-/

noncomputable section
namespace IsoComm.V23.Fixed
open AlgebraicGeometry CategoryTheory Scheme.Modules
open V19 V19.Hilb V19.Hilb.Glued V19.Hilb.Affine
open V19.Hilb.Affine.Descent V19.Hilb.Affine.Descent.Cartesian
open scoped Classical
set_option maxHeartbeats 560000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {d : ℕ} {C : Atlas d} {D E : Cartesian C}
variable {G : Type} [Fintype G]

lemma sections_sum (u : G → Morphism D E) (i : Patch d) (x : Sec (chart C i) D.glue) :
    E.sections i ((∑ g, (u g).descend).app (domain C i) x) =
      ∑ g, (u g).app i (D.sections i x) := by
  change Detection.evaluateMap (E:=E) (D:=D) i x (∑ g, (u g).descend) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun g _ => (u g).on_sections i x)

def scalarMorphism (D : Cartesian C) (w : ∀ i : Patch d, C.B i.val)
    (hw : ∀ {i j : Patch d} (h : i ≤ j), C.step h (w i) = w j) : Morphism D D where
  app i := w i • LinearMap.id
  natural := by
    intro i j h x
    change w j • D.step h x = D.step h (w i • x)
    rw [map_smulₛₗ]
    exact congrArg (· • D.step h x) (hw h).symm

/-- Descend a splitting and its group action from the charts. -/
def descendReynolds [Group G] (u : G → Morphism D D)
    (a : Morphism E D) (b : Morphism D E)
    (w : ∀ i : Patch d, C.B i.val)
    (hw : ∀ {i j : Patch d} (h : i ≤ j), C.step h (w i) = w j)
    (hc : ∀ i, w i * (Fintype.card G : C.B i.val) = 1)
    (h1 : ∀ i (x : D.obj i), (u 1).app i x = x)
    (hm : ∀ i g k (x : D.obj i), (u (g * k)).app i x = (u g).app i ((u k).app i x))
    (hs : ∀ i (x : E.obj i), b.app i (a.app i x) = x)
    (ha : ∀ i (x : D.obj i), a.app i (b.app i x) = w i • (∑ g, (u g).app i x)) :
    Reynolds (fun g => (u g).descend) E.glue where
  action := {
    one := by
      apply hom_ext_sections (E := D)
      intro i x
      rw [(u 1).on_sections, h1]
      rfl
    mul := by
      intro g k
      apply hom_ext_sections (E := D)
      intro i x
      rw [Hom.comp_app, ConcreteCategory.comp_apply, (u g).on_sections, (u k).on_sections,
        (u (g * k)).on_sections, hm] }
  incl := a.descend
  proj := b.descend
  weight := (scalarMorphism D w hw).descend
  split := by
    apply hom_ext_sections (E := E)
    intro i x
    rw [Hom.comp_app, ConcreteCategory.comp_apply, b.on_sections, a.on_sections, hs]
    rfl
  norm := by
    apply hom_ext_sections (E := D)
    intro i x
    rw [sections_sum (fun _ : G => scalarMorphism D w hw)]
    change ∑ _ : G, w i • D.sections i x = D.sections i x
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (C.B i.val),
      smul_smul, mul_comm, hc, one_smul]
  avg := by
    apply hom_ext_sections (E := D)
    intro i x
    rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      a.on_sections, b.on_sections, (scalarMorphism D w hw).on_sections, sections_sum, ha]
    rfl
  avg' := by
    apply hom_ext_sections (E := D)
    intro i x
    rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      a.on_sections, b.on_sections, sections_sum, (scalarMorphism D w hw).on_sections, ha]
    change _ = ∑ g, (u g).app i (w i • D.sections i x)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ => (map_smul ((u g).app i) _ _).symm

end IsoComm.V23.Fixed
