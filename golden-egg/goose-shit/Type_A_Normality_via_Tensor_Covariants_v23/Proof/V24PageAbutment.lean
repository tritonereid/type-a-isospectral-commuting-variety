import Proof.V24PageDerived

/-! # Identifying the filtered object with the hypercohomology of the complex -/

noncomputable section
namespace IsoComm.V23.Page.Local
open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A]
variable {B : Type u} [Category.{v} B] [Abelian B]
variable {R : Type} [CommRing R] (F : DerivedCategory.Plus A ⥤ DerivedCategory B)
  [F.CommShift ℤ] [F.IsTriangulated] (G : B ⥤ ModuleCat.{0} R) [G.Additive] [G.PreservesHomology]

open Cut

variable (K : CochainComplex A ℤ) [K.IsStrictlyGE 0]

abbrev image : DerivedCategory.Plus A :=
  DerivedCategory.Plus.Q.obj ⟨K,0,inferInstance⟩

def underlying : D K 0 ⟶ image K := ObjectProperty.homMk (Q.map (inc K 0))

instance : IsIso (underlying K) := by
  have := inc_full K le_rfl
  have : IsIso (DerivedCategory.Plus.ι.map (underlying K)) := by
    change IsIso (Q.map (inc K 0))
    infer_instance
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

/-- Identify the zeroth column of the decreasing filtration. -/
def abutment (a : ℤ) : (couple F G K).D 0 a ≅ (H F G a).obj (image K) :=
  (H F G a).mapIso (asIso (underlying K))

variable {K} {L : CochainComplex A ℤ} [L.IsStrictlyGE 0] (f : K ⟶ L)

def imageMap : image K ⟶ image L := ObjectProperty.homMk (Q.map f)

lemma underlying_nat : mapD f 0 ≫ underlying L = underlying K ≫ imageMap f := by
  apply DerivedCategory.Plus.ι.map_injective
  change Q.map (Cut.map f 0) ≫ Q.map (inc L 0) = Q.map (inc K 0) ≫ Q.map f
  rw [← Functor.map_comp,← Functor.map_comp,inc_nat]

lemma abutment_nat (a : ℤ) :
    ModuleCat.ofHom ((coupleMap F G f).D 0 a) ≫ (abutment F G L a).hom =
      (abutment F G K a).hom ≫ (H F G a).map (imageMap f) := by
  change (H F G a).map (mapD f 0) ≫ (H F G a).map (underlying L) =
    (H F G a).map (underlying K) ≫ (H F G a).map (imageMap f)
  rw [← Functor.map_comp,← Functor.map_comp,underlying_nat]

end IsoComm.V23.Page.Local
