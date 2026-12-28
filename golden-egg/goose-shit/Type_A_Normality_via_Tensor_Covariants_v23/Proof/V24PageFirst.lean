import Proof.V24PageAbutment

/-! # The first page is termwise cohomology in the row degree -/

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

variable (p b a : ℤ) (h : p+b=a)

def move : (DerivedCategory.Plus.singleFunctor A p ⋙ H F G a) ≅
    (DerivedCategory.Plus.singleFunctor A 0 ⋙ H F G b) :=
  let e := ((homologyFunctor B 0).shiftIso p b a h).symm
  let e' := (F.commShiftIso p).symm
  let e'' := (DerivedCategory.Plus.singleFunctors A).shiftIso p 0 p (by omega)
  Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor A p ⋙ F)
      (Functor.isoWhiskerRight e G) ≪≫
    Functor.isoWhiskerLeft (DerivedCategory.Plus.singleFunctor A p)
      (Functor.isoWhiskerRight e' (homologyFunctor B b ⋙ G)) ≪≫
    Functor.isoWhiskerRight e'' (H F G b)

/-- The first page in total grading. -/
def initial (K : CochainComplex A ℤ) : (couple F G K).E p a ≅
    (H F G b).obj ((DerivedCategory.Plus.singleFunctor A 0).obj (K.X p)) :=
  (move F G p b a h).app (K.X p)

/-- The first page in the usual bidegrees `(p,b)`. -/
def first (K : CochainComplex A ℤ) :
    ((couple F G K).spectral.page 1).X (p,b) ≅
      (H F G b).obj ((DerivedCategory.Plus.singleFunctor A 0).obj (K.X p)) :=
  ((couple F G K).first p (p+b)).toModuleIso ≪≫ initial F G p b _ rfl K

variable {K L : CochainComplex A ℤ} (f : K ⟶ L)

lemma initial_nat :
    ModuleCat.ofHom ((coupleMap F G f).E p a) ≫ (initial F G p b a h L).hom =
      (initial F G p b a h K).hom ≫ (H F G b).map
        ((DerivedCategory.Plus.singleFunctor A 0).map (f.f p)) :=
  (move F G p b a h).hom.naturality (f.f p)

lemma first_nat :
    ((coupleMap F G f).spectral.hom 1).f (p,b) ≫ (first F G p b L).hom =
      (first F G p b K).hom ≫ (H F G b).map
        ((DerivedCategory.Plus.singleFunctor A 0).map (f.f p)) := by
  have e :
      ((coupleMap F G f).spectral.hom 1).f (p,b) ≫
        ((couple F G L).first p (p+b)).toModuleIso.hom =
      ((couple F G K).first p (p+b)).toModuleIso.hom ≫
        ModuleCat.ofHom ((coupleMap F G f).E p (p+b)) :=
    ModuleCat.hom_ext (LinearMap.ext fun z => (coupleMap F G f).first z)
  rw [first,first,Iso.trans_hom,Iso.trans_hom,← Category.assoc,e,Category.assoc,
    initial_nat F G p b _ rfl f, Category.assoc]

end IsoComm.V23.Page.Local
