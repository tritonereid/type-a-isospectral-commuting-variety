import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Proof.V24PageEdge
import Proof.V24PageTriangle

/-! # Applying a triangulated functor, taking homology and then taking stalks -/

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

abbrev H (a : ℤ) := F ⋙ DerivedCategory.homologyFunctor B a ⋙ G

variable (T : Triangle (DerivedCategory.Plus A)) (hT : T ∈ distTriang _) (a b : ℤ)

/-- The boundary homomorphism of the cohomological functor, zero in
degrees other than the one used in the long exact sequence. -/
def δ : (H F G a).obj T.obj₃ →ₗ[R] (H F G b).obj T.obj₁ :=
  if h : a+1=b then (G.map (HomologySequence.δ (F.mapTriangle.obj T) a b h)).hom else 0

omit [G.PreservesHomology] [G.Additive] [F.IsTriangulated] in
lemma δ_eq (h : a+1=b) :
    δ F G T a b = (G.map (HomologySequence.δ (F.mapTriangle.obj T) a b h)).hom :=
  dite_eq_left h

lemma exact_map {S : ShortComplex B} (h : S.Exact) :
    Function.Exact (G.map S.f).hom (G.map S.g).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map G)).mp (h.map G)

include hT in
lemma exact₂ :
    Function.Exact ((H F G a).map T.mor₁).hom ((H F G a).map T.mor₂).hom :=
  exact_map G (HomologySequence.exact₂ _ (F.map_distinguished T hT) a)

include hT in
lemma exact₃ (hab : a+1=b) :
    Function.Exact ((H F G a).map T.mor₂).hom (δ F G T a b) := by
  rw [δ_eq F G T a b hab]
  exact exact_map G (HomologySequence.exact₃ _ (F.map_distinguished T hT) a b hab)

include hT in
lemma exact₁ (hab : a+1=b) :
    Function.Exact (δ F G T a b) ((H F G b).map T.mor₁).hom := by
  rw [δ_eq F G T a b hab]
  exact exact_map G (HomologySequence.exact₁ _ (F.map_distinguished T hT) a b hab)

omit [G.PreservesHomology] [G.Additive] [F.IsTriangulated] in
lemma δ_nat {T' : Triangle (DerivedCategory.Plus A)} (u : T ⟶ T') (hab : a+1=b)
    (x : (H F G a).obj T.obj₃) :
    (H F G b).map u.hom₁ (δ F G T a b x) = δ F G T' a b ((H F G a).map u.hom₃ x) := by
  rw [δ_eq F G T a b hab,δ_eq F G T' a b hab]
  have e := (homologyFunctor B 0).homologySequenceδ_naturality (F.mapTriangle.map u) a b hab
  have e' := congrArg G.map e
  rw [Functor.map_comp,Functor.map_comp] at e'
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e'.symm) x

end IsoComm.V23.Page.Local
