import Proof.V24TestPushTriangle

/-!
# Comparison of the fibers of two restriction arrows

The completion is chosen using the triangle axiom on the rotated
triangles. Its compatibility with the two given isomorphisms keeps
track of the inclusion of the ideal into the structure sheaf.
-/

noncomputable section
namespace IsoComm.V23.SingleMark
open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {B : Type 1} [Category.{0} B] [Abelian B]
  {S T : Triangle (DerivedCategory B)}
  (hs : S ∈ distTriang (DerivedCategory B)) (ht : T ∈ distTriang (DerivedCategory B))
  (u : S.obj₂ ≅ T.obj₂) (v : S.obj₃ ≅ T.obj₃)
  (h : S.mor₂ ≫ v.hom = u.hom ≫ T.mor₂)

def compareTriangles : S ≅ T :=
  (rotate _).preimageIso (isoTriangleOfIso₁₂ S.rotate T.rotate
    (rot_of_distTriang _ hs) (rot_of_distTriang _ ht) u v h)

lemma middle : (compareTriangles hs ht u v h).hom.hom₂ = u.hom := by
  let e := isoTriangleOfIso₁₂ S.rotate T.rotate
    (rot_of_distTriang _ hs) (rot_of_distTriang _ ht) u v h
  have he : (rotate _).map (compareTriangles hs ht u v h).hom = e.hom :=
    Functor.map_preimage _ _
  exact congrArg (fun f : S.rotate ⟶ T.rotate => f.hom₁) he

def compareFibers : S.obj₁ ≅ T.obj₁ :=
  Triangle.π₁.mapIso (compareTriangles hs ht u v h)

theorem inclusion :
    S.mor₁ ≫ u.hom = (compareFibers hs ht u v h).hom ≫ T.mor₁ := by
  rw [← middle hs ht u v h]
  exact (compareTriangles hs ht u v h).hom.comm₁


end IsoComm.V23.SingleMark
