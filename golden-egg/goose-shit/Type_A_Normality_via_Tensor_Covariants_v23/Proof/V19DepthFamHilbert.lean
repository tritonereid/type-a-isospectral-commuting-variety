import Proof.V19DepthFamRepresent

/-! # The plane Hilbert scheme on arbitrary affine complex test schemes -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]
  [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

/-- Ideals defining finite locally free rank-m closed subschemes of the
relative affine plane over the test ring. -/
abbrev Ideals (m : ℕ) (T : Type) [CommRing T] :=
  {I : Ideal (Plane T) // Module.Finite T (Plane T ⧸ I) ∧
    Module.Projective T (Plane T ⧸ I) ∧
    ∀ p : PrimeSpectrum T, Module.rankAtStalk (Plane T ⧸ I) p = m}

def unpack (n m : ℕ) (T : Type) [CommRing T] :
    Families n m T ≃ Ideals m T × (Fin n → T) × (Fin n → T) where
  toFun P := (⟨P.val.I,P.property⟩,P.val.x,P.val.y)
  invFun F := ⟨⟨F.1.val,F.2.1,F.2.2⟩,F.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def unmark (m : ℕ) (T : Type) [CommRing T] : Families 0 m T ≃ Ideals m T where
  toFun P := ⟨P.val.I,P.property⟩
  invFun I := ⟨⟨I.val,Fin.elim0,Fin.elim0⟩,I.property⟩
  left_inv _ := Subtype.ext (Family.ext rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  right_inv _ := rfl

/-- The Hilbert functor of length-m plane subschemes, without spectators. -/
def hilbert (m : ℕ) (T : Type) [CommRing T] [Algebra ℂ T] :
    {f : Spec (.of T) ⟶ Glued.base 0 m //
      f ≫ Glued.structureMap 0 m = Spec.map (CommRingCat.ofHom (algebraMap ℂ T))} ≃
      Ideals m T :=
  (classify 0 m T).trans (unmark m T)

theorem hilbert_natural (F : Points 0 m T) (g : T →ₐ[ℂ] B) :
    (hilbert m B (pull F g)).val =
      (hilbert m T F).val.map (MvPolynomial.map g.toRingHom) :=
  congrArg Family.I (classify_natural F g)

theorem hilbert_chart {S : Finset (Fin (count 0 m))} (a : ↥S)
    (f : A S →ₐ[ℂ] T) :
    (hilbert m T (chart a f)).val = (family a).map (MvPolynomial.map f.toRingHom) :=
  (congrArg Family.I (classify_chart a f)).trans (point_ideal a f)

end Global
end IsoComm.V19.Hilb.Frame

