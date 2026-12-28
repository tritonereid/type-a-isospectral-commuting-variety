import Proof.V19CxFramePoint

/-!
# Compatibility of the family with test algebras and chart restrictions
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


def transport (a : ↥S) (g : T →+* B) (I : Marked S T) : Marked S B :=
  (I.1.map a g,g ∘ I.2.1,g ∘ I.2.2)

lemma transport_val (a : ↥S) (g : T →+* B) (I : Marked S T) :
    (transport a g I).1.val = I.1.val.map (MvPolynomial.map g) :=
  Chart.map_val _ _ _

theorem point_natural [Algebra ℂ T] [Algebra ℂ B] (a : ↥S)
    (f : A S →ₐ[ℂ] T) (g : T →ₐ[ℂ] B) :
    point a (g.comp f) = transport a g.toRingHom (point a f) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [point_ideal,transport_val,point_ideal,Ideal.map_map]
  exact congrArg (fun e => (family a).map e)
    (RingHom.ext fun p => (MvPolynomial.map_map f.toRingHom g.toRingHom p).symm)

variable {W : Finset (Fin (count n m))}

def restrictFamily (h : S ⊆ W) (I : Marked W T) : Marked S T :=
  (⟨I.1.val,fun i => I.1.property (raiseIndex i h)⟩,I.2)

def restrictCoeffs (h : S ⊆ W) : A S →ₐ[ℂ] A W where
  toRingHom := inclBase h
  commutes' _ := rfl

theorem point_restrict [Algebra ℂ T] (a : ↥S) (b : ↥W) (h : S ⊆ W) (f : A W →ₐ[ℂ] T) :
    point a (f.comp (restrictCoeffs h)) = restrictFamily h (point b f) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change (point a (f.comp (restrictCoeffs h))).1.val = (point b f).1.val
  rw [point_ideal,point_ideal,← family_restrict a b h,Ideal.map_map]
  exact congrArg (fun e => (family a).map e) (RingHom.ext fun p => (MvPolynomial.map_map (inclBase h) f.toRingHom p).symm)

end IsoComm.V19.Hilb.Frame

