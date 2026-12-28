import Proof.V19CxFrameNatural
import Proof.V19DepthFrameUniversal

/-!
# The universal property of each finite intersection of monomial charts
-/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Interpolation Smooth Matrix MvPolynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 550000
variable {n m : ℕ} {S : Finset (Fin (count n m))} {T B : Type*} [CommRing T] [CommRing B]


variable [Algebra ℂ T]

theorem point_unique (a : ↥S) (I : Chart S T) (x y : Fin n → T) :
    ∃! f : A S →ₐ[ℂ] T, point a f = (I,x,y) := by
  obtain ⟨f,hf,hu⟩ := universal a (I.table a) (I.table_plus a) x y
  exact ⟨f,(point_iff _ _ _ _ _).mpr hf,
    fun g hg => hu g ((point_iff _ _ _ _ _).mp hg)⟩

theorem point_bijective (a : ↥S) : Function.Bijective (point (T:=T) a) := by
  constructor
  · intro f g e
    exact (point_unique a (point a g).1 (point a g).2.1 (point a g).2.2).unique e rfl
  · rintro ⟨I,x,y⟩
    exact (point_unique a I x y).exists

def represent (a : ↥S) (T : Type*) [CommRing T] [Algebra ℂ T] :
    (A S →ₐ[ℂ] T) ≃ Marked S T := Equiv.ofBijective _ (point_bijective a)

lemma represent_ideal (a : ↥S) (f : A S →ₐ[ℂ] T) :
    (represent a T f).1.val = (family a).map (MvPolynomial.map f.toRingHom) :=
  point_ideal a f

theorem represent_natural [Algebra ℂ B] (a : ↥S) (f : A S →ₐ[ℂ] T)
    (g : T →ₐ[ℂ] B) :
    represent a B (g.comp f) = transport a g.toRingHom (represent a T f) :=
  point_natural a f g

theorem represent_restrict {W : Finset (Fin (count n m))} (a : ↥S) (b : ↥W) (h : S ⊆ W)
    (f : A W →ₐ[ℂ] T) :
    represent a T (f.comp (restrictCoeffs h)) = restrictFamily h (represent b T f) :=
  point_restrict a b h f

theorem represent_inverse (a : ↥S) (I : Marked S T) :
    (family a).map (MvPolynomial.map ((represent a T).symm I).toRingHom) = I.1.val ∧
    ((represent a T).symm I ∘ sx S) = I.2.1 ∧ ((represent a T).symm I ∘ sy S) = I.2.2 := by
  have e := (represent a T).apply_symm_apply I
  exact ⟨(represent_ideal _ _).symm.trans (congrArg (fun u => u.1.val) e),
    congrArg (fun u => u.2.1) e,congrArg (fun u => u.2.2) e⟩

end IsoComm.V19.Hilb.Frame

