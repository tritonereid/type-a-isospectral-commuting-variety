import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotient modules over the global coordinate ring

A chart ring receives a structure morphism from the global polynomial
ring. Each ideal quotient below is viewed over this common ring.
-/

noncomputable section
namespace IsoComm.V23.Taut.Quotients
open CategoryTheory
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {f : R →+* A} {g : R →+* B} {I : Ideal A} {J : Ideal B}

abbrev M (f : R →+* A) (I : Ideal A) : ModuleCat.{0} R :=
  (ModuleCat.restrictScalars f).obj (ModuleCat.of A (A ⧸ I))

def pack (f : R →+* A) (I : Ideal A) : A →+ M f I :=
  (Ideal.Quotient.mk I).toAddMonoidHom

theorem surj (f : R →+* A) (I : Ideal A) : Function.Surjective (pack f I) :=
  Ideal.Quotient.mk_surjective

lemma eq_zero (x : A) : pack f I x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem

lemma eq_iff (x y : A) : pack f I x = pack f I y ↔ x - y ∈ I := Ideal.Quotient.eq

lemma smul_pack (r : R) (x : A) : r • pack f I x = pack f I (f r * x) := rfl

def pass (f : R →+* A) (g : R →+* B) (u : A →+* B) {I : Ideal A} {J : Ideal B}
    (hu : ∀ r, u (f r) = g r) (hp : I ≤ J.comap u) :
    M f I →ₗ[R] M g J where
  toFun := Ideal.quotientMap J u hp
  map_add' x y := map_add (Ideal.quotientMap J u hp) x y
  map_smul' r x := by
    obtain ⟨x,rfl⟩ := surj f I x
    change pack g J (u (f r * x)) = pack g J (g r * u x)
    rw [map_mul,hu]

lemma pass_pack (u : A →+* B) (hu : ∀ r, u (f r) = g r) (hp : I ≤ J.comap u)
    (x : A) : pass f g u hu hp (pack f I x) = pack g J (u x) := rfl

def pull (f : R →+* A) {D : Ideal R} {I : Ideal A} (h : D ≤ I.comap f) :
    (R ⧸ D) →ₗ[R] M f I where
  toFun := Ideal.quotientMap I f h
  map_add' x y := map_add (Ideal.quotientMap I f h) x y
  map_smul' r x := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    change pack f I (f (r * x)) = pack f I (f r * f x)
    rw [map_mul]

theorem pull_injective {D : Ideal R} (h : D ≤ I.comap f)
    (h' : ∀ x, f x ∈ I → x ∈ D) : Function.Injective (pull f h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h' x ((eq_zero _ (f := f)).mp hx))

end IsoComm.V23.Taut.Quotients
