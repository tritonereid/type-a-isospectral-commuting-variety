import Proof.Action
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! An invariant fraction integral over the coordinate ring is a polynomial
in the ordered eigenvalues. The proof uses the polynomial chart directly. -/
noncomputable section
open Matrix
namespace IsoComm

section Universal
variable {k A B : Type*} [Field k] [CommRing A] [IsDomain A] [CommRing B]
  [IsDomain B] [Algebra k A] [Algebra k B] [IsIntegrallyClosed B]

theorem lift_normal (i : A →ₐ[k] B) (hi : Function.Injective i) :
    ∃ ψ : integralClosure A (FractionRing A) →ₐ[k] B, Function.Injective ψ ∧
    ∀ a, ψ (algebraMap A (integralClosure A (FractionRing A)) a) = i a := by
  let N := integralClosure A (FractionRing A)
  let j := algebraMap B (FractionRing B)
  have hj : Function.Injective j := IsFractionRing.injective B _
  let f : FractionRing A →+* FractionRing B := IsFractionRing.lift
    (show Function.Injective (j.comp i.toRingHom) from hj.comp hi)
  have hf (a : A) : f (algebraMap A (FractionRing A) a) = j (i a) :=
    IsFractionRing.lift_algebraMap _ a
  have h (z : N) : ∃ b, j b = f z.val := by
    have hz : IsIntegral A z.val := z.property
    apply IsIntegrallyClosed.algebraMap_eq_of_integral
    exact hz.map_of_comp_eq i.toRingHom f (RingHom.ext fun a => (hf a).symm)
  choose ψ hψ using h
  have hb (a : A) : ψ (algebraMap A N a) = i a := hj ((hψ _).trans (hf a))
  let φ : N →ₐ[k] B := {
    toFun := ψ
    map_zero' := hj (by rw [hψ,map_zero]; exact map_zero f)
    map_one' := hj (by rw [hψ,map_one]; exact map_one f)
    map_add' := fun a b => hj (by rw [hψ,map_add,hψ,hψ]; exact map_add f a.val b.val)
    map_mul' := fun a b => hj (by rw [hψ,map_mul,hψ,hψ]; exact map_mul f a.val b.val)
    commutes' := fun r => (hb (algebraMap k A r)).trans (i.commutes r) }
  refine ⟨φ, ?_, hb⟩
  intro a b e
  change ψ a = ψ b at e
  apply Subtype.ext
  apply f.injective
  rw [← hψ, ← hψ, e]

end Universal

variable {n : ℕ}

def normEmbed (n : ℕ) : Norm n →ₐ[ℂ] Poly n :=
  (lift_normal (Chart.embed n) Chart.injective).choose

theorem normEmbed_injective (n : ℕ) : Function.Injective (normEmbed n) :=
  (lift_normal (Chart.embed n) Chart.injective).choose_spec.1

theorem normEmbed_base (a : Coord n) :
    normEmbed n (algebraMap (Coord n) (Norm n) a) = Chart.embed n a :=
  (lift_normal (Chart.embed n) Chart.injective).choose_spec.2 a

end IsoComm
