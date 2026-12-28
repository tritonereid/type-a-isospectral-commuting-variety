import Proof.V24PageSequence

/-! # Bounded exact couples and the induced filtration of the abutment -/

noncomputable section
namespace IsoComm.V23.Page
open CategoryTheory CategoryTheory.Limits
open scoped Classical

variable {R : Type} [CommRing R]

namespace Couple

variable (C : Couple R)

/-- A finite decreasing filtration, full at zero and zero above column `m`. -/
structure Bounded (m : ℤ) : Prop where
  lower : ∀ p q a, p ≤ q → q ≤ 0 → Function.Bijective (C.i p q a)
  upper : ∀ p a, m < p → Subsingleton (C.D p a)

variable {m : ℤ} {p q r a : ℤ}

lemma zero_of_first (h : Subsingleton (C.E p a)) (r : ℤ) : Subsingleton (C.P r p a) := by
  constructor
  intro x y
  obtain ⟨u,rfl⟩ := C.π_surj _ _ _ x
  obtain ⟨v,rfl⟩ := C.π_surj _ _ _ y
  exact congrArg _ (Subtype.ext (h.elim u.val v.val))

lemma first_outside (h : C.Bounded m) (hp : p < 0 ∨ m < p) (a : ℤ) :
    Subsingleton (C.E p a) := by
  have hi (b : ℤ) : Function.Bijective (C.i p (p+1) b) := by
    rcases hp with h' | h'
    · exact h.lower _ _ _ (by omega) (by omega)
    · exact ⟨fun x y _ => (h.upper (p+1) b (by omega)).elim x y,
        fun x => ⟨0,(h.upper p b h').elim _ x⟩⟩
  have hz (x : C.E p a) : x = 0 := by
    have hx : C.k p a (a+1) x = 0 := (hi _).injective
      (((C.ki _ _ _ rfl).apply_apply_eq_zero x).trans (map_zero _).symm)
    obtain ⟨y,rfl⟩ := (C.jk p a _ rfl x).mp hx
    exact (C.ij _ _ y).mpr ((hi _).surjective y)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma outside (h : C.Bounded m) (hp : p < 0 ∨ m < p) (r a : ℤ) :
    Subsingleton (C.P r p a) :=
  C.zero_of_first (C.first_outside h hp a) r

lemma collapse (h : C.Bounded m) (hr : m < r) (hp : p+r = q) {b : ℤ} (ha : a+1 = b) :
    C.d hp ha = 0 := by
  apply LinearMap.ext
  intro x
  by_cases hn : p < 0
  · rw [(C.outside h (.inl hn) r a).elim x 0, map_zero, map_zero]
  · exact (C.outside h (.inr (show m < q by omega)) r b).elim _ _

/-- The filtration on the total cohomology in degree `a`. -/
def F (p a : ℤ) : Submodule R (C.D 0 a) :=
  if 0 ≤ p then (C.i 0 p a).range else ⊤

lemma F_of_nonneg (hp : 0 ≤ p) (a : ℤ) : C.F p a = (C.i 0 p a).range :=
  ite_eq_left hp

lemma full (hp : p ≤ 0) (a : ℤ) : C.F p a = ⊤ := by
  by_cases he : p = 0
  · subst p
    rw [C.F_of_nonneg le_rfl,LinearMap.range_eq_top]
    exact fun x => ⟨x,C.i_id _ _ _⟩
  · exact ite_eq_right (by omega)

lemma antitone (a : ℤ) : Antitone (fun p => C.F p a) := by
  intro p q hpq
  change C.F q a ≤ C.F p a
  by_cases hp : 0 ≤ p
  · rw [C.F_of_nonneg hp,C.F_of_nonneg (hp.trans hpq)]
    rintro _ ⟨x,rfl⟩
    exact ⟨_,C.i_comp 0 p q a hp hpq x⟩
  · rw [C.full (p:=p) (by omega)]
    exact le_top

lemma separated (h : C.Bounded m) (hp : 0 ≤ p) (hm : m < p) (a : ℤ) : C.F p a = ⊥ := by
  rw [C.F_of_nonneg hp, LinearMap.range_eq_bot]
  exact LinearMap.ext fun x => by rw [(h.upper p a hm).elim x 0, map_zero, map_zero]

abbrev gr (p a : ℤ) := C.F p a ⧸ (C.F (p+1) a).comap (C.F p a).subtype

abbrev grπ (p a : ℤ) : C.F p a →ₗ[R] C.gr p a :=
  ((C.F (p+1) a).comap (C.F p a).subtype).mkQ

lemma gr_zero (x : C.F p a) : C.grπ p a x = 0 ↔ x.val ∈ C.F (p+1) a :=
  Submodule.Quotient.mk_eq_zero _

lemma gr_trivial (a : ℤ) (p : ℤ) :
    Subsingleton (C.gr p a) ↔ C.F p a = C.F (p+1) a := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (C.antitone a (by omega))
    exact (C.gr_zero ⟨x,hx⟩).mp (h.elim _ _)
  · intro h
    have hz (x : C.gr p a) : x = 0 := by
      obtain ⟨y,rfl⟩ := ((C.F (p+1) a).comap (C.F p a).subtype).mkQ_surjective x
      exact (C.gr_zero y).mpr (h ▸ y.property)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Couple
end IsoComm.V23.Page
