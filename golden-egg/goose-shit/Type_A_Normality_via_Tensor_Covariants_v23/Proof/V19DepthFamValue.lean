import Proof.V19DepthFamGlue

/-! # Local coordinates on the plane Hilbert functor -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

variable {T B : Type} [CommRing T] [CommRing B]

def Family.Good (P : Family n T) (m : ℕ) : Prop :=
  Module.Finite T (Plane T ⧸ P.I) ∧ Module.Projective T (Plane T ⧸ P.I) ∧
  ∀ p : PrimeSpectrum T, Module.rankAtStalk (Plane T ⧸ P.I) p = m

abbrev Families (n m : ℕ) (T : Type) [CommRing T] := {P : Family n T // P.Good m}

def Family.InChart (P : Family n T) (S : Finset (Fin (count n m))) : Prop :=
  ∀ i : ↥S, BasisAt P.I (box i)

lemma Family.InChart.union {P : Family n T} (h : P.InChart S) (g : P.InChart W) :
    P.InChart (S ∪ W) := by
  intro i
  rcases Finset.mem_union.mp i.property with hi|hi
  · exact h ⟨_,hi⟩
  · exact g ⟨_,hi⟩

variable [Algebra ℂ T] [Algebra ℂ B]

def value (a : ↥S) (f : A S →ₐ[ℂ] T) : Family n T :=
  ⟨(point a f).1.val,(point a f).2.1,(point a f).2.2⟩

lemma value_in (a : ↥S) (f : A S →ₐ[ℂ] T) : (value a f).InChart S :=
  (point a f).1.property

lemma value_inj (a : ↥S) : Function.Injective (value (T := T) a) :=
  fun _ _ h => (point_bijective a).1 (Prod.ext (Subtype.ext (congrArg Family.I h))
    (Prod.ext (congrArg Family.x h) (congrArg Family.y h)))

lemma value_surj (a : ↥S) (P : Family n T) (h : P.InChart S) :
    ∃ f : A S →ₐ[ℂ] T, value a f = P := by
  obtain ⟨f,hf⟩ := (point_bijective a).2 (⟨P.I,h⟩,P.x,P.y)
  exact ⟨f,by unfold value; rw [hf]⟩

lemma value_push (a : ↥S) (f : A S →ₐ[ℂ] T) (g : T →ₐ[ℂ] B) :
    (value a f).push g = value a (g.comp f) := by
  unfold value
  rw [point_natural]
  exact Family.ext (transport_val a g.toRingHom (point a f)).symm rfl rfl

lemma value_sub (a : ↥S) (b : ↥W) (h : S ⊆ W) (f : A W →ₐ[ℂ] T) :
    value a (f.comp (restrictCoeffs h)) = value b f := by
  unfold value
  rw [point_restrict a b h]
  rfl

def Family.Locally (P : Family n T) (m : ℕ) : Prop :=
  ∃ s : Set T, Ideal.span s = ⊤ ∧ ∀ i : s,
    ∃ (S : Finset (Fin (count n m))) (a : ↥S)
      (f : A S →ₐ[ℂ] Localization.Away i.val), P.push (localMap i.val) = value a f

lemma Family.Good.locally {P : Family n T} (h : P.Good m) : P.Locally m := by
  have := h.1
  have := h.2.1
  let s := {r : T | ∃ i : Fin (count n m),
    BasisAt (baseIdeal (Localization.Away r) P.I) (index n m i).val}
  refine ⟨s,Frame.cover P.I n h.2.2,fun j => ?_⟩
  obtain ⟨i,hi⟩ := j.property
  refine ⟨{i},singleIndex i,?_⟩
  simp only [eq_comm (a := P.push (localMap j.val))]
  apply value_surj
  rintro ⟨k,hk⟩
  obtain rfl := Finset.mem_singleton.mp hk
  exact hi

lemma Family.Locally.push {P : Family n T} (h : P.Locally m) (g : T →ₐ[ℂ] B) :
    (P.push g).Locally m := by
  obtain ⟨s,hs,hg⟩ := h
  refine ⟨g '' s,span_map hs g,?_⟩
  rintro ⟨_,i,hi,rfl⟩
  obtain ⟨S,a,f,hf⟩ := hg ⟨i,hi⟩
  refine ⟨S,a,(away i g).comp f,?_⟩
  rw [← value_push,← hf,Family.push_comp,Family.push_comp,away_comp]

end Global
end IsoComm.V19.Hilb.Frame

