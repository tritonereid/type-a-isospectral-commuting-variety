import Proof.V19CxFrameAtlas
import Mathlib.RingTheory.MvPolynomial.Localization

/-! # Affine test rings and pullback of plane families -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

variable {T B D : Type} [CommRing T] [CommRing B] [CommRing D]

/-- A plane ideal and the spectator sections, before the length condition. -/
@[ext] structure Family (n : ℕ) (T : Type) [CommRing T] where
  I : Ideal (Plane T)
  x : Fin n → T
  y : Fin n → T

variable [Algebra ℂ T] [Algebra ℂ B] [Algebra ℂ D]

def Family.push (P : Family n T) (g : T →ₐ[ℂ] B) : Family n B :=
  ⟨P.I.map (MvPolynomial.map g.toRingHom),g ∘ P.x,g ∘ P.y⟩

lemma Family.push_comp (P : Family n T) (f : T →ₐ[ℂ] B) (g : B →ₐ[ℂ] D) :
    (P.push f).push g = P.push (g.comp f) := by
  refine Family.ext ?_ rfl rfl
  unfold Family.push
  dsimp only
  rw [Ideal.map_map]
  exact congrArg (fun e => P.I.map e)
    (RingHom.ext fun p => MvPolynomial.map_map f.toRingHom g.toRingHom p)

lemma Family.push_id (P : Family n T) : P.push (AlgHom.id ℂ T) = P := by
  refine Family.ext ?_ rfl rfl
  change P.I.map (MvPolynomial.map (RingHom.id T)) = P.I
  rw [show MvPolynomial.map (σ := Fin 2) (RingHom.id T) = RingHom.id _ from
    RingHom.ext MvPolynomial.map_id,Ideal.map_id]

def localMap (s : T) : T →ₐ[ℂ] Localization.Away s :=
  IsScalarTower.toAlgHom ℂ T _

def extend (f : T →ₐ[ℂ] B) {s : T} (hs : IsUnit (f s)) :
    Localization.Away s →ₐ[ℂ] B where
  toRingHom := Localization.awayLift f.toRingHom s hs
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply ℂ T (Localization.Away s)]
    exact (IsLocalization.Away.lift_eq s (g := f.toRingHom) hs _).trans (f.commutes c)

lemma extend_comp (f : T →ₐ[ℂ] B) {s : T} (hs : IsUnit (f s)) :
    (extend f hs).comp (localMap s) = f :=
  AlgHom.ext (fun x => IsLocalization.Away.lift_eq s (g := f.toRingHom) hs x)

def away (s : T) (g : T →ₐ[ℂ] B) : Localization.Away s →ₐ[ℂ] Localization.Away (g s) :=
  extend ((localMap (g s)).comp g) (s := s)
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g s)) (g s))

lemma away_comp (s : T) (g : T →ₐ[ℂ] B) :
    (away s g).comp (localMap s) = (localMap (g s)).comp g :=
  extend_comp _ _

omit [Algebra ℂ T] in
lemma finite_cover {s : Set T} (h : Ideal.span s = ⊤) :
    ∃ t : Set T, t.Finite ∧ t ⊆ s ∧ Ideal.span t = ⊤ := by
  obtain ⟨t,ht,he⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).mp h)
  exact ⟨↑t,t.finite_toSet,ht,(Ideal.eq_top_iff_one _).mpr he⟩

lemma span_map {s : Set T} (h : Ideal.span s = ⊤) (f : T →ₐ[ℂ] B) :
    Ideal.span (f '' s) = ⊤ := by
  change Ideal.span (f.toRingHom '' s) = ⊤
  rw [← Ideal.map_span,h,Ideal.map_top]

def Compatible (s : Set T) (P : ∀ i : s, Family n (Localization.Away i.val)) : Prop :=
  ∀ (i j : s) {B : Type} [CommRing B] [Algebra ℂ B]
    (f : Localization.Away i.val →ₐ[ℂ] B) (g : Localization.Away j.val →ₐ[ℂ] B),
    f.comp (localMap i.val) = g.comp (localMap j.val) → (P i).push f = (P j).push g

end Global
end IsoComm.V19.Hilb.Frame

