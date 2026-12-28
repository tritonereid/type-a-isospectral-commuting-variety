import Proof.V19DepthFamDescent

/-! # Descent of a family with its spectator sections -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Global
open MvPolynomial
variable {n m : ℕ} {S W : Finset (Fin (count n m))}

variable {T : Type} [CommRing T] [Algebra ℂ T]
namespace Compatible

open IsLocalization.Away

def left (s t : T) : Localization.Away s →ₐ[ℂ] Localization.Away (s*t) where
  toRingHom := awayToAwayRight s t
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply ℂ T (Localization.Away s),
      IsScalarTower.algebraMap_apply ℂ T (Localization.Away (s*t))]
    exact awayToAwayRight_eq _ _ _

def right (s t : T) : Localization.Away t →ₐ[ℂ] Localization.Away (s*t) where
  toRingHom := awayToAwayLeft t s
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply ℂ T (Localization.Away t),
      IsScalarTower.algebraMap_apply ℂ T (Localization.Away (s*t))]
    exact awayToAwayLeft_eq _ _ _

lemma square (s t : T) :
    (left s t).comp (localMap s) = (right s t).comp (localMap t) := by
  ext x
  exact (awayToAwayRight_eq (S := Localization.Away s)
    (P := Localization.Away (s*t)) s t x).trans
    (awayToAwayLeft_eq (S := Localization.Away t)
      (P := Localization.Away (s*t)) t s x).symm

variable {s : Set T} {P : ∀ i : s, Family n (Localization.Away i.val)}

theorem glue (h : Compatible s P) (hs : s.Finite) (ht : Ideal.span s = ⊤) :
    ∃! F : Family n T, ∀ i : s, F.push (localMap i.val) = P i := by
  have e (i j : s) :=
    h i j (left i.val j.val) (right i.val j.val) (square i.val j.val)
  choose x hx using fun k : Fin n =>
    (Localization.existsUnique_algebraMap_eq_of_span_eq_top s ht (fun i => (P i).x k)
      (fun i j => congrFun (congrArg Family.x (e i j)) k)).exists
  choose y hy using fun k : Fin n =>
    (Localization.existsUnique_algebraMap_eq_of_span_eq_top s ht (fun i => (P i).y k)
      (fun i j => congrFun (congrArg Family.y (e i j)) k)).exists
  let F : Family n T := ⟨globalIdeal P,x,y⟩
  have hf (i : s) : F.push (localMap i.val) = P i :=
    Family.ext (h.glue_ideal hs i) (funext fun k => hx k i) (funext fun k => hy k i)
  exact ⟨F,hf,fun G hg => Family.local_ext ht fun i => (hg i).trans (hf i).symm⟩

end Compatible

end Global
end IsoComm.V19.Hilb.Frame

