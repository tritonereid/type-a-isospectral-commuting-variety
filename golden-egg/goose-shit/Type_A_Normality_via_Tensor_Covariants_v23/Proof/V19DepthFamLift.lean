import Proof.V19DepthFamUniversal

/-! # Uniqueness of the lift through the universal quotient -/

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

namespace Universal
set_option backward.isDefEq.respectTransparency.types false

variable (F : Points 0 m T) (u : T →ₐ[ℂ] B) (G : Points 1 m B)

lemma above_ideal (h : forgetPoint G = pull F u) :
    (classify 1 m B G).val.I = (ideal F).map (pm u) := by
  rw [← forget_ideal,h,hilbert_natural]

lemma generic_pull_iff (w : Q (ideal F) →ₐ[ℂ] B) (hw : w.comp (coeffs (ideal F)) = u)
    (h : forgetPoint G = pull F u) :
    pull (generic F) w = G ↔
      w (variableAt (ideal F) 0) = (classify 1 m B G).val.x 0 ∧
      w (variableAt (ideal F) 1) = (classify 1 m B G).val.y 0 := by
  rw [← (classify 1 m B).injective.eq_iff,Subtype.ext_iff,classify_natural,generic_value]
  constructor
  · intro e
    exact ⟨congrFun (congrArg Family.x e) 0,congrFun (congrArg Family.y e) 0⟩
  · rintro ⟨hx,hy⟩
    apply Family.ext
    · change (((classify 0 m T F).val.push (coeffs (ideal F))).push w).I = _
      rw [Family.push_comp,hw,above_ideal F u G h]
      rfl
    · funext i
      fin_cases i
      exact hx
    · funext i
      fin_cases i
      exact hy

lemma exists_over (h : forgetPoint G = pull F u)
    (e : incidenceOn (0 : Fin 1) (.of B) G.val = ⊥) :
    ∃! w : Q (ideal F) →ₐ[ℂ] B, w.comp (coeffs (ideal F)) = u ∧ pull (generic F) w = G := by
  rw [incidence_at,incident_iff (ideal F) u _ (above_ideal F u G h)] at e
  obtain ⟨w,⟨hw,hv⟩,hu⟩ := represent (ideal F) u _ _ e
  refine ⟨w,⟨hw,(generic_pull_iff F u G w hw h).mpr hv⟩,?_⟩
  rintro v ⟨h₁,h₂⟩
  exact hu v ⟨h₁,(generic_pull_iff F u G v h₁ h).mp h₂⟩

end Universal
end Global
end IsoComm.V19.Hilb.Frame

