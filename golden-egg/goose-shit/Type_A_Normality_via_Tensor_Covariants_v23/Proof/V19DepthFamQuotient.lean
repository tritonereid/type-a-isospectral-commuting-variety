import Proof.V19DepthFamSelect

/-! # The universal algebra of a point on a plane family -/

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

variable (I : Ideal (Plane T))

abbrev Q (I : Ideal (Plane T)) := Plane T ⧸ I

def coeffs : T →ₐ[ℂ] Q I := IsScalarTower.toAlgHom ℂ T _

def variableAt (j : Fin 2) : Q I := Ideal.Quotient.mk I (X j)

def atXY (g : T →ₐ[ℂ] B) (x y : B) : Plane T →ₐ[ℂ] B :=
  aevalTower g ![x,y]

lemma atXY_quot :
    atXY (coeffs I) (variableAt I 0) (variableAt I 1) = Ideal.Quotient.mkₐ ℂ I := by
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro c
    change atXY _ _ _ (C c) = _
    rw [atXY,aevalTower_C]
    rfl
  · intro j
    change atXY _ _ _ (X j) = _
    rw [atXY,aevalTower_X]
    fin_cases j <;> rfl

lemma atXY_eq (g : T →ₐ[ℂ] B) (P : Family 1 B) :
    (atXY g (P.x 0) (P.y 0)).toRingHom = (P.atMark 0).comp (pm g) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change atXY _ _ _ (C c) = _
    rw [atXY,aevalTower_C,RingHom.comp_apply,pm,map_C,Family.atMark,eval_C]
    rfl
  · intro j
    change atXY _ _ _ (X j) = _
    rw [atXY,aevalTower_X,RingHom.comp_apply,pm,map_X,Family.atMark,eval_X]

lemma incident_iff (g : T →ₐ[ℂ] B) (P : Family 1 B) (h : P.I = I.map (pm g)) :
    P.incident 0 = ⊥ ↔ I ≤ RingHom.ker (atXY g (P.x 0) (P.y 0)).toRingHom := by
  rw [atXY_eq,Family.incident,h,Ideal.map_map,Ideal.map_eq_bot_iff_le_ker]

lemma quotient_ext {u v : Q I →ₐ[ℂ] B} (h : u.comp (coeffs I) = v.comp (coeffs I))
    (hx : u (variableAt I 0) = v (variableAt I 0))
    (hy : u (variableAt I 1) = v (variableAt I 1)) : u = v := by
  have e : u.toRingHom.comp (Ideal.Quotient.mk I) =
      v.toRingHom.comp (Ideal.Quotient.mk I) := by
    apply MvPolynomial.ringHom_ext
    · exact fun c => DFunLike.congr_fun h c
    · intro j
      fin_cases j
      · exact hx
      · exact hy
  apply AlgHom.ext
  intro z
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun e z

theorem represent (g : T →ₐ[ℂ] B) (x y : B)
    (h : I ≤ RingHom.ker (atXY g x y).toRingHom) :
    ∃! w : Q I →ₐ[ℂ] B, w.comp (coeffs I) = g ∧
      w (variableAt I 0) = x ∧ w (variableAt I 1) = y := by
  let w := Ideal.Quotient.liftₐ I (atXY g x y) h
  have hw : w.comp (coeffs I) = g :=
    AlgHom.ext fun c => aevalTower_C g ![x,y] c
  have hx : w (variableAt I 0) = x := aevalTower_X g ![x,y] (0 : Fin 2)
  have hy : w (variableAt I 1) = y := aevalTower_X g ![x,y] (1 : Fin 2)
  exact ⟨w,⟨hw,hx,hy⟩,fun v hv => quotient_ext I (hv.1.trans hw.symm)
    (hv.2.1.trans hx.symm) (hv.2.2.trans hy.symm)⟩

end Universal
end Global
end IsoComm.V19.Hilb.Frame

