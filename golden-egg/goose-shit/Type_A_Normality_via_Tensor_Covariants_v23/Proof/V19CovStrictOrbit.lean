import Proof.V19CovStrictAct

/-!
# Specializing the Vandermonde relation

The determinant of the first m iterates is the precise principal
function defining the curvilinear open. Higher iterates are linear
combinations of those m before passing to any residue field.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Matrix Module LinearMap Interpolation
open scoped Classical
variable {m : ℕ} {A L : Type*} [CommRing A] [Field L]

lemma singular_dual {W : Matrix (Fin m) (Fin m) L} (h : W.det = 0) :
    ∃ l : Dual L (Fin m → L), l ≠ 0 ∧ ∀ z, l (W *ᵥ z) = 0 := by
  have he : W.mulVecLin.range < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hs : Function.Surjective W.mulVec := LinearMap.range_eq_top.mp he
    rw [mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,h] at hs
    exact not_isUnit_zero hs
  obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_lt_top _ he
  exact ⟨l,hl,fun z => hk (mem_range_self _ z)⟩

lemma pow_act (f : A →+* L) (M : Matrix (Fin m) (Fin m) A)
    (d : ℕ) (z : Fin m → A) :
    (act f M ^ d) (f ∘ z) = f ∘ ((M.mulVecLin ^ d) z) := by
  induction d with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ d h =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,act_apply,mulVecLin_apply]

variable {n : ℕ} {S : Finset (Fin (count n m))} (a : ↥S) (c : ℂ)

lemma eval_unit (i : Fin m) : (mat a *ᵥ coeff a 0 0) i = 1 := by
  rw [eval_coeff,values,pow_zero,pow_zero,one_mul]

def orbit (d : ℕ) : Fin m → U S := ((tiltedMat a c).mulVecLin ^ d) (coeff a 0 0)

def orbitMat : Matrix (Fin m) (Fin m) (U S) := of fun i j => orbit a c j.val i

lemma eval_orbit (d : ℕ) (i : Fin m) :
    (mat a *ᵥ orbit a c d) i = inc S (Curve.primary n c i) ^ d := by
  induction d with
  | zero => rw [orbit,pow_zero,one_apply_eq_self,eval_unit,pow_zero]
  | succ d ih =>
    rw [orbit,pow_succ',mul_apply_eq_comp,mulVecLin_apply,eval_tilted,← orbit,ih,pow_succ']

lemma orbit_det : (orbitMat a c).det = tiltedRatio a c := by
  have he : mat a * orbitMat a c = (inc S).mapMatrix (vandermonde (Curve.primary n c)) := by
    ext i j : 1
    change (mat a *ᵥ orbit a c j.val) i = inc S (vandermonde (Curve.primary n c) i j)
    rw [eval_orbit,vandermonde_apply,map_pow]
  apply mul_left_cancel₀ (Interpolation.det_ne a)
  rw [← det_mul,he,← RingHom.map_det,det_tilted]
  rfl

lemma orbit_reduce (d : ℕ) : ∃ z, orbit a c d = orbitMat a c *ᵥ z := by
  obtain ⟨z,hz⟩ := Alternant.reduce_power (fun i => inc S (Curve.primary n c i)) d
  refine ⟨z,Interpolation.injective a ?_⟩
  funext i
  rw [eval_orbit,hz,mulVec_mulVec]
  change _ = ∑ j, (mat a * orbitMat a c) i j * z j
  refine Finset.sum_congr rfl fun j _ => ?_
  change z j * _ = (mat a *ᵥ orbit a c j.val) i * z j
  rw [eval_orbit,mul_comm]

lemma defective_of_zero (f : U S →+* L) (h : f (tiltedRatio a c) = 0) :
    Defective (act f (tiltedMat a c)) (f ∘ coeff a 0 0) := by
  have hd : (f.mapMatrix (orbitMat a c)).det = 0 := by
    rw [← RingHom.map_det,orbit_det,h]
  obtain ⟨l,hl,he⟩ := singular_dual hd
  refine ⟨l,hl,fun d => ?_⟩
  obtain ⟨z,hz⟩ := orbit_reduce a c d
  rw [pow_act,← orbit,hz,← act_apply]
  exact he _

end IsoComm.V19.Hilb.Strict
