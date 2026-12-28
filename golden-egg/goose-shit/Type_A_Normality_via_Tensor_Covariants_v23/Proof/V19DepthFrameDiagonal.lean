import Proof.V19DepthFrameWords

/-! # Factoring cyclic word determinants on a simultaneous eigenbasis -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Words
open IsoComm.Density MvPolynomial
variable {n m : ℕ} {S : Finset (Fin (count n m))}

def eigen (s : Param m) (v : Fin m → ℂ) : Sq m :=
  s.1.val * diagonal ((s.1⁻¹).val *ᵥ v)

lemma action (s : Param m) (v : Fin m → ℂ) (p q : ℕ) :
    (IsoComm.x s ^ p * IsoComm.y s ^ q) *ᵥ v =
      eigen s v *ᵥ (fun i => s.2.1 i ^ p * s.2.2 i ^ q) := by
  change (diagHom s.1 s.2.1 ^ p * diagHom s.1 s.2.2 ^ q) *ᵥ v = _
  rw [← map_pow,← map_pow,← map_mul]
  let d := s.2.1 ^ p * s.2.2 ^ q
  change (s.1.val * diagonal d * (s.1⁻¹).val) *ᵥ v = eigen s v *ᵥ d
  rw [eigen,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec]
  congr 1
  funext i
  simp [mulVec,dotProduct,Matrix.diagonal_apply,ite_mul,mul_comm]

def weight {T : Type*} [CommRing T] (u w : Fin m → T) (r : Tags m) :
    Matrix (Fin m) (Fin m) T :=
  Matrix.of fun i j => u i ^ (r j).1 * w i ^ (r j).2

lemma frame_eigen (s : Param m) (v : Fin m → ℂ) (r : Tags m) :
    frame (IsoComm.x s) (IsoComm.y s) v r = eigen s v * weight s.2.1 s.2.2 r := by
  ext i j : 1
  exact congrFun (action s v (r j).1 (r j).2) i

def atParam (z w : Fin n → ℂ) (s : Param m) : R n m →ₐ[ℂ] ℂ :=
  aeval (Sum.elim (Sum.elim z w) (Sum.elim s.2.1 s.2.2))

lemma at_zx (z w : Fin n → ℂ) (s : Param m) (i : Fin n) :
    atParam z w s (zx m i) = z i := aeval_X _ _
lemma at_zy (z w : Fin n → ℂ) (s : Param m) (i : Fin n) :
    atParam z w s (zy m i) = w i := aeval_X _ _
lemma at_px (z w : Fin n → ℂ) (s : Param m) (i : Fin m) :
    atParam z w s (px n i) = s.2.1 i := aeval_X _ _
lemma at_py (z w : Fin n → ℂ) (s : Param m) (i : Fin m) :
    atParam z w s (py n i) = s.2.2 i := aeval_X _ _

def minorPoly (n : ℕ) (r : Tags m) : R n m := (weight (px n) (py n) r).det

lemma at_minor (z w : Fin n → ℂ) (s : Param m) (r : Tags m) :
    atParam z w s (minorPoly n r) = (weight s.2.1 s.2.2 r).det := by
  change (atParam z w s).toRingHom _ = _
  rw [minorPoly,RingHom.map_det]
  congr 1
  ext i j : 1
  change atParam z w s (px n i ^ (r j).1 * py n i ^ (r j).2) = _
  rw [map_mul,map_pow,map_pow,at_px,at_py]
  rfl

theorem minor_diag (z w : Fin n → ℂ) (s : Param m) (v : Fin m → ℂ) (r : Tags m) :
    minor v r (IsoComm.x s,IsoComm.y s) =
      (eigen s v).det * atParam z w s (minorPoly n r) := by
  change (frame (IsoComm.x s) (IsoComm.y s) v r).det = _
  rw [frame_eigen,Matrix.det_mul,at_minor]

end Words
end IsoComm.V19.Hilb.Frame

