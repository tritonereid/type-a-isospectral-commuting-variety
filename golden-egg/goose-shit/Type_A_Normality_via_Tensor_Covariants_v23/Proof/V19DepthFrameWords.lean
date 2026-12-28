import Proof.V19DepthFrameTable
import Proof.Density

/-! # Cyclic word frames along polynomial curves -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Words
open IsoComm.Density
variable {n m : ℕ} {S : Finset (Fin (count n m))}
variable {T : Type*} [CommRing T]

abbrev Tags (m : ℕ) := Fin m → ℕ × ℕ

def tags (a : ↥S) : Tags m := fun j => ((box a j).1.val,(box a j).2.val)

def frame (X Y : Matrix (Fin m) (Fin m) T) (v : Fin m → T) (r : Tags m) :
    Matrix (Fin m) (Fin m) T := Matrix.of fun i j =>
  ((X ^ (r j).1 * Y ^ (r j).2) *ᵥ v) i

lemma map_frame {U : Type*} [CommRing U] (f : T →+* U) (X Y : Matrix (Fin m) (Fin m) T)
    (v : Fin m → T) (r : Tags m) :
    f.mapMatrix (frame X Y v r) = frame (f.mapMatrix X) (f.mapMatrix Y) (f ∘ v) r := by
  ext i j : 1
  change f (((X ^ (r j).1 * Y ^ (r j).2) *ᵥ v) i) = _
  rw [RingHom.map_mulVec]
  change (f.mapMatrix (X ^ (r j).1 * Y ^ (r j).2) *ᵥ (f ∘ v)) i = _
  rw [map_mul,map_pow,map_pow]
  rfl

lemma power_apply (D : Data m T) (p q : ℕ) :
    (D.X ^ p * D.Y ^ q) *ᵥ D.c 0 0 = D.c p q := by
  induction p with
  | zero =>
    rw [pow_zero,one_mul]
    induction q with
    | zero => rw [pow_zero,one_mulVec]
    | succ q ih => rw [pow_succ',← mulVec_mulVec,ih,D.ycol]
  | succ p ih => rw [pow_succ',Matrix.mul_assoc,← mulVec_mulVec,ih,D.xcol]

lemma frame_eq (D : Data m T) (a : ↥S) (h : D.Normalized (box a)) :
    frame D.X D.Y (D.c 0 0) (tags a) = 1 := by
  ext i j : 1
  change ((D.X ^ (box a j).1.val * D.Y ^ (box a j).2.val) *ᵥ D.c 0 0) i = _
  rw [power_apply,h j]
  by_cases e : i = j <;> simp [e,Matrix.one_apply]

lemma minor_eq (D : Data m T) (a : ↥S) (h : D.Normalized (box a)) (p q : ℕ) (j : Fin m) :
    (frame D.X D.Y (D.c 0 0) (Function.update (tags a) j (p,q))).det = D.c p q j := by
  have e : frame D.X D.Y (D.c 0 0) (Function.update (tags a) j (p,q)) =
      (frame D.X D.Y (D.c 0 0) (tags a)).updateCol j (D.c p q) := by
    ext i k : 1
    by_cases hk : k = j
    · subst k
      simp [frame,power_apply]
    · simp [frame,hk]
  rw [e,frame_eq D a h,← Matrix.cramer_apply,Matrix.cramer_one]
  rfl

def minor (v : Fin m → ℂ) (r : Tags m) (F : Pair m) : ℂ :=
  (frame F.1 F.2 v r).det

open Polynomial in
theorem minor_curve (v : Fin m → ℂ) (r : Tags m) :
    OnCurves (minor v r) := by
  intro M N
  refine ⟨(frame M N (C ∘ v) r).det,fun t => ?_⟩
  let f := (aeval t : ℂ[X] →ₐ[ℂ] ℂ).toRingHom
  have he : ⇑f ∘ (C ∘ v) = v := by
    funext k
    change aeval t (C (v k)) = v k
    rw [aeval_C]
    rfl
  rw [spec_det]
  change (f.mapMatrix (frame M N (C ∘ v) r)).det = _
  rw [map_frame,he]
  rfl

end Words
end IsoComm.V19.Hilb.Frame

