import Proof.V19DepthFrameProduct
import Proof.V19DepthFrameDiagonal

/-! # Homogenizing regular chart expressions along a commuting family -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

namespace Table
open Words IsoComm.Density
variable {n m : ℕ} {S : Finset (Fin (count n m))} {a : ↥S}
variable {T : Type*} [CommRing T] [Algebra ℂ T]

def point (E : Table a T) (b : T →ₐ[ℂ] ℂ) := E.D.map b.toRingHom

lemma point_norm (E : Table a T) (b : T →ₐ[ℂ] ℂ) :
    (E.point b).Normalized (box a) := by
  intro j
  funext i
  change b (E.D.c _ _ i) = _
  rw [E.norm j]
  by_cases e : i = j <;> simp [e]

def pairAt (E : Table a T) (b : T →ₐ[ℂ] ℂ) : Pair m := ((E.point b).X,(E.point b).Y)
def v (E : Table a T) (b : T →ₐ[ℂ] ℂ) : Fin m → ℂ := (E.point b).c 0 0

variable (E : Table a T) (f : T →ₐ[ℂ] A S) (b : T →ₐ[ℂ] ℂ)

def atE (s : Param m) : R n m →ₐ[ℂ] ℂ :=
  atParam (b ∘ E.x) (b ∘ E.y) s

def scale (s : Param m) := (eigen s (E.v b)).det

def powerBase (a : ↥S) := embed n m (minorPoly n (tags a))

def frameDet (F : Pair m) := minor (E.v b) (tags a) F

lemma frameDet_one : E.frameDet b (E.pairAt b) = 1 := by
  change (frame (E.point b).X (E.point b).Y ((E.point b).c 0 0) (tags a)).det = 1
  rw [frame_eq _ _ (E.point_norm b),Matrix.det_one]

lemma frameDet_diag (s : Param m) :
    E.frameDet b (IsoComm.x s,IsoComm.y s) =
      E.scale b s * E.atE b s (minorPoly n (tags a)) :=
  minor_diag _ _ _ _ _

def Express (u : T) : Prop :=
  ∃ (d : ℕ) (P : R n m) (G : Pair m → ℂ), OnCurves G ∧
    powerBase a ^ d * (f u).val = embed n m P ∧
    G (E.pairAt b) = b u ∧
    ∀ s : Param m, G (IsoComm.x s,IsoComm.y s) =
      E.scale b s ^ d * E.atE b s P

lemma express_mul {u v : T} (hu : E.Express f b u) (hv : E.Express f b v) :
    E.Express f b (u*v) := by
  obtain ⟨d,P,G,hG,hP,h₁,h₂⟩ := hu
  obtain ⟨e,Q,H,hH,hQ,g₁,g₂⟩ := hv
  refine ⟨d+e,P*Q,fun F => G F * H F,?_,?_,?_,?_⟩
  · intro X Y
    obtain ⟨p,hp⟩ := hG X Y
    obtain ⟨q,hq⟩ := hH X Y
    exact ⟨p*q,fun t => by rw [Polynomial.eval_mul,hp,hq]⟩
  · rw [map_mul,map_mul,← hP,← hQ,pow_add]
    change _ * ((f u).val * (f v).val) = _
    ring
  · dsimp only
    rw [h₁,g₁,map_mul]
  · intro s
    dsimp only
    rw [h₂,g₂,map_mul,pow_add]
    ring

lemma express_add {u v : T} (hu : E.Express f b u) (hv : E.Express f b v) :
    E.Express f b (u+v) := by
  obtain ⟨d,P,G,hG,hP,h₁,h₂⟩ := hu
  obtain ⟨e,Q,H,hH,hQ,g₁,g₂⟩ := hv
  let δ := minorPoly n (tags a)
  refine ⟨d+e,δ^e*P + δ^d*Q,fun F => E.frameDet b F ^ e * G F +
    E.frameDet b F ^ d * H F,?_,?_,?_,?_⟩
  · intro X Y
    obtain ⟨p,hp⟩ := hG X Y
    obtain ⟨q,hq⟩ := hH X Y
    obtain ⟨z,hz⟩ := minor_curve (E.v b) (tags a) X Y
    refine ⟨z^e*p + z^d*q,fun t => ?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_pow,hz,hp,hq]
    rfl
  · rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,← hP,← hQ,pow_add]
    change _ * ((f u).val + (f v).val) = powerBase a ^ e * _ + powerBase a ^ d * _
    ring
  · dsimp only
    rw [frameDet_one,one_pow,one_pow,one_mul,one_mul,h₁,g₁,map_add]
  · intro s
    dsimp only
    rw [frameDet_diag,h₂,g₂,map_add,map_mul,map_mul,map_pow,map_pow,pow_add]
    unfold δ
    ring

lemma express_const (c : ℂ) : E.Express f b (algebraMap ℂ T c) := by
  refine ⟨0,algebraMap ℂ (R n m) c,fun _ => c,?_,?_,?_,?_⟩
  · exact fun _ _ => ⟨Polynomial.C c,fun _ => Polynomial.eval_C⟩
  · rw [pow_zero,one_mul,f.commutes]
    exact (IsScalarTower.algebraMap_apply ℂ (R n m) (K n m) c)
  · rw [b.commutes]
    rfl
  · intro s
    rw [pow_zero,one_mul,AlgHom.commutes]
    rfl

def expressions : Subalgebra ℂ T where
  carrier := {u | E.Express f b u}
  add_mem' := E.express_add f b
  mul_mem' := E.express_mul f b
  algebraMap_mem' := E.express_const f b
  zero_mem' := by change E.Express f b 0; simpa only [map_zero] using E.express_const f b 0
  one_mem' := by change E.Express f b 1; simpa only [map_one] using E.express_const f b 1

end Table
end IsoComm.V19.Hilb.Frame

