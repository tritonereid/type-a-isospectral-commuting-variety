import Proof.V19CovSmoothGenerators

/-! # Normalized multiplication tables of finite free quotients of the plane -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

structure Data (m : ℕ) (T : Type*) [CommRing T] where
  X : Matrix (Fin m) (Fin m) T
  Y : Matrix (Fin m) (Fin m) T
  c : ℕ → ℕ → (Fin m → T)
  xcol : ∀ p q, X *ᵥ c p q = c (p+1) q
  ycol : ∀ p q, Y *ᵥ c p q = c p (q+1)
  comm : X * Y = Y * X

variable {n m : ℕ} {S : Finset (Fin (count n m))} {T : Type*} [CommRing T]

def Data.Normalized (D : Data m T) (b : Box m) : Prop :=
  ∀ j, D.c (b j).1.val (b j).2.val = Pi.single j 1

def Data.columns (D : Data m T) (b : Box m) : Matrix (Fin m) (Fin m) T :=
  Matrix.of fun i j => D.c (b j).1.val (b j).2.val i

def Data.Plus (D : Data m T) (a : ↥S) : Prop :=
  D.Normalized (box a) ∧ ∀ j : ↥S, IsUnit (D.columns (box j)).det

def canonical (a : ↥S) : Data m (A S) where
  X := mult a 1 0
  Y := mult a 0 1
  c := Smooth.col a
  xcol p q := by rw [mult_col,Nat.one_add,Nat.zero_add]
  ycol p q := by rw [mult_col,Nat.one_add,Nat.zero_add]
  comm := mult_comm a

def Data.map {U : Type*} [CommRing U] (D : Data m T) (f : T →+* U) : Data m U where
  X := f.mapMatrix D.X
  Y := f.mapMatrix D.Y
  c p q := f ∘ D.c p q
  xcol p q := by rw [← D.xcol]; exact (funext (f.map_mulVec _ _)).symm
  ycol p q := by rw [← D.ycol]; exact (funext (f.map_mulVec _ _)).symm
  comm := by rw [← map_mul,← map_mul,D.comm]

variable [Algebra ℂ T]

def fromHom (a : ↥S) (f : A S →ₐ[ℂ] T) : Data m T :=
  (canonical a).map f.toRingHom

lemma fromHom_col (a : ↥S) (f : A S →ₐ[ℂ] T) (p q : ℕ) (i : Fin m) :
    (fromHom a f).c p q i = f (Smooth.col a p q i) := rfl

lemma fromHom_det (a : ↥S) (f : A S →ₐ[ℂ] T) (b : Box m) :
    ((fromHom a f).columns b).det = f (rat a b) := by
  rw [rat_det]
  exact (RingHom.map_det f.toRingHom _).symm

lemma fromHom_plus (a : ↥S) (f : A S →ₐ[ℂ] T) : (fromHom a f).Plus a := by
  constructor
  · intro j
    funext i
    rw [fromHom_col,col_box]
    by_cases h : i = j <;> simp [h]
  · intro j
    rw [fromHom_det]
    exact IsUnit.map f (isUnit_iff_exists_inv.mpr ⟨rat j (box a),by rw [rat_mul,rat_self]⟩)

end IsoComm.V19.Hilb.Frame
