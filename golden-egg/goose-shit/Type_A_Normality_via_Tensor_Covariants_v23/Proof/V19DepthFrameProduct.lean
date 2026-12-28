import Proof.V19DepthFrameHull

/-! # Simultaneous realization in the product of two normalized tables -/

noncomputable section
namespace IsoComm.V19.Hilb.Frame
open Matrix Interpolation Smooth
open scoped Classical

variable {n m : ℕ} {S : Finset (Fin (count n m))} {a : ↥S}
variable {T U : Type*} [CommRing T] [CommRing U]

private lemma pair_mulVec (X : Matrix (Fin m) (Fin m) T) (Y : Matrix (Fin m) (Fin m) U)
    (v : Fin m → T) (w : Fin m → U) :
    (Matrix.of fun i j => (X i j, Y i j)) *ᵥ (fun i => (v i,w i)) =
      fun i => ((X *ᵥ v) i, (Y *ᵥ w) i) := by
  funext i
  exact Prod.ext ((RingHom.fst T U).map_mulVec _ _ i)
    ((RingHom.snd T U).map_mulVec _ _ i)

private lemma pair_mul (X Y : Matrix (Fin m) (Fin m) T)
    (X' Y' : Matrix (Fin m) (Fin m) U) :
    (Matrix.of fun i j => (X i j, X' i j)) * (Matrix.of fun i j => (Y i j,Y' i j)) =
      Matrix.of fun i j => ((X * Y) i j, (X' * Y') i j) := by
  ext i j : 1
  exact Prod.ext (congrArg (fun M : Matrix (Fin m) (Fin m) T => M i j)
      (map_mul (RingHom.fst T U).mapMatrix _ _))
    (congrArg (fun M : Matrix (Fin m) (Fin m) U => M i j)
      (map_mul (RingHom.snd T U).mapMatrix _ _))

def Data.prod (D : Data m T) (E : Data m U) : Data m (T × U) where
  X := Matrix.of fun i j => (D.X i j, E.X i j)
  Y := Matrix.of fun i j => (D.Y i j, E.Y i j)
  c p q i := (D.c p q i,E.c p q i)
  xcol p q := by rw [pair_mulVec,D.xcol,E.xcol]
  ycol p q := by rw [pair_mulVec,D.ycol,E.ycol]
  comm := by rw [pair_mul,pair_mul,D.comm,E.comm]

namespace Table

def prod (E : Table a T) (F : Table a U) : Table a (T × U) where
  D := E.D.prod F.D
  x i := (E.x i,F.x i)
  y i := (E.y i,F.y i)
  u j := (E.u j,F.u j)
  norm := by
    intro j
    funext i
    change (E.D.c _ _ i, F.D.c _ _ i) = _
    rw [E.norm j,F.norm j]
    by_cases h : i = j <;> simp [h]
  inv := by
    intro j
    apply Prod.ext
    · change RingHom.fst T U (_ * _) = RingHom.fst T U 1
      rw [map_mul,RingHom.map_det,map_one]
      exact E.inv j
    · change RingHom.snd T U (_ * _) = RingHom.snd T U 1
      rw [map_mul,RingHom.map_det,map_one]
      exact F.inv j

def standard (a : ↥S) : Table a (A S) where
  D := canonical a
  x := sx S
  y := sy S
  u j := rat j (box a)
  norm := col_box a
  inv j := by
    change (Matrix.of fun i k => Smooth.col a (box j k).1.val (box j k).2.val i).det *
      rat j (box a) = 1
    rw [← rat_det a (box j),rat_mul,rat_self]

def specialize (D : Data m T) (h : D.Plus a) (x y : Fin n → T) : Table a T where
  D := D
  x := x
  y := y
  u j := (isUnit_iff_exists_inv.mp (h.2 j)).choose
  norm := h.1
  inv j := (isUnit_iff_exists_inv.mp (h.2 j)).choose_spec

variable [Algebra ℂ T] (E : Table a T)

structure Over (f : T →ₐ[ℂ] A S) : Prop where
  col : ∀ p q i, f (E.D.c p q i) = Smooth.col a p q i
  x : ∀ i, f (E.x i) = sx S i
  y : ∀ i, f (E.y i) = sy S i
  u : ∀ j, f (E.u j) = rat j (box a)

lemma surj {f : T →ₐ[ℂ] A S} (h : E.Over f) : Function.Surjective f := by
  apply (AlgHom.range_eq_top f).mp
  exact all_mem a _ (fun i => ⟨_,h.x i⟩) (fun i => ⟨_,h.y i⟩)
    (fun p q i => ⟨_,h.col p q i⟩) (fun j => ⟨_,h.u j⟩)

def proj : ((standard a).prod E).hull →ₐ[ℂ] A S :=
  (AlgHom.fst ℂ (A S) T).comp ((standard a).prod E).hull.val

lemma proj_over : ((standard a).prod E).core.Over E.proj :=
  ⟨fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end Table
end IsoComm.V19.Hilb.Frame

