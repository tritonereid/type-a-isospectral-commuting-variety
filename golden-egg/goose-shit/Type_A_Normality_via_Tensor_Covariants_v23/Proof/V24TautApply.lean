import Proof.V24TautCEdge
import Proof.V24TautREdge
import Proof.V24TautRow
import Proof.V23Rank

/-!
# Two canonical maps into the same total complex

The source of the horizontal augmentation is the actual product-ideal
Čech complex from Lemma 3.6. The source of the vertical augmentation is
the polygraph complex. Both maps are computed by restriction on functions.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

open V19.Cech.Direct CategoryTheory IsoComm.V23.Symmetric
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def square (n m : ℕ) : Square (R n m) m (count m n) where
  rows := row
  pass h := ⟨fun D => restrictS h D,fun d x => (commute h d x).symm⟩
  refl := by
    intro S D x
    obtain ⟨x,rfl⟩ := mk_surj S D x
    rfl
  trans := by
    intro S T W D h g x
    obtain ⟨x,rfl⟩ := mk_surj S D x
    rfl

def columns (n m : ℕ) : Columns (square n m) (polyCube n m) where
  app S := ⟨graphPull S,fun h x => graphPull_restrictD S h x⟩
  natural h _ x := graphPull_restrictS h x

abbrev global (n m : ℕ) := plain n (Finset.univ : Finset (Fin m))

def forgetPart (x : (global n m).part S) : Sec S :=
  ⟨x.val,(global n m).sub S x.property⟩

def rowApp (S : Finset (Fin (count m n))) :
    (global n m).cube.obj S →ₛₗ[(switch n m).symm.toRingHom] (row S).Term 0 where
  toFun x := rowStart (forgetPart x)
  map_add' x y := funext fun D => map_add (mk D.val)
    (secVal (forgetPart x)) (secVal (forgetPart y))
  map_smul' a x := by
    funext D
    change mk D.val (secVal (forgetPart (a • x))) =
      (switch n m).symm a • mk D.val (secVal (forgetPart x))
    rw [smk,show exchange n m ((switch n m).symm a) = a from
      (switch n m).apply_symm_apply a]
    apply congrArg (mk D.val)
    apply Subtype.ext
    exact Algebra.smul_def a (forgetPart x).val

def rows (n m : ℕ) : Rows (square n m) (global n m).cube (switch n m) where
  app S := rowApp S
  natural h x := rfl
  inj := by
    intro S hS x y h
    have hz := rowStart_inj S (show rowStart (forgetPart x) = rowStart (forgetPart y) from h)
    exact Subtype.ext (congrArg (fun u : Sec S => u.val) hz)
  ker := by
    intro S hS x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := rowStart_surj hS x hx
      have h : y.val ∈ (global n m).part S := by
        rw [V19.Cech.Cover.part_eq _ hS]
        exact y.property
      exact ⟨⟨y.val,h⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact rowStart_closed hS (forgetPart y)
  ex hS := row_exact hS

abbrev total (n m : ℕ) := (square n m).grid.total

def fromProduct (n m : ℕ) : G n m ⟶ total n m := (rows n m).inclusion

instance fromProduct_quasiIso (n m : ℕ) : QuasiIso (fromProduct n m) :=
  (rows n m).quasiIso

def fromGraphs (n m : ℕ) : P n m ⟶ total n m := (columns n m).inclusion

end IsoComm.V23.Taut
