import Proof.V19CxBockPrime
import Proof.V19CxGlue
import Proof.V19CxSolve

/-!
# Augmentation by global sections and localization
-/

noncomputable section
namespace IsoComm.V19.Bock
open RingTheory.Sequence
open scoped Classical

variable {R : Type} [CommRing R]

open Cx Cech Compress

variable {t : ℕ} {M : Type} [AddCommGroup M] [Module R M] (X : Cover R M t)
  (K : Type) [Field K] [Algebra R K] [Module K M] [IsScalarTower R K M]

def object : ℕ → ModuleCat R
  | 0 => ModuleCat.of R (globs X)
  | a + 1 => ModuleCat.of R (X.cube.Term (a+1))

def differential : ∀ a, object X a →ₗ[R] object X (a+1)
  | 0 => place X
  | a + 1 => X.cube.d (a+1)

include K in
lemma differential_square (a : ℕ) (x : object X a) :
    differential X (a+1) (differential X a x) = 0 := by
  cases a with
  | zero => exact place_closed X K x
  | succ a => exact X.cube.d_d (a+1) x

def augment : Diagram R where
  A a := object X a
  add a := inferInstanceAs (AddCommGroup (object X a))
  mod a := inferInstanceAs (Module R (object X a))
  d := differential X
  dd := differential_square X K

lemma exact_zero (i : Fin t) : (augment X K).Exact [] 0 := by
  intro x hx
  rw [Diagram.cycle_nil] at hx
  rw [Diagram.bound_nil]
  let y : LinearMap.ker (X.cube.d 1) := ⟨x,hx⟩
  exact ⟨(glue X K i).symm y,congrArg Subtype.val ((glue X K i).apply_symm_apply y)⟩

lemma vanishes (P : Ideal R) [P.IsPrime] (a : ℕ) (ha : 0 < a)
    (h : Subsingleton (X.H P.primeCompl a)) : (augment X K).Vanishes P a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  intro x hx
  rw [Diagram.cycle_nil] at hx
  obtain ⟨z,hz,y,hy⟩ := exists_boundary X P h x hx
  exact ⟨z,hz,((augment X K).bound_nil _ _).mpr ⟨y,hy⟩⟩

lemma subsingleton (P : Ideal R) [P.IsPrime] (a : ℕ) (ha : 0 < a)
    (h : (augment X K).Exact [] a) : Subsingleton (X.H P.primeCompl a) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  apply (X.cube.exact_iff P.primeCompl _).mp
  apply local_exact X P
  intro x hx
  obtain ⟨y,hy⟩ := ((augment X K).bound_nil _ _).mp
    (h x (((augment X K).cycle_nil _ _).mpr hx))
  exact ⟨1,P.primeCompl.one_mem,y,by rw [one_smul]; exact hy⟩

end IsoComm.V19.Bock

