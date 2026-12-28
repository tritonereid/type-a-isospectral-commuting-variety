import Proof.V23DirectEliminate

/-!
# Augmentations of a double complex with exact rows

The proof applies to the transposed complex as well. It is functorial
for maps preserving the augmentation.
-/

noncomputable section
namespace IsoComm.V19.Cech.Direct.Grid
open CategoryTheory
variable {R : Type} [CommRing R] {B C : Grid R}
  {K L : CochainComplex (ModuleCat.{0} R) ℕ}
set_option maxHeartbeats 450000

structure Edge (K : CochainComplex (ModuleCat.{0} R) ℕ) (B : Grid R) where
  app : ∀ n, K.X n →ₗ[R] B.X 0 n
  cycle : ∀ n x, B.h 0 n (app n x) = 0
  comm : ∀ n x, B.v 0 n (app n x) = app (n+1) (K.d n (n+1) x)

namespace Edge
variable (a : Edge K B)

def component (n : ℕ) : K.X n →ₗ[R] B.Term n where
  toFun x := B.spike n 0 n (a.app n x)
  map_add' x y := by
    funext i j e
    cases i with
    | zero =>
      obtain rfl : j = n := by have := e.down; omega
      exact (spike_here _ e).trans ((map_add (a.app j) x y).trans
        (congrArg₂ (· + ·) (spike_here _ e).symm (spike_here _ e).symm))
    | succ i =>
      change B.spike _ _ _ _ _ _ _ = B.spike _ _ _ _ _ _ _ + B.spike _ _ _ _ _ _ _
      simp [spike]
  map_smul' r x := by
    funext i j e
    cases i with
    | zero =>
      obtain rfl : j = n := by have := e.down; omega
      exact (spike_here _ e).trans ((map_smul (a.app j) r x).trans
        (congrArg (r • ·) (spike_here _ e).symm))
    | succ i =>
      change B.spike _ _ _ _ _ _ _ = r • B.spike _ _ _ _ _ _ _
      simp [spike]

lemma first (n : ℕ) (x : K.X n) (e : PLift (0+n=n)) :
    a.component n x 0 n e = a.app n x := spike_here (a.app n x) e

lemma width (n : ℕ) (x : K.X n) : B.Width (a.component n x) 0 :=
  spike_width (a.app n x)

lemma comm_d (n : ℕ) (x : K.X n) :
    B.d n (a.component n x) = a.component (n+1) (K.d n (n+1) x) := by
  funext i j e
  have := e.down
  cases i with
  | zero =>
    obtain rfl : j = n+1 := by omega
    rw [d_left,first,first,a.comm]
  | succ i =>
    rw [width _ _ _ _ _ _ (by omega)]
    cases i with
    | zero =>
      obtain rfl : j = n := by omega
      rw [top_entry (a.width _ _),a.first,a.cycle]
    | succ i => exact (a.width _ _).d _ _ _ (by omega)

def inclusion : K ⟶ B.total where
  f n := ModuleCat.ofHom (a.component n)
  comm' i j hij := by
    change i+1=j at hij
    subst j
    rw [total_d]
    exact ModuleCat.hom_ext (LinearMap.ext (a.comm_d i))

lemma injective (ha : ∀ n, Function.Injective (a.app n))
    (n : ℕ) : Function.Injective (a.inclusion.f n) := by
  intro x y h
  change a.component n x = a.component n y at h
  have e := congrArg (fun z : B.Term n => z 0 n ⟨zero_add n⟩) h
  rw [a.first,a.first] at e
  exact ha n e

variable (he : ∀ n (x : B.X 0 n), B.h 0 n x = 0 → ∃ z, a.app n z = x)

include he in
lemma preimage {n : ℕ} (x : B.Term n) (hx : B.Width x 0) (hd : B.Width (B.d n x) 0) :
    ∃ z, a.component n z = x := by
  obtain ⟨z,hz⟩ := he n _ (highest_cycle hx hd ⟨zero_add n⟩)
  refine ⟨z,?_⟩
  funext i j e
  cases i with
  | zero =>
    obtain rfl : j = n := by have := e.down; omega
    rw [a.first]
    exact hz
  | succ i => rw [a.width _ _ _ _ _ (by omega),hx _ _ _ (by omega)]

include he in
theorem quasi (ha : ∀ n, Function.Injective (a.app n)) (h : B.RowExact) :
    QuasiIso a.inclusion := by
  apply quasi_of_lift _ (a.injective ha)
  intro n (y : B.Term n) hy
  obtain ⟨x,hx⟩ := hy
  rw [B.total_d] at hx
  change a.component (n+1) x = B.d n y at hx
  have hd : B.Width (B.d n y) 0 := hx ▸ a.width _ _
  cases n with
  | zero =>
    obtain ⟨u,hu⟩ := a.preimage he y (width_self y) hd
    exact ⟨u,0,by rw [map_zero,add_zero]; exact hu.symm⟩
  | succ n =>
    obtain ⟨z,hz⟩ := lower h hd
    obtain ⟨u,hu⟩ := a.preimage he _ hz (by rw [map_sub,B.square,sub_zero]; exact hd)
    refine ⟨u,z,?_⟩
    change y = a.inclusion.f (n+1) u + B.total.d n (n+1) z
    rw [total_d]
    exact (sub_eq_iff_eq_add.mp hu.symm)

theorem natural (b : Edge L C) (u : K ⟶ L) (v : Map B C)
    (h : ∀ n x, b.app n (u.f n x) = v.app 0 n (a.app n x)) :
    CommSq u a.inclusion b.inclusion v.totalMap := by
  constructor
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change b.component n (u.f n x) = v.component n (a.component n x)
  funext i j e
  rw [v.component_apply]
  cases i with
  | zero =>
    obtain rfl : j = n := by have := e.down; omega
    rw [b.first,a.first,h]
  | succ i =>
    rw [a.width _ _ _ _ _ (by omega),b.width _ _ _ _ _ (by omega),map_zero]

end Edge
end IsoComm.V19.Cech.Direct.Grid
