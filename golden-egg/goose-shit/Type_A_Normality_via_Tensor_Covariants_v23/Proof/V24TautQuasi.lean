import Proof.V24TautOrdinary
import Proof.V24TautBicomplex
import Mathlib.Algebra.Homology.Single

/-!
# Augmenting the ordinary Čech complex by its kernel
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19.Cx CategoryTheory HomologicalComplex CochainComplex
variable {A : Type} [CommRing A] {t : ℕ}
  {X : Cube A t} {M : ModuleCat.{0} A} (f : M →ₗ[A] X.Term 1)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def augment (hc : ∀ p, X.d 1 (f p) = 0) :
    (single₀ _).obj M ⟶ ordinary X :=
  (fromSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom f,by
    rw [ordinary_d]
    exact ModuleCat.hom_ext (LinearMap.ext hc)⟩

lemma augment_zero (hc : ∀ p, X.d 1 (f p) = 0) :
    (augment f hc).f 0 = ModuleCat.ofHom f :=
  fromSingle₀Equiv_symm_apply_f_zero _ _

lemma single_trivial (M : ModuleCat.{0} A) (i : ℕ) :
    Subsingleton (((single₀ _).obj M).X (i+1)) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_single_obj_X (ComplexShape.up ℕ) 0 M _ (Nat.succ_ne_zero i))

theorem augment_quasiIso (hc : ∀ p, X.d 1 (f p) = 0)
    (hi : Function.Injective f) (hk : Function.Exact f (X.d 1))
    (he : ∀ j x, X.d (j+2) x = 0 → ∃ y, X.d (j+1) y = x) :
    QuasiIso (augment f hc) := by
  apply Bicomplex.quasi
  · intro n
    cases n with
    | zero =>
      rw [augment_zero]
      exact hi
    | succ n => exact fun _ _ _ => (single_trivial M n).elim _ _
  intro n x u h
  rw [(single_trivial M n).elim u 0,map_zero,ordinary_d] at h
  cases n with
  | zero =>
    obtain ⟨p,hp⟩ := (hk x).mp h
    refine ⟨p,0,?_⟩
    rw [map_zero,augment_zero]
    exact (sub_self _).symm.trans (congrArg (x - ·) hp.symm)
  | succ n =>
    obtain ⟨y,hy⟩ := he n x h
    refine ⟨0,y,?_⟩
    change (ordinary X).d n (n+1) y = _
    rw [ordinary_d,map_zero,sub_zero]
    exact hy

end IsoComm.V23.Taut
