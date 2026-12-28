import Proof.V19CovReesCoord
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Degree-zero fractions of a Rees algebra

Evaluation of the Rees parameter at one is injective on each homogeneous
piece. After homogeneous localization it identifies the affine chart
with the subring of fractions having numerator in the matching ideal
power. These identifications commute with restrictions.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Rees
open Polynomial HomogeneousLocalization
variable {R F : Type} [CommRing R] [Field F] {I : Ideal R}

def ev (I : Ideal R) : ReesRing I →+* R :=
  (evalRingHom 1).comp (reesAlgebra I).val.toRingHom

lemma ev_mono {d : ℕ} {p : ReesRing I} {x : R} (h : p.val = monomial d x) :
    ev I p = x := by
  change eval 1 p.val = x
  rw [h,eval_monomial,one_pow,mul_one]

lemma ev_elem {d : ℕ} (x : R) (hx : x ∈ I^d) : ev I (elem x hx) = x :=
  ev_mono (d:=d) rfl

lemma ev_mem {d : ℕ} {p : ReesRing I} (h : p ∈ piece I d) : ev I p ∈ I^d := by
  rw [ev_mono (monic I h)]
  exact (mem_reesAlgebra_iff I _).mp p.property d

lemma ev_inj {d : ℕ} {p : ReesRing I} (h : p ∈ piece I d)
    (he : ev I p = 0) : p = 0 := by
  rw [ev_mono (monic I h)] at he
  apply Subtype.ext
  rw [monic I h,he,map_zero]
  rfl

variable (g : R →+* F) {p : ReesRing I} (hp : g (ev I p) ≠ 0)

def localEval : Localization.Away p →+* F :=
  IsLocalization.Away.lift p (g:=g.comp (ev I)) (isUnit_iff_ne_zero.mpr hp)

def special : Away (piece I) p →+* F :=
  (localEval g hp).comp (algebraMap _ _)

lemma special_scalar (x : R) :
    special g hp ((fromZeroRingHom (piece I) (Submonoid.powers p)) (zeroIso I x)) = g x := by
  change localEval g hp (algebraMap (ReesRing I) (Localization.Away p)
    (algebraMap R (ReesRing I) x)) = g x
  rw [localEval,IsLocalization.Away.lift_eq]
  exact congrArg g (ev_mono (d:=0) (monomial_zero_left (a:=x)).symm)

lemma special_mk {d : ℕ} (hd : p ∈ piece I d) (n : ℕ) (a : ReesRing I)
    (ha : a ∈ piece I (n • d)) :
    special g hp (Away.mk (piece I) hd n a ha) = g (ev I a) / g (ev I p)^n := by
  apply (eq_div_iff (pow_ne_zero n hp)).mpr
  have h := congrArg (localEval g hp) (IsLocalization.mk'_spec (Localization.Away p)
    a (⟨p^n,n,rfl⟩ : Submonoid.powers p))
  rw [map_mul] at h
  unfold localEval at h
  rw [IsLocalization.Away.lift_eq,IsLocalization.Away.lift_eq] at h
  change _ * (g.comp (ev I)) (p^n) = _ at h
  rw [map_pow] at h
  rw [special,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,Away.val_mk,
    Localization.mk_eq_mk']
  exact h

lemma special_injective (hg : Function.Injective g) {d : ℕ} (hd : p ∈ piece I d) :
    Function.Injective (special g hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨n,z,hz,rfl⟩ := Away.mk_surjective (piece I) hd a
  rw [special_mk] at ha
  have he : ev I z = 0 := hg ((div_eq_zero_iff.mp ha).resolve_right
    (pow_ne_zero n hp) |>.trans (map_zero g).symm)
  exact mk_eq_zero_of_num _ (Subtype.ext (ev_inj hz he))

theorem special_range {d : ℕ} (hd : p ∈ piece I d) (x : F) :
    (∃ z, special g hp z = x) ↔ ∃ n : ℕ, ∃ a ∈ I^(d*n), g a / g (ev I p)^n = x := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (piece I) hd z
    refine ⟨n,ev I a,?_,(special_mk g hp hd n a ha).symm⟩
    simpa only [smul_eq_mul,mul_comm n] using ev_mem ha
  · rintro ⟨n,a,ha,rfl⟩
    have ha' : a ∈ I^(n • d) := by simpa only [smul_eq_mul,mul_comm n] using ha
    refine ⟨Away.mk (piece I) hd n (elem a ha') (elem_mem _ _),?_⟩
    rw [special_mk,ev_elem]

theorem special_awayMap {d e : ℕ} (hd : p ∈ piece I d) {q r : ReesRing I}
    (hq : q ∈ piece I e) (hr : r = p*q) (hr' : g (ev I r) ≠ 0)
    (z : Away (piece I) p) :
    special g hr' (awayMap (piece I) hq hr z) = special g hp z := by
  obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective (piece I) hd z
  subst r
  rw [awayMap_mk,special_mk,special_mk,map_mul,map_pow,map_mul,map_pow,map_mul,map_mul,mul_pow]
  rw [map_mul,map_mul] at hr'
  exact mul_div_mul_right _ _ (pow_ne_zero n (right_ne_zero_of_mul hr'))

end IsoComm.V19.Hilb.Rees
