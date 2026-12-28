import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Tactic.Ring

/-! # Euler derivations and the independent equations of a presentation -/

noncomputable section
namespace IsoComm.V19.Hilb.Smooth
open Module LinearMap KaehlerDifferential
open scoped Classical

variable {k P : Type*} [Field k] [CommRing P] [Algebra k P]
variable (E : Derivation k P P) (q I : Ideal P)

lemma shift_power {d : ℕ} {x y : P} (hx : x ∈ q)
    (hy : y ∈ q^(d+2) ⊔ q^d * I) :
    x*y ∈ q^(d+1+2) ⊔ q^(d+1) * I := by
  have hm := Ideal.mul_mem_mul hx hy
  rw [Ideal.mul_sup,← mul_assoc,← pow_succ',← pow_succ'] at hm
  exact hm

lemma shift_linear {d : ℕ} {x y : P} (hx : x ∈ q^(d+1))
    (hy : y ∈ q^2 ⊔ I) :
    x*y ∈ q^(d+1+2) ⊔ q^(d+1) * I := by
  have hm := Ideal.mul_mem_mul hx hy
  rw [Ideal.mul_sup,← pow_add] at hm
  exact hm

variable (he : ∀ x ∈ q, x - E x ∈ q^2 ⊔ I)
include he

lemma euler_order (d : ℕ) (x : P) (hx : x ∈ q^(d+1)) :
    ((d+1 : ℕ) : P) * x - E x ∈ q^(d+2) ⊔ q^d * I := by
  induction d generalizing x with
  | zero => simpa using he x (by simpa using hx)
  | succ d ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have h := (q^(d+1+2) ⊔ q^(d+1)*I).add_mem
        (shift_power q I hy (ih _ hx)) (shift_linear q I hx (he _ hy))
      convert h using 1
      rw [E.leibniz]
      simp only [smul_eq_mul,Nat.cast_succ]
      ring
    · rw [mul_add,map_add,add_sub_add_comm]
      exact (q^(d+1+2) ⊔ q^(d+1)*I).add_mem hx hy

variable [CharZero k] (hi : ∀ x ∈ I, E x ∈ q*I)
include hi

lemma euler_step (d : ℕ) (x : P) (hx : x ∈ q^(d+2)) (hx' : x ∈ I) :
    x ∈ q^(d+3) ⊔ q*I := by
  have hu : IsUnit ((d+2 : ℕ) : P) := by
    rw [← map_natCast (algebraMap k P)]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
  apply ((q^(d+3) ⊔ q*I).unit_mul_mem_iff_mem hu).mp
  have h := euler_order E q I he (d+1) x hx
  have hm : q^(d+1+2) ⊔ q^(d+1)*I ≤ q^(d+3) ⊔ q*I :=
    sup_le_sup le_rfl (mul_le_mul_left (Ideal.pow_le_self (by omega)) _)
  exact sub_add_cancel (((d+2 : ℕ) : P) * x) (E x) ▸
    (q^(d+3) ⊔ q*I).add_mem (hm h) (Submodule.mem_sup_right (hi x hx'))

theorem euler_cut [IsNoetherianRing P] (x : P) (hx : x ∈ I) (hx₂ : x ∈ q^2) :
    x ∈ q*I := by
  have h (d : ℕ) : x ∈ q^(d+2) ⊔ q*I := by
    induction d with
    | zero => exact Submodule.mem_sup_left hx₂
    | succ d ih =>
      obtain ⟨y,hy,z,hz,heq⟩ := Submodule.mem_sup.mp ih
      have hy' : y ∈ I := by
        simpa only [← heq,add_sub_cancel_right] using I.sub_mem hx (Ideal.mul_le_right hz)
      rw [← heq]
      exact (q^(d+3) ⊔ q*I).add_mem (euler_step E q I he hi d y hy hy') (Submodule.mem_sup_right hz)
  obtain ⟨d,hd⟩ := q.exists_pow_inf_eq_pow_smul I
  obtain ⟨y,hy,z,hz,heq⟩ := Submodule.mem_sup.mp (h d)
  have hy' : y ∈ I := by
    simpa only [← heq,add_sub_cancel_right] using I.sub_mem hx (Ideal.mul_le_right hz)
  have he' := hd (d+2) (by omega)
  simp only [smul_eq_mul,Ideal.mul_top,Nat.add_sub_cancel_left] at he'
  have hm : y ∈ q^(d+2) ⊓ I := ⟨hy,hy'⟩
  rw [he'] at hm
  rw [← heq]
  exact (q*I).add_mem ((mul_le_mul' (Ideal.pow_le_self two_ne_zero) inf_le_right) hm) hz

end IsoComm.V19.Hilb.Smooth
