import Proof.V19CovStrictProj

/-!
# A rank-one test inside a centralizer

Convolving an orbit with its dual orbit lifts a rank-one map on the
last nonzero image. The two endpoint terms cancel in the commutator
because the next image is zero.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Module LinearMap
open scoped Classical
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]
variable {X Y : End L V} {cs : List k} {a : k}

namespace Projection
variable (p : Projection X cs a) (f : V →ₗ[L] L) (w : V)

def conv : ℕ → End L V
  | 0 => (f.comp p.op).smulRight (p.stage 0 w)
  | d+1 => (f.comp p.op).smulRight (p.stage (d+1) w) + conv d * N X a

lemma conv_zero (v : V) : p.conv f w 0 v = f (p.op v) • p.stage 0 w := rfl

lemma conv_succ (d : ℕ) (v : V) :
    p.conv f w (d+1) v = f (p.op v) • p.stage (d+1) w + p.conv f w d (N X a v) := rfl

lemma conv_self (d : ℕ) {v : V} (hv : v ∈ eig X a) :
    p.conv f w d v = f v • p.stage d w := by
  cases d with
  | zero => rw [conv_zero,p.on_self v hv]
  | succ d => rw [conv_succ,p.on_self v hv,eig_iff.mp hv,map_zero,add_zero]

lemma conv_other (d : ℕ) {b : k} (hb : b ∈ cs) (hne : b ≠ a)
    {v : V} (hv : v ∈ eig X b) : p.conv f w d v = 0 := by
  induction d with
  | zero => rw [conv_zero,p.on_other b hb hne _ hv,map_zero,zero_smul]
  | succ d ih =>
    rw [conv_succ,p.on_other b hb hne _ hv,map_zero,zero_smul,zero_add,N,shift_apply,
      Module.End.mem_eigenspace_iff.mp hv,map_sub,map_smul,map_smul,ih,smul_zero,smul_zero,sub_zero]

lemma stage_N (d : ℕ) (v : V) : p.stage d (N X a v) = p.stage (d+1) v := by
  have hx : ∀ z, N X a (X z) = X (N X a z) := by
    intro z
    rw [N,shift_apply,shift_apply,map_sub,map_smul]
  rw [stage_succ,mul_apply_eq_comp]
  exact (p.stage_comm (Connection.lin k (N X a)) hx _ _).symm

lemma conv_diff (d : ℕ) (v : V) :
    p.conv f w d (N X a v) - N X a (p.conv f w d v) =
      f (p.stage (d+1) v) • p.stage 0 w - f (p.op v) • p.stage (d+1) w := by
  induction d generalizing v with
  | zero =>
    have h : p.op (N X a v) = p.stage 1 v := by
      simpa only [show p.stage 0 = p.op by rw [stage,pow_zero,one_mul]] using p.stage_N 0 v
    rw [conv_zero,conv_zero,h,map_smul,stage_succ,mul_apply_eq_comp,mul_apply_eq_comp]
  | succ d ih =>
    rw [conv_succ,conv_succ,map_add,map_smul,add_sub_add_comm,ih,
      stage_N,stage_succ (p := p) (d+1),mul_apply_eq_comp,mul_apply_eq_comp]
    abel

lemma conv_comm {d : ℕ} (hz : p.stage (d+1) = 0) (v : V) :
    p.conv f w d (X v) = X (p.conv f w d v) := by
  have h := p.conv_diff f w d v
  rw [hz,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,zero_smul,smul_zero,sub_zero,sub_eq_zero,
    N,shift_apply,shift_apply,map_sub,map_smul] at h
  exact sub_left_injective h

end Projection
end IsoComm.V19.Hilb.Strict
