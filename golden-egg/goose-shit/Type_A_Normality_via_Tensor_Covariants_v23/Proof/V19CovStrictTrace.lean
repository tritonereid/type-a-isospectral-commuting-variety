import Proof.V19CovStrictConn
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Two trace tests for a connection

A connection and another commuting with Y differ by a linear map.
Thus the trace of the defect and that of its product with Y vanish,
including after restriction to a common invariant subspace.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Module LinearMap
open scoped Classical
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]
variable {D : Derivation k L L} {u : V →+ V} {X Y : End L V}

lemma trace_defect [FiniteDimensional L V] (hu : Connection D u) (hY : SplitsOver k Y)
    (B : End L V) (hB : ∀ v, u (Y v) - Y (u v) = B v) :
    trace L V B = 0 ∧ trace L V (Y * B) = 0 := by
  obtain ⟨w,hw,hc⟩ := commuting_connection D Y hY
  let Z := defect hu hw (LinearMap.id : End L V)
  have he : B = Z * Y - Y * Z := by
    apply LinearMap.ext
    intro v
    change B v = (u (Y v) - w (Y v)) - Y (u v - w v)
    rw [hc,map_sub,sub_sub_sub_cancel_right,hB]
  rw [he,map_sub,trace_mul_comm L Z Y,sub_self,mul_sub,map_sub,
    trace_mul_cycle' L Y Z Y,sub_self]
  exact ⟨rfl,rfl⟩

lemma trace_on [FiniteDimensional L V] {W : Submodule L V}
    (hu : Connection D u) (hY : SplitsOver k Y)
    (hw : ∀ v ∈ W, u v ∈ W) (hy : Stable W Y) (B : End L W)
    (hB : ∀ v : W, u (Y v) - Y (u v) = (B v).val) :
    trace L W B = 0 ∧ trace L W (Y.restrict hy * B) = 0 := by
  let w : W →+ W := AddMonoidHom.mk' (fun z => ⟨u z,hw z z.property⟩)
    (fun z t => Subtype.ext (map_add u z.val t.val))
  have h : Connection D w := fun c v => Subtype.ext (hu c v.val)
  exact trace_defect h (hY.restrict hy) B (fun v => Subtype.ext (hB v))

lemma trace_rank_one [FiniteDimensional L V] (B : End L V) (f : V →ₗ[L] L) (w : V) :
    trace L V (B * f.smulRight w) = f (B w) := by
  have he : B * f.smulRight w = f.smulRight (B w) := by
    apply LinearMap.ext
    intro v
    rw [mul_apply_eq_comp,smulRight_apply,smulRight_apply,map_smul]
  rw [he,trace_smulRight]

lemma scalar_rank_trace [FiniteDimensional L V] (B : End L V) (f : V →ₗ[L] L) (w : V)
    (c d : L) :
    trace L V (c • (1 : End L V) + d • f.smulRight w) =
      c * (finrank L V : L) + d * f w ∧
    trace L V (B * (c • (1 : End L V) + d • f.smulRight w)) =
      c * trace L V B + d * f (B w) := by
  simp only [map_add,map_smul,trace_one,trace_smulRight,smul_eq_mul,mul_add,
    mul_smul_comm,mul_one,trace_rank_one,and_self]

lemma Connection.lin (k : Type*) [Field k] [Algebra k L] (Y : End L V) :
    Connection (0 : Derivation k L L) Y.toAddMonoidHom := by
  intro c v
  change Y (c • v) = c • Y v + (0 : L) • v
  rw [map_smul,zero_smul,add_zero]

lemma Connection.eigen (hu : Connection D u) (hx : ∀ v, u (X v) = X (u v)) (a : k) :
    ∀ v ∈ X.eigenspace (algebraMap k L a), u v ∈ X.eigenspace (algebraMap k L a) := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  rw [← hx,hv,hu,D.map_algebraMap,zero_smul,add_zero]

lemma Connection.shift_comm (hu : Connection D u) (hx : ∀ v, u (X v) = X (u v)) (a : k)
    (v : V) :
    u (shift X (algebraMap k L a) v) = shift X (algebraMap k L a) (u v) := by
  rw [shift_apply,map_sub,hx,hu,D.map_algebraMap,zero_smul,add_zero,shift_apply]

lemma Connection.annih_comm (hu : Connection D u) (hx : ∀ v, u (X v) = X (u v))
    (cs : List k) (v : V) : u (annih X cs v) = annih X cs (u v) := by
  induction cs generalizing v with
  | nil => rfl
  | cons a cs ih =>
    rw [annih_cons,mul_apply_eq_comp,ih,hu.shift_comm hx,mul_apply_eq_comp]

lemma comm_eigen (hx : ∀ v, Y (X v) = X (Y v)) (a : k) :
    Stable (X.eigenspace (algebraMap k L a)) Y :=
  (Connection.lin k Y).eigen hx a

end IsoComm.V19.Hilb.Strict
