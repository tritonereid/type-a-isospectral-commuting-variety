import Proof.V19CovStrictNoether
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Connections commuting with operators of fixed split spectrum

If an operator is killed by a product of linear factors over the ground
field, every derivation admits a commuting connection. We lift along one
factor at a time. This avoids any choice of Jordan normal form.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Module LinearMap
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]
variable {D : Derivation k L L}

def Connection (D : Derivation k L L) (u : V →+ V) : Prop :=
  ∀ c : L, ∀ v, u (c • v) = c • u v + D c • v

lemma exists_connection (D : Derivation k L L) (V : Type*) [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] : ∃ u : V →+ V, Connection D u := by
  let b := finBasis L V
  let u : V →+ V := AddMonoidHom.mk'
    (fun v => ∑ i, D (b.equivFun v i) • b i)
    (fun v w => by simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib])
  refine ⟨u,fun c v => ?_⟩
  change (∑ i, D (b.equivFun (c • v) i) • b i) =
    c • (∑ i, D (b.equivFun v i) • b i) + D c • v
  conv_rhs => rhs; rhs; rw [← b.sum_equivFun v]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,Derivation.leibniz,add_smul,
    Finset.smul_sum,Finset.sum_add_distrib,smul_smul]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [mul_comm])

variable {u w : V →+ V}

def defect {W : Type*} [AddCommGroup W] [Module L W] {w : W →+ W}
    (hu : Connection D u) (hw : Connection D w) (f : W →ₗ[L] V) : W →ₗ[L] V where
  toFun v := u (f v) - f (w v)
  map_add' _ _ := by simp only [map_add,add_sub_add_comm]
  map_smul' c v := by
    change u (f (c • v)) - f (w (c • v)) = c • (u (f v) - f (w v))
    rw [map_smul,hu,hw,map_add,map_smul,map_smul,add_sub_add_right_eq_sub,smul_sub]

lemma Connection.add_linear (hu : Connection D u) (A : End L V) :
    Connection D (u + A.toAddMonoidHom) := by
  intro c v
  change u (c • v) + A (c • v) = c • (u v + A v) + D c • v
  rw [hu,map_smul,smul_add,add_right_comm]

lemma extend_connection [FiniteDimensional L V] (D : Derivation k L L) (X : End L V)
    (w : X.range →+ X.range) (hw : Connection D w) (h : ∀ z : X.range,
      w (X.rangeRestrict z) = X.rangeRestrict (w z)) :
    ∃ u : V →+ V, Connection D u ∧ ∀ v, u (X v) = X (u v) := by
  let W := X.range
  let p := X.rangeRestrict
  let j := W.subtype
  obtain ⟨r,hr⟩ := j.exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective X.range_rangeRestrict
  have h₁ (v : W) : r (j v) = v := LinearMap.congr_fun hr v
  have h₂ (v : W) : p (s v) = v := LinearMap.congr_fun hs v
  obtain ⟨u₀,hu₀⟩ := exists_connection D V
  let A := (defect hu₀ hw j).comp r
  let u := u₀ + (-A).toAddMonoidHom
  have hu : Connection D u := hu₀.add_linear _
  have huj (v : W) : u (j v) = j (w v) := by
    change u₀ (j v) + -(u₀ (j (r (j v))) - j (w (r (j v)))) = _
    rw [h₁,← sub_eq_add_neg,sub_sub_cancel]
  let B := s.comp (defect hw hu p)
  have hb (v : W) : B (j v) = 0 := by
    change s (w (p (j v)) - p (u (j v))) = _
    rw [huj,show w (p (j v)) = p (j (w v)) from h v,sub_self,map_zero]
  refine ⟨u + B.toAddMonoidHom,hu.add_linear _,fun v => ?_⟩
  change u (j (p v)) + B (j (p v)) = j (p (u v + B v))
  rw [huj,hb,add_zero,map_add]
  change _ = j (p (u v) + p (s (w (p v) - p (u v))))
  rw [h₂,add_sub_cancel]

def shift (X : End L V) (a : L) : End L V := X - a • 1

lemma shift_apply (X : End L V) (a : L) (v : V) : shift X a v = X v - a • v := rfl

def annih (X : End L V) : List k → End L V
  | [] => 1
  | c::cs => annih X cs * shift X (algebraMap k L c)

lemma annih_nil (X : End L V) : annih X ([] : List k) = 1 := rfl

lemma annih_cons (X : End L V) (c : k) (cs : List k) :
    annih X (c::cs) = annih X cs * shift X (algebraMap k L c) := rfl

def Stable (W : Submodule L V) (X : End L V) : Prop := ∀ v ∈ W, X v ∈ W

lemma annih_restrict {W : Submodule L V} {X : End L V} (h : Stable W X)
    (cs : List k) (v : W) :
    (annih (X.restrict h) cs v).val = annih X cs v.val := by
  induction cs generalizing v with
  | nil => rfl
  | cons c cs ih =>
    rw [annih_cons,annih_cons,mul_apply_eq_comp,mul_apply_eq_comp,ih]
    rfl

def SplitsOver (k : Type*) [Field k] [Algebra k L] (X : End L V) : Prop :=
  ∃ cs : List k, annih X cs = 0

lemma SplitsOver.restrict {W : Submodule L V} {X : End L V}
    (h : SplitsOver k X) (hw : Stable W X) : SplitsOver k (X.restrict hw) := by
  obtain ⟨cs,hcs⟩ := h
  refine ⟨cs,?_⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [annih_restrict hw,hcs]
  rfl

lemma commuting_connection [FiniteDimensional L V] (D : Derivation k L L) (X : End L V)
    (h : SplitsOver k X) : ∃ u : V →+ V, Connection D u ∧ ∀ v, u (X v) = X (u v) := by
  obtain ⟨cs,h⟩ := h
  induction cs generalizing V with
  | nil =>
    obtain ⟨u,hu⟩ := exists_connection D V
    have hz (v : V) : v = 0 := LinearMap.congr_fun h v
    exact ⟨u,hu,fun v => (hz _).trans (hz _).symm⟩
  | cons c cs ih =>
    let a := algebraMap k L c
    let N := shift X a
    have hX : Stable N.range X := by
      rintro _ ⟨v,rfl⟩
      refine ⟨X v,?_⟩
      rw [show N v = X v - a • v from rfl,map_sub,map_smul]
      rfl
    have hW : annih (X.restrict hX) cs = 0 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      rw [annih_restrict hX]
      obtain ⟨w,hw⟩ := v.property
      rw [← hw]
      exact LinearMap.congr_fun h w
    obtain ⟨w,hw,hc⟩ := ih (X.restrict hX) hW
    have ha : D a = 0 := D.map_algebraMap c
    have hw' (z : N.range) : w (N.rangeRestrict z) = N.rangeRestrict (w z) := by
      change w ((X.restrict hX) z - a • z) = (X.restrict hX) (w z) - a • (w z)
      rw [map_sub,hc,hw,ha,zero_smul,add_zero]
    obtain ⟨u,hu,hc⟩ := extend_connection D N w hw hw'
    refine ⟨u,hu,fun v => ?_⟩
    have e := hc v
    unfold N at e
    rw [shift_apply,shift_apply,map_sub,hu,ha,zero_smul,add_zero] at e
    exact sub_left_injective e

end IsoComm.V19.Hilb.Strict
