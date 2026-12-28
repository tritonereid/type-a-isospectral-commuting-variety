import Proof.V19CovStrictTrace

/-!
# Separating eigenspaces and extracting the last nonzero power

The operator obtained by omitting all factors for a fixed eigenvalue
is scalar and nonzero on its eigenspace. It kills all other eigenspaces.
Its last nonzero image under the nilpotent shift will detect one more
independent trace constraint.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Module LinearMap
open scoped Classical
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]
variable {D : Derivation k L L} {u : V →+ V} {X Y : End L V}

abbrev eig (X : End L V) (a : k) := X.eigenspace (algebraMap k L a)

abbrev N (X : End L V) (a : k) := shift X (algebraMap k L a)

lemma eig_iff {v : V} {a : k} : v ∈ eig X a ↔ N X a v = 0 := by
  rw [eig,Module.End.mem_eigenspace_iff,N,shift_apply,sub_eq_zero]

lemma annih_eig_val (a : k) (cs : List k) {v : V} (hv : v ∈ eig X a) :
    annih X cs v = algebraMap k L ((cs.map (fun b => a-b)).prod) • v := by
  induction cs with
  | nil => simp [annih]
  | cons b cs ih =>
    have e := Module.End.mem_eigenspace_iff.mp hv
    rw [annih_cons,mul_apply_eq_comp,shift_apply,e,← sub_smul,← map_sub,map_smul,
      ih,smul_smul,List.map_cons,List.prod_cons,map_mul]

def others (cs : List k) (a : k) := cs.filter (fun b => decide (b ≠ a))

omit [Field k] in
lemma mem_others {cs : List k} {a b : k} : b ∈ others cs a ↔ b ∈ cs ∧ b ≠ a := by
  simp [others]

lemma annih_factor (X : End L V) (cs : List k) (a : k) :
    ∃ d : ℕ, annih X cs = N X a ^ d * annih X (others cs a) := by
  induction cs with
  | nil => exact ⟨0,by rw [pow_zero,one_mul];rfl⟩
  | cons b cs ih =>
    obtain ⟨d,hd⟩ := ih
    have e : ∀ v, N X a (X v) = X (N X a v) := by
      intro v
      rw [N,shift_apply,shift_apply,map_sub,map_smul]
    have hc : annih X (others cs a) * N X a = N X a * annih X (others cs a) := by
      apply LinearMap.ext
      intro v
      exact ((Connection.lin k (N X a)).annih_comm e _ v).symm
    by_cases h : b = a
    · subst b
      refine ⟨d+1,?_⟩
      have ho : others (a::cs) a = others cs a := by simp [others]
      rw [annih_cons,hd,ho,pow_succ,mul_assoc,mul_assoc,← hc]
    · refine ⟨d,?_⟩
      have ho : others (b::cs) a = b :: others cs a := by simp [others,h]
      rw [annih_cons,hd,ho,annih_cons,mul_assoc]

structure Projection (X : End L V) (cs : List k) (a : k) where
  op : End L V
  on_self : ∀ v ∈ eig X a, op v = v
  on_other : ∀ b ∈ cs, b ≠ a → ∀ v ∈ eig X b, op v = 0
  respect : ∀ {D : Derivation k L L} {u : V →+ V}, Connection D u →
    (∀ v, u (X v) = X (u v)) → ∀ v, u (op v) = op (u v)
  nil : ∃ d : ℕ, N X a ^ d * op = 0

variable {cs : List k} {a : k}

def proj (h : annih X cs = 0) (a : k) : Projection X cs a := by
  let b := ((others cs a).map (fun t => a-t)).prod
  have hb : b ≠ 0 := by
    apply List.prod_ne_zero
    intro hm
    obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
    exact (mem_others.mp ht).2 (sub_eq_zero.mp he).symm
  refine {
    op := algebraMap k L b⁻¹ • annih X (others cs a)
    on_self := ?_
    on_other := ?_
    respect := ?_
    nil := ?_
  }
  · intro v hv
    rw [LinearMap.smul_apply,annih_eig_val a _ hv,smul_smul,← map_mul,inv_mul_cancel₀ hb,
      map_one,one_smul]
  · intro t ht hne v hv
    have he : ((others cs a).map (fun j => t-j)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨t,mem_others.mpr ⟨ht,hne⟩,sub_self _⟩)
    rw [LinearMap.smul_apply,annih_eig_val t _ hv,he,map_zero,zero_smul,smul_zero]
  · intro D u hu hx v
    rw [LinearMap.smul_apply,hu,D.map_algebraMap,zero_smul,add_zero,
      hu.annih_comm hx,LinearMap.smul_apply]
  · obtain ⟨d,hd⟩ := annih_factor X cs a
    exact ⟨d,by rw [mul_smul_comm,← hd,h,smul_zero]⟩

namespace Projection
variable (p : Projection X cs a)

def stage (d : ℕ) : End L V := N X a ^ d * p.op

lemma stage_succ (d : ℕ) : p.stage (d+1) = N X a * p.stage d := by
  rw [stage,stage,pow_succ',mul_assoc]

lemma stage_comm (hu : Connection D u) (hx : ∀ v, u (X v) = X (u v))
    (d : ℕ) (v : V) : u (p.stage d v) = p.stage d (u v) := by
  induction d with
  | zero => rw [stage,pow_zero,one_mul,p.respect hu hx]
  | succ d ih =>
    rw [stage_succ,mul_apply_eq_comp,mul_apply_eq_comp,hu.shift_comm hx,ih]

lemma stage_last (h : Nontrivial (eig X a)) : ∃ d : ℕ, p.stage d ≠ 0 ∧ p.stage (d+1) = 0 := by
  have e : ∃ d, p.stage d = 0 := p.nil
  have hn : p.stage 0 ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0 : eig X a)
    intro he
    rw [stage,pow_zero,one_mul] at he
    apply hv
    exact Subtype.ext ((p.on_self _ v.property).symm.trans (LinearMap.congr_fun he v))
  have hg : 0 < Nat.find e := Nat.pos_of_ne_zero (by
    intro he
    exact hn (he ▸ Nat.find_spec e))
  exact ⟨Nat.find e - 1,Nat.find_min e (Nat.sub_lt hg (by decide)),
    by rw [Nat.sub_add_cancel hg];exact Nat.find_spec e⟩

lemma stage_eig {d : ℕ} (hz : p.stage (d+1) = 0) :
    (p.stage d).range ≤ eig X a := by
  rintro _ ⟨v,rfl⟩
  rw [eig_iff]
  rw [stage_succ] at hz
  exact LinearMap.congr_fun hz v

end Projection
end IsoComm.V19.Hilb.Strict
