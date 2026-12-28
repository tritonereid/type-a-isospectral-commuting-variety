import Proof.V19CovStrictRank

/-!
# Failure of a vector to be cyclic for the first coordinate

For a cyclic commuting pair, a proper span of the powers of X gives
a nonzero left eigenvector vanishing on v. Its product by Y cannot be
a multiple of it, so that eigenspace has dimension at least two.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Module LinearMap
open scoped Classical
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]
variable {X Y : End L V} {v : V} {cs : List k}

def CyclicPair (X Y : End L V) (v : V) : Prop :=
  ∀ W : Submodule L V, Stable W X → Stable W Y → v ∈ W → W = ⊤

def Defective (X : End L V) (v : V) : Prop :=
  ∃ f : Dual L V, f ≠ 0 ∧ ∀ i : ℕ, f ((X ^ i) v) = 0

lemma vanishing_powers (cs : List k) {f : Dual L V}
    (h : ∀ i : ℕ, f ((X ^ i) v) = 0) (i : ℕ) : f (annih X cs ((X ^ i) v)) = 0 := by
  induction cs generalizing i with
  | nil => exact h i
  | cons a cs ih =>
    rw [annih_cons,mul_apply_eq_comp,shift_apply,map_sub,map_sub,map_smul,map_smul,
      ← mul_apply_eq_comp X (X^i),← pow_succ',ih,ih,smul_zero,sub_zero]

lemma left_eigen {f : Dual L V} (hf : f ≠ 0) (hv : ∀ i : ℕ, f ((X ^ i) v) = 0)
    (hh : f.comp (annih X cs) = 0) :
    ∃ a ∈ cs, ∃ g : Dual L V, g ≠ 0 ∧ g v = 0 ∧ ∀ z, g (N X a z) = 0 := by
  induction cs with
  | nil => exact (hf hh).elim
  | cons a cs ih =>
    by_cases he : f.comp (annih X cs) = 0
    · obtain ⟨b,hb,h⟩ := ih he
      exact ⟨b,List.mem_cons_of_mem _ hb,h⟩
    · refine ⟨a,List.mem_cons_self,_,he,?_,fun z => LinearMap.congr_fun hh z⟩
      have h := vanishing_powers cs hv 0
      rw [pow_zero,one_apply_eq_self] at h
      exact h

lemma dual_dim [FiniteDimensional L V] (N : End L V) :
    finrank L N.range.dualAnnihilator = finrank L N.ker := by
  exact Nat.add_left_cancel ((Subspace.finrank_add_finrank_dualAnnihilator_eq N.range).trans
    N.finrank_range_add_finrank_ker.symm)

lemma eigen_large [FiniteDimensional L V] (h : annih X cs = 0)
    (hc : ∀ z, Y (X z) = X (Y z)) (hcy : CyclicPair X Y v) (hdef : Defective X v) :
    ∃ a ∈ cs, 1 < finrank L (eig X a) := by
  obtain ⟨f,hf,hfv⟩ := hdef
  obtain ⟨a,ha,g,hg,hv,he⟩ := left_eigen (cs := cs) hf hfv (by rw [h,comp_zero])
  refine ⟨a,ha,?_⟩
  let W := (N X a).range.dualAnnihilator
  have hgw : g ∈ W := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨z,rfl⟩
    exact he z
  have hy : g.comp Y ∈ W := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨z,rfl⟩
    rw [comp_apply,show Y (N X a z) = N X a (Y z) from (Connection.lin k Y).shift_comm hc a z]
    exact he _
  let G : W := ⟨g,hgw⟩
  have hn : G ≠ 0 := fun e => hg (congrArg Subtype.val e)
  have : Nontrivial W := ⟨G,0,hn⟩
  have hk : eig X a = (N X a).ker := by ext; exact eig_iff
  have hd : finrank L W = finrank L (eig X a) := by rw [hk]; exact dual_dim (N X a)
  rw [← hd]
  by_contra! hle
  have hr := (finrank_eq_one_iff_of_ne_zero G hn).mp
    (le_antisymm hle (finrank_pos (R := L) (M := W)))
  have hm : (⟨g.comp Y,hy⟩ : W) ∈ Submodule.span L {G} := by rw [hr];exact Submodule.mem_top
  obtain ⟨c,heq⟩ := Submodule.mem_span_singleton.mp hm
  have heq' : c • g = g.comp Y := congrArg Subtype.val heq
  apply hg
  apply ker_eq_top.mp
  refine hcy _ ?_ ?_ hv
  · intro z hz
    have e := he z
    rw [N,shift_apply,map_sub,map_smul,show g z = 0 from hz,smul_zero,sub_zero] at e
    exact e
  · intro z hz
    change g.comp Y z = 0
    rw [← heq',LinearMap.smul_apply,show g z = 0 from hz,smul_zero]

end IsoComm.V19.Hilb.Strict
