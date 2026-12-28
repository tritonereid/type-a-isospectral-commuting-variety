import Proof.Clusters

/-!
# Regularity of integral functions where no four joint values coincide

The bound is on each joint coincidence class separately. Arbitrarily many
different pairs and triples can occur at the same prime.
-/

noncomputable section
open MvPolynomial
namespace IsoComm

variable {n s d : ℕ}

def joint (c : Bool) (i : Fin n) : Coord n := if c then eigA i else eigB i

def residueZ (P : Ideal (Coord n)) (c : Bool) (i : Fin n) :=
  Ideal.Quotient.mk P (joint c i)

def clusterOpen (s : ℕ) (P : Ideal (Coord n)) : Prop :=
  Chart.Block.OnlySmall s (residueZ P)

lemma residueZ_eq (P : Ideal (Coord n)) (c : Bool) (i j : Fin n) :
    residueZ P c i = residueZ P c j ↔ joint c i - joint c j ∈ P := by
  exact Ideal.Quotient.eq

lemma small_of_noTriple (P : Ideal (Coord n)) (h : noTriple (@eigA n) (@eigB n) P) :
    clusterOpen 2 P := by
  intro m a ha
  by_contra! hm
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  let k : Fin m := ⟨2,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hik : i ≠ k := by simp [i,k]
  have hjk : j ≠ k := by simp [j,k]
  have hd (c : Bool) (v : Fin m) :
      joint c (a i) - joint c (a v) ∈ P := (residueZ_eq P c _ _).mp (ha c i v)
  exact h _ _ _ (a.injective.ne hij) (a.injective.ne hik) (a.injective.ne hjk)
    ⟨hd true j,hd true k,hd false j,hd false k⟩

lemma clusterOpen_mono {P : Ideal (Coord n)} {s t : ℕ} (h : clusterOpen s P) (hst : s ≤ t) :
    clusterOpen t P :=
  fun _ a ha => (h a ha).trans hst

namespace Chart
open Block

def spectral (D : Poly n) : Coord n := aeval (atZ joint) D

lemma spectral_value {D : Poly n} (h : Generated 0 D) (p : Param n) :
    value p (spectral D) = eval (sample p) D := by
  refine h.zero_induction (motive := fun D => value p (spectral D) = eval (sample p) D) ?_ ?_ ?_ ?_
  · intro c
    rw [spectral,aeval_C,AlgHom.commutes,eval_C]; rfl
  · intro P Q hp hq; unfold spectral at *; rw [map_add,map_add,hp,hq,map_add]
  · intro P i hp; unfold spectral at *; rw [map_mul,map_mul,hp,map_mul,aeval_X,eval_X]; rfl
  · intro P i hp; unfold spectral at *; rw [map_mul,map_mul,hp,map_mul,aeval_X,eval_X]; rfl

lemma spectral_quotient (P : Ideal (Coord n)) (D : Poly n) :
    Ideal.Quotient.mk P (spectral D) = aeval (atZ (residueZ P)) D := by
  let f := Ideal.Quotient.mkₐ ℂ P
  have he : f.comp (aeval (atZ (r := n) (@joint n))) =
      aeval (atZ (r := n) (residueZ P)) := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rcases s with ⟨u,i⟩|i|i
    · exact map_zero f
    · rfl
    · rfl
  exact DFunLike.congr_fun he D

theorem regular_of_local {z : Norm n} {D Q : Poly n} (hp : Cleared z d Q)
    {P : Ideal (Coord n)} (h : Generated 0 D) (hn : aeval (atZ (residueZ P)) D ≠ 0)
    (hg : Generated d (Q * D)) :
    ∃ t : Coord n, t ∉ P ∧ ∃ a : Coord n,
      algebraMap (Coord n) (Rat n) t * z.val = algebraMap (Coord n) (Rat n) a := by
  let w := algebraMap (Coord n) (Norm n) (spectral D) * z
  have hw : Cleared w d (Q * D) := by
    intro p
    unfold w
    rw [map_mul,hp,← spectral_value h p,map_mul,chartValue_base]
    change _ = _ * (value p (spectral D) * _)
    rw [mul_assoc,mul_comm (value p (spectral D))]
  obtain ⟨a,ha⟩ := descend_of_generated hw hg
  refine ⟨spectral D,?_,a,congrArg Subtype.val ha.symm⟩
  rwa [← Ideal.Quotient.eq_zero_iff_mem, spectral_quotient]

theorem integral_small (h : ∀ m ≤ s, ∀ d, Interpolation m n d) (z : Norm n) :
    RegularOn (@clusterOpen n s) (z.val : Rat n) := by
  intro P _ hp
  obtain ⟨d,Q,hQ,hw⟩ := exists_cleared z
  obtain ⟨D,hD,hn,hgen⟩ := local_of_small (fun m hm => h m hm d) (residueZ P) hp
  exact regular_of_local hQ hD hn (hgen Q hw hQ.pair)

theorem regular_no_four (z : Norm n) :
    RegularOn (@clusterOpen n 3) (z.val : Rat n) :=
  integral_small (fun m hm d => interpolation_small n d m hm) z

theorem regular_no_three (z : Norm n) :
    RegularOn (noTriple (@eigA n) (@eigB n)) (z.val : Rat n) :=
  fun P hp h => regular_no_four z P hp (clusterOpen_mono (small_of_noTriple P h) (by decide))

end Chart
end IsoComm
