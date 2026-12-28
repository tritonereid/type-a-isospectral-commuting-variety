import Proof.RowDegree
import Proof.Acyclic

/-!
# The complex for splitting a row into its two coordinate multiples

In degree q add q auxiliary rows. Keep the part that is linear in every
auxiliary row and changes sign upon exchanging any two. The differential
inserts x·a − y·b in the last auxiliary slot. This presentation of the
alternating part needs no normalization by factorials.

The construction works for any family of coefficient submodules stable under
the substitution. Decorated products of all degrees give such families.
-/

noncomputable section
namespace IsoComm.Chart.Row

variable {n r q d : ℕ}

/-- The span of products of d decorated determinants. -/
def generated (n r d : ℕ) : Submodule (Coeff n) (PolyR n r) where
  carrier := {P | Generated d P}
  zero_mem' := .zero _
  add_mem' := fun hp hq => hp.add hq
  smul_mem' a P h := by
    rw [smul_eq]
    change Generated d _
    simpa only [Nat.zero_add] using (coeff_generated (r := r) a).mul h

/-- A family with two distinguished colours a and b and successively more
auxiliary colours, closed under replacing the last one by x·a − y·b. -/
structure System (n r : ℕ) where
  a : Fin r
  b : Fin r
  space : ∀ q : ℕ, Submodule (Coeff n) (PolyR n (r+q))
  closed : ∀ q (P : PolyR n (r+(q+1))), P ∈ space (q+1) →
    subst (relation (a.castAdd q) (b.castAdd q)) P ∈ space q

/-- The determinant system, with arbitrary product degree. -/
def products (n d : ℕ) (a b : Fin r) : System n r where
  a := a
  b := b
  space q := generated n (r+q) d
  closed _ _ h := relation_generated _ _ h

lemma base_ne_aux (a : Fin r) (i : Fin q) : a.castAdd q ≠ Fin.natAdd r i := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

namespace System

variable (F : System n r)

/-- Alternating multilinear part in the last q rows. -/
def term (q : ℕ) : Submodule (Coeff n) (PolyR n (r+q)) where
  carrier := {P | P ∈ F.space q ∧
    (∀ i : Fin q, subst (double (Fin.natAdd r i)) P = P + P) ∧
    (∀ i j : Fin q, i ≠ j →
      subst (exchange (Fin.natAdd r i) (Fin.natAdd r j)) P = -P)}
  zero_mem' := ⟨(F.space q).zero_mem, by simp, by simp⟩
  add_mem' := by
    rintro P Q ⟨hp,hn,ha⟩ ⟨hq,hm,hb⟩
    refine ⟨(F.space q).add_mem hp hq, fun i => ?_, fun i j hij => ?_⟩
    · rw [map_add, hn, hm, add_add_add_comm]
    · rw [map_add, ha _ _ hij, hb _ _ hij, neg_add]
  smul_mem' := by
    rintro c P ⟨hp,hn,ha⟩
    refine ⟨(F.space q).smul_mem c hp, fun i => ?_, fun i j hij => ?_⟩
    · rw [subst_smul, hn, smul_add]
    · rw [subst_smul, ha _ _ hij, smul_neg]

abbrev K (q : ℕ) := ↥(F.term q)

theorem term_zero : F.term 0 = F.space 0 := by
  ext P
  exact ⟨fun h => h.1, fun h => ⟨h, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

theorem bounded (q : ℕ) (hq : n < q) : Subsingleton (F.K q) := by
  have hz (P : F.K q) : P.val = 0 :=
    alternating_vanish (Fin.natAdd r) hq P.property.2.1 P.property.2.2
  exact ⟨fun P Q => Subtype.ext ((hz P).trans (hz Q).symm)⟩

/-- The length is bounded by n, independently of product degree. -/
theorem finite : ∃ N, ∀ i ≥ N, Subsingleton (F.K i) :=
  ⟨n+1, F.bounded⟩

theorem closed_term (q : ℕ) (P : PolyR n (r+(q+1))) (hP : P ∈ F.term (q+1)) :
    subst (relation (F.a.castAdd q) (F.b.castAdd q)) P ∈ F.term q := by
  obtain ⟨hp,hn,ha⟩ := hP
  refine ⟨F.closed q P hp, fun i => ?_, fun i j hij => ?_⟩
  · rw [rel_double _ _ _ (base_ne_aux _ _) (base_ne_aux _ _), Fin.castSucc_natAdd,
      hn, map_add]
  · rw [rel_exchange _ _ _ _ (base_ne_aux _ _) (base_ne_aux _ _)
      (base_ne_aux _ _) (base_ne_aux _ _), Fin.castSucc_natAdd, Fin.castSucc_natAdd,
      ha _ _ (fun h => hij (Fin.castSucc_inj.mp h)), map_neg]

def differential (q : ℕ) : F.K (q+1) →ₗ[Coeff n] F.K q :=
  (linear (relation (F.a.castAdd q) (F.b.castAdd q))).restrict (F.closed_term q)

@[simp] theorem differential_val (q : ℕ) (P : F.K (q+1)) :
    (F.differential q P).val =
      subst (relation (F.a.castAdd q) (F.b.castAdd q)) P.val := rfl

/-- Exchanging the last two auxiliary rows gives opposite signs before
substitution and equal terms afterwards. -/
theorem comp (q : ℕ) : (F.differential q).comp (F.differential (q+1)) = 0 := by
  apply LinearMap.ext
  intro P
  apply Subtype.ext
  have ha := P.property.2.2 (Fin.last q).castSucc (Fin.last (q+1)) (Fin.castSucc_ne_last _)
  rw [Fin.natAdd_castSucc, Fin.natAdd_last, Fin.natAdd_last] at ha
  have he := rel_rel_exchange (F.a.castAdd q) (F.b.castAdd q) P.val
  erw [ha, map_neg, map_neg] at he
  exact neg_eq_self.mp he

open IsoComm.Acyclic

/-- Acyclicity with ideal-depth bounds only through degree n. -/
theorem acyclic {I : Ideal (Coeff n)} (hoff : ExactOff F.K F.differential I)
    (hdepth : ∀ i ≤ n, Bound I i (ModuleCat.of _ (F.K i))) :
    Conclusion F.K F.differential I (Bound I) := by
  apply acyclic_depth F.K F.differential F.comp F.finite hoff
  intro i
  rcases le_or_gt i n with h|h
  · exact hdepth i h
  · exact (bound_criterion I).trivial i _ (F.bounded i h)

/-- Acyclicity with local depth bounds on the exceptional set. -/
theorem acyclic_local {I : Ideal (Coeff n)} (hoff : ExactOff F.K F.differential I)
    (hdepth : ∀ i ≤ n, LocalBound I i (ModuleCat.of _ (F.K i))) :
    Conclusion F.K F.differential I (LocalBound I) := by
  apply IsoComm.Acyclic.acyclic_local F.K F.differential F.comp F.finite hoff
  intro i
  rcases le_or_gt i n with h|h
  · exact hdepth i h
  · exact (localBound_criterion I).trivial i _ (F.bounded i h)

end System
end IsoComm.Chart.Row
