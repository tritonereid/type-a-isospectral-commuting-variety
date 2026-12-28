import Proof.V19CxDetect
import Proof.V19CxLocal

/-!
# The degree-r term on a diagonal stratum

At half-codimension r, at most one face of size r survives. If it
does, the input action on its localization has the interpolation
property used by the trace calculation.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open scoped Classical

variable (P : Ideal (TestPoly n m)) [P.IsPrime] {a : ℕ}

abbrev stalkTerm (P : Ideal (TestPoly n m)) [P.IsPrime] (a : ℕ) :=
  (covCube n m).Local P.primeCompl a

abbrev stalkS (P : Ideal (TestPoly n m)) [P.IsPrime] (a : ℕ) (τ : Orderings m) :=
  (permute n τ).loc P.primeCompl a

abbrev stalkQ (P : Ideal (TestPoly n m)) [P.IsPrime] (a : ℕ) (H : TestPoly n m) :=
  (multiply H).loc P.primeCompl a

lemma stalk_zero_criterion (x : term n m a)
    (h : ∀ E : Cell m a, E.val ⊆ (PrimeStratum P).hits →
      ∃ r ∈ P.primeCompl, r • x E = 0) :
    ∃ r ∈ P.primeCompl, r • x = 0 := by
  have hf (E : Cell m a) : ∃ r ∈ P.primeCompl, r • x E = 0 := by
    by_cases he : E.val ⊆ (PrimeStratum P).hits
    · exact h E he
    · exact LocalizedModule.subsingleton_iff.mp (subsingleton_of_not_subset P E.val he) (x E)
  choose f hmem hkill using hf
  refine ⟨∏ E,f E,P.primeCompl.prod_mem (fun E _ => hmem E),?_⟩
  funext E
  obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ E)
  rw [Pi.smul_apply,hb,mul_comm,mul_smul,hkill E,smul_zero]
  rfl

lemma stalk_eq (s : P.primeCompl) {x y : term n m a}
    (h : ∀ E : Cell m a, E.val ⊆ (PrimeStratum P).hits →
      ∃ r ∈ P.primeCompl, r • (x E - y E) = 0) :
    LocalizedModule.mk x s = LocalizedModule.mk y s := by
  obtain ⟨r,hr,hkill⟩ := stalk_zero_criterion P (x-y) h
  rw [smul_sub,sub_eq_zero] at hkill
  refine LocalizedModule.mk_eq.mpr ⟨⟨r,hr⟩,?_⟩
  change r • (s.val • x) = r • (s.val • y)
  rw [smul_comm r,smul_comm r,hkill]

lemma stalk_eq_of_eq (s : P.primeCompl) {x y : term n m a}
    (h : ∀ E : Cell m a, E.val ⊆ (PrimeStratum P).hits → x E = y E) :
    LocalizedModule.mk x s = LocalizedModule.mk y s := by
  apply stalk_eq P s
  exact fun E he => ⟨1,P.primeCompl.one_mem,by rw [h E he,sub_self,smul_zero]⟩

theorem stalk_zero (ha : (PrimeStratum P).hits.card < a) :
    Subsingleton (stalkTerm P a) := by
  refine LocalizedModule.subsingleton_iff.mpr fun x => stalk_zero_criterion P x (fun E he => ?_)
  have h := Finset.card_le_card he
  rw [E.property] at h
  exact (ha.not_ge h).elim

def uniform (n m a : ℕ) : Raw n m →ₗ[TestPoly n m] term n m a :=
  LinearMap.pi (fun E : Cell m a => pack n E.val)

@[simp] lemma uniform_apply (F : Raw n m) (E : Cell m a) :
    uniform n m a F E = pack n E.val F := rfl

def origin (P : Ideal (TestPoly n m)) [P.IsPrime] (a : ℕ) :
    Raw n m →ₗ[TestPoly n m] stalkTerm P a :=
  (LocalizedModule.mkLinearMap P.primeCompl _).comp (uniform n m a)

lemma origin_apply (F : Raw n m) :
    origin P a F = LocalizedModule.mk (uniform n m a F) 1 := rfl

lemma origin_denominators (ha : (PrimeStratum P).hits.card = a) (x : stalkTerm P a) :
    ∃ F : Raw n m, ∃ d : TestPoly n m, d ∉ P ∧ origin P a F = d • x := by
  induction x using LocalizedModule.induction_on with
  | _ x s =>
    let U : Cell m a := ⟨(PrimeStratum P).hits,ha⟩
    obtain ⟨F,hF⟩ := pack_surjective n U.val (x U)
    refine ⟨F,s.val,s.property,?_⟩
    rw [origin_apply,LocalizedModule.smul'_mk]
    change _ = LocalizedModule.mk (s • x) s
    rw [LocalizedModule.mk_cancel]
    apply stalk_eq_of_eq
    intro E he
    have hu : E = U := Subtype.ext (Finset.eq_of_subset_of_card_le he (by rw [E.property,ha]))
    subst E
    exact hF

lemma entry_sub (c t : Labels n m) (F G : Raw n m) :
    entry c t (F-G) = entry c t F - entry c t G := by
  rw [eq_sub_iff_add_eq,← entry_add,sub_add_cancel]

lemma origin_eq {c : Labels n m} (ha : (PrimeStratum P).hits.card = a)
    (hz : Function.Injective (PrimeStratum P).z)
    (hc : Valid (PrimeStratum P).hits c) (hm : Matches P c)
    (F G : Raw n m) (he : ∀ t, entry c t F = entry c t G) :
    origin P a F = origin P a G := by
  rw [origin_apply,origin_apply]
  apply stalk_eq
  intro E hE
  change ∃ r ∈ P.primeCompl, r • (pack n E.val F - pack n E.val G) = 0
  rw [← map_sub]
  refine local_rel P E.val (F-G) ?_
  intro b hb hn t
  have hU := Finset.eq_of_subset_of_card_le hE (by rw [ha,E.property])
  have ht : truncate (PrimeStratum P).hits c = c := by
    funext k
    by_cases hk : k ∈ (PrimeStratum P).hits
    · simp [truncate,hk]
    · simp [truncate,hk,hc.free k hk]
  rw [Symm.unique_match hz hc hm hb hn hE,hU,ht,entry_sub,he,sub_self]

def topTable {c : Labels n m} (ha : (PrimeStratum P).hits.card = a)
    (hz : Function.Injective (PrimeStratum P).z)
    (hc : Valid (PrimeStratum P).hits c) (hm : Matches P c) :
    StalkTable P c (stalkS P a) (stalkQ P a) where
  f := origin P a
  denominators := origin_denominators P ha
  eq := origin_eq P ha hz hc hm
  perm τ F := by rw [origin_apply,origin_apply,LocalizedModule.map_mk]; rfl
  poly H F := by rw [origin_apply,origin_apply,LocalizedModule.map_mk]; rfl

/-- Every nonzero stable subquotient has a nonzero invariant,
even one lifted from the numerator's invariant submodule. -/
theorem stalk_detects : Detects P (stalkS P (PrimeStratum P).rank)
    (stalkQ P (PrimeStratum P).rank) := by
  rcases (PrimeStratum P).hits_le.eq_or_lt with e|h
  · obtain ⟨c,hc,hm⟩ := Symm.exists_match P
    exact (topTable P e ((PrimeStratum P).z_injective e) hc hm).detects
      (separated_of_rank hc hm e)
  · have := stalk_zero P h
    exact detects_of_subsingleton P _ _

end IsoComm.V19.Cx
