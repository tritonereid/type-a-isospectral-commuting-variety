import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The components of a family supported on disjoint sections

For an ideal I supported on a finite family of pairwise disjoint closed
sets, saturate by the elements equal to one on a given closed set. These
saturations are pairwise comaximal, their intersection is I, and they are
the unique factors supported on the individual closed sets.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function
open scoped Classical
variable {R ι : Type*} [CommRing R] {I M : Ideal R}

/-- The closed subscheme defined by I contains the section defined by M
and has the same support as that section. -/
def Around (I M : Ideal R) : Prop := I ≤ M ∧ M ≤ I.radical

def piece (I M : Ideal R) : Ideal R where
  carrier := {x | ∃ a : R, 1-a ∈ M ∧ a*x ∈ I}
  zero_mem' := ⟨1,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hax⟩ ⟨b,hb,hby⟩
    refine ⟨a*b,?_,?_⟩
    · rw [show 1 - a*b = 1-a + a*(1-b) by ring]
      exact M.add_mem ha (M.mul_mem_left _ hb)
    · rw [show a*b*(x+y) = b*(a*x) + a*(b*y) by ring]
      exact I.add_mem (I.mul_mem_left _ hax) (I.mul_mem_left _ hby)
  smul_mem' := by
    rintro c x ⟨a,ha,hax⟩
    exact ⟨a,ha,by rw [smul_eq_mul,mul_left_comm]; exact I.mul_mem_left _ hax⟩

lemma le_piece (I M : Ideal R) : I ≤ piece I M :=
  fun _ hx => ⟨1,by simp,by simpa using hx⟩

lemma piece_le (h : I ≤ M) : piece I M ≤ M := by
  rintro x ⟨a,ha,hax⟩
  have hz := M.add_mem (M.mul_mem_right x ha) (h hax)
  rwa [← add_mul,sub_add_cancel,one_mul] at hz

lemma piece_iff (x : R) : x ∈ piece I M ↔ IsCoprime (I.colon {x}) M := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨a,ha,hax⟩
    exact ⟨a,Submodule.mem_colon_singleton.mpr hax,1-a,ha,by ring⟩
  · rintro ⟨a,ha,b,hb,hab⟩
    exact ⟨a,by rwa [show 1-a = b by rw [← hab];ring],Submodule.mem_colon_singleton.mp ha⟩

lemma mem_of_radical (h : M ≤ I.radical) {x : R} (hx : x ∈ piece I M) : x ∈ I := by
  let J := I.colon {x}
  have hJ : I ≤ J := fun a ha => Submodule.mem_colon_singleton.mpr (I.mul_mem_right x ha)
  have hc : IsCoprime J M := (piece_iff _).mp hx
  have ht : J.radical = ⊤ := top_unique (hc.sup_eq.ge.trans
    (sup_le Ideal.le_radical (h.trans (Ideal.radical_mono hJ))))
  have h1 : (1 : R) ∈ J := by rw [Ideal.radical_eq_top.mp ht]; trivial
  simpa using Submodule.mem_colon_singleton.mp h1

lemma coprime (J K : Ideal R) (h : IsCoprime I M)
    (hJ : I ≤ J.radical) (hK : M ≤ K.radical) : IsCoprime J K := by
  rw [Ideal.isCoprime_iff_sup_eq,← Ideal.radical_eq_top]
  exact top_unique (h.sup_eq.ge.trans (sup_le
    (hJ.trans (Ideal.radical_mono le_sup_left)) (hK.trans (Ideal.radical_mono le_sup_right))))

variable [Fintype ι] {v : ι → Ideal R} (hv : Pairwise (IsCoprime on v))

lemma assemble (h : (⨅ i, v i) ≤ I.radical) : (⨅ i, piece I (v i)) = I := by
  refine le_antisymm ?_ (le_iInf fun _ => le_piece _ _)
  intro x hx
  apply mem_of_radical h
  rw [piece_iff]
  have hc (i : ι) (_ : i ∈ Finset.univ) : IsCoprime (I.colon {x}) (v i) :=
    (piece_iff _).mp (Ideal.mem_iInf.mp hx i)
  simpa using Ideal.isCoprime_biInf hc

include hv in
lemma separate (i : ι) :
    ∃ e : R, 1-e ∈ v i ∧ ∀ j, j ≠ i → e ∈ v j := by
  have h (j : ι) (hj : j ∈ ({i} : Finset ι)ᶜ) : IsCoprime (v i) (v j) :=
    hv (by simpa [ne_comm] using hj)
  obtain ⟨a,ha,e,he,h1⟩ := (Ideal.isCoprime_biInf h).exists
  exact ⟨e,by rwa [← h1,add_sub_cancel_right],by simpa using he⟩

include hv in
lemma piece_around (h : Around I (⨅ i, v i)) (i : ι) : Around (piece I (v i)) (v i) := by
  refine ⟨piece_le (h.1.trans (iInf_le _ i)),?_⟩
  intro x hx
  obtain ⟨e,he,he'⟩ := separate hv i
  have he'' : e*x ∈ I.radical := by
    apply h.2
    rw [Ideal.mem_iInf]
    intro j
    by_cases hij : j = i
    · subst j; exact (v i).mul_mem_left _ hx
    · exact (v j).mul_mem_right _ (he' j hij)
  obtain ⟨d,hd⟩ := he''
  refine ⟨d,e^d,?_,by rwa [mul_pow] at hd⟩
  have hm : Ideal.Quotient.mk (v i) e = 1 :=
    by
      have hz := Ideal.Quotient.eq_zero_iff_mem.mpr he
      rw [map_sub,map_one,sub_eq_zero] at hz
      exact hz.symm
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_pow,hm,one_pow,sub_self]

end IsoComm.V19.Hilb.Punctual
