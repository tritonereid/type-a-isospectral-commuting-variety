import Proof.V19CovReesEval
import Proof.V19DepthDen
import Proof.V19Param

/-!
# The affine rings of the projective ordered Hilbert scheme

All finite intersections are homogeneous localizations of the one Rees
algebra. The equivalences below intertwine the restriction maps with
the inclusions of the concrete ordered rings in the function field.
-/

noncomputable section
namespace IsoComm.V19.Hilb.OrderedProj
open Rees
open scoped Classical
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

def minor (n m : ℕ) (i : Fin (count n m)) := delta n (index n m i).val

lemma span_minor (n m : ℕ) : Ideal.span (Set.range (minor n m)) = altIdeal n m := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i,rfl⟩
    exact delta_mem _ _
  · rintro _ ⟨b,rfl⟩
    by_cases hb : delta n b = 0
    · rw [hb]; exact zero_mem _
    exact Ideal.subset_span ⟨(index n m).symm ⟨b,hb⟩,by simp [minor]⟩

abbrev Gr (n m : ℕ) := piece (altIdeal n m)

def basic (S : Finset (Fin (count n m))) : ReesRing (altIdeal n m) :=
  elem (den n m S) (den_mem n m S)

lemma basic_deg (S : Finset (Fin (count n m))) : basic S ∈ Gr n m S.card :=
  elem_mem _ _

lemma basic_prod (S : Finset (Fin (count n m))) :
    basic S = ∏ i ∈ S, coord (span_minor n m) i := by
  induction S using Finset.induction_on with
  | empty =>
    apply Subtype.ext
    simp only [Finset.prod_empty]
    change Polynomial.monomial (Finset.card (∅ : Finset (Fin (count n m)))) (den n m ∅) = 1
    simp [den]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,← ih]
    apply Subtype.ext
    change Polynomial.monomial (insert i S).card (den n m (insert i S)) =
      Polynomial.monomial 1 (minor n m i) * Polynomial.monomial S.card (den n m S)
    rw [Polynomial.monomial_mul_monomial,Finset.card_insert_of_notMem hi,Nat.add_comm,
      den,Finset.prod_insert hi]
    rfl

lemma basic_singleton (i : Fin (count n m)) :
    basic {i} = coord (span_minor n m) i := by rw [basic_prod,Finset.prod_singleton]

lemma basic_of_subset (h : S ⊆ T) : basic T = basic S * basic (T \ S) := by
  rw [basic_prod,basic_prod,basic_prod,mul_comm,Finset.prod_sdiff h]

lemma basic_ne (S : Finset (Fin (count n m))) :
    embed n m (ev _ (basic S)) ≠ 0 := by
  rw [basic,ev_elem,Ne,embed_zero]
  exact den_ne _ _ _

abbrev Aff (S : Finset (Fin (count n m))) :=
  HomogeneousLocalization.Away (Gr n m) (basic S)

def read (S : Finset (Fin (count n m))) : Aff S →+* K n m :=
  special (embed n m) (basic_ne S)

lemma read_injective (S : Finset (Fin (count n m))) : Function.Injective (read S) :=
  special_injective _ _ (embed_inj n m) (basic_deg S)

lemma read_mem (y : Aff S) : read S y ∈ ordered n m S := by
  obtain ⟨d,a,ha,e⟩ := (special_range _ (basic_ne S) (basic_deg S) (read S y)).mp ⟨y,rfl⟩
  erw [show ev _ (basic S) = den n m S from ev_elem _ _] at e
  rw [← e]
  exact div_mem_pow ha

def readChart (S : Finset (Fin (count n m))) : Aff S →+* U S where
  toFun y := ⟨_,read_mem y⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_mul' x y := Subtype.ext (map_mul _ x y)

def chartIso (S : Finset (Fin (count n m))) : Aff S ≃+* U S :=
  RingEquiv.ofBijective (readChart S) (by
    constructor
    · intro x y e
      exact read_injective S (congrArg Subtype.val e)
    · intro x
      obtain ⟨d,a,ha,he⟩ := represented_of_mem x.property
      have h : ∃ z, special _ (basic_ne S) z = x.val := by
        rw [special_range _ _ (basic_deg S)]
        exact ⟨d,a,ha,by rw [show ev _ (basic S) = den n m S from ev_elem _ _]; exact he⟩
      obtain ⟨z,hz⟩ := h
      exact ⟨z,Subtype.ext hz⟩)

lemma chartIso_val (z : Aff S) : (chartIso S z).val = read S z := rfl

lemma chartIso_scalar (S : Finset (Fin (count n m))) (p : R n m) :
    chartIso S (HomogeneousLocalization.fromZeroRingHom (Gr n m)
      (Submonoid.powers (basic S)) (zeroIso _ p)) = inc S p :=
  Subtype.ext (special_scalar _ _ p)

lemma chartIso_incl (h : S ⊆ T) (z : Aff S) :
    chartIso T (HomogeneousLocalization.awayMap (Gr n m)
      (basic_deg (T \ S)) (basic_of_subset h) z) =
      Subalgebra.inclusion (ordered_mono h) (chartIso S z) :=
  Subtype.ext (special_awayMap _ (basic_ne S) (basic_deg S)
    (basic_deg _) (basic_of_subset h) (basic_ne T) z)

end IsoComm.V19.Hilb.OrderedProj
