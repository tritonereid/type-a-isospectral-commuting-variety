import Proof.V19CovPuncSplit

/-!
# Uniqueness of the decomposition and its base-change compatibility
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function
open scoped Classical
variable {R T ι : Type*} [CommRing R] [CommRing T] [Fintype ι]
    {I M : Ideal R} {v w : ι → Ideal R}

lemma Around.map (h : Around I M) (f : R →+* T) : Around (I.map f) (M.map f) :=
  ⟨Ideal.map_mono h.1,(Ideal.map_mono h.2).trans (Ideal.map_radical_le f)⟩

lemma around_iInf (h : ∀ i, Around (w i) (v i)) : Around (⨅ i, w i) (⨅ i, v i) := by
  refine ⟨iInf_mono fun i => (h i).1,?_⟩
  have he : (⨅ i, w i).radical = ⨅ i, (w i).radical := by
    simpa [Finset.inf_eq_iInf] using map_finset_inf Ideal.radicalInfTopHom Finset.univ w
  rw [he]
  exact iInf_mono fun i => (h i).2

omit [Fintype ι] in
lemma around_coprime (hv : Pairwise (IsCoprime on v)) (h : ∀ i, Around (w i) (v i)) :
    Pairwise (IsCoprime on w) :=
  fun i j hij => coprime _ _ (hv hij) (h i).2 (h j).2

lemma piece_iInf (hv : Pairwise (IsCoprime on v)) (h : ∀ i, Around (w i) (v i)) (i : ι) :
    piece (⨅ j, w j) (v i) = w i := by
  apply le_antisymm
  · rintro x ⟨a,ha,hax⟩
    exact mem_of_radical (h i).2 ⟨a,ha,Ideal.mem_iInf.mp hax i⟩
  · intro x hx
    obtain ⟨e,he,he'⟩ := separate (around_coprime hv h) i
    refine ⟨e,(h i).1 he,Ideal.mem_iInf.mpr fun j => ?_⟩
    by_cases hj : j = i
    · subst j; exact (w i).mul_mem_left _ hx
    · exact (w j).mul_mem_right x (he' j hj)

omit [Fintype ι] in
lemma map_coprime (hv : Pairwise (IsCoprime on v)) (f : R →+* T) :
    Pairwise (IsCoprime on fun i => (v i).map f) := by
  intro i j hij
  obtain ⟨a,ha,b,hb,h1⟩ := (show IsCoprime (v i) (v j) from hv hij).exists
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨f a,Ideal.mem_map_of_mem _ ha,f b,Ideal.mem_map_of_mem _ hb,by rw [← map_add,h1,map_one]⟩

lemma product_eq (hv : Pairwise (IsCoprime on v)) : (∏ i, v i) = ⨅ i, v i := by
  have h : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (IsCoprime on v) := fun _ _ _ _ h => hv h
  simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ) h

lemma map_inter (hv : Pairwise (IsCoprime on v)) (f : R →+* T) :
    (⨅ i, v i).map f = ⨅ i, (v i).map f := by
  rw [← product_eq hv,← product_eq (map_coprime hv f)]
  exact map_prod (Ideal.mapHom f) _ _

lemma map_piece (hv : Pairwise (IsCoprime on v)) (f : R →+* T)
    (h : Around I (⨅ i, v i)) (i : ι) :
    (piece I (v i)).map f = piece (I.map f) ((v i).map f) := by
  have hh (i : ι) := piece_around hv h i
  have he := map_inter (around_coprime hv hh) f
  rw [assemble h.2] at he
  exact (piece_iInf (map_coprime hv f) (fun i => (hh i).map f) i).symm.trans
    (congrArg (fun J => piece J ((v i).map f)) he.symm)

end IsoComm.V19.Hilb.Punctual
