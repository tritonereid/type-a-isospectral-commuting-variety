import Proof.V19DepthDiagonal

/-!
# The locally closed strata of Definition 4.1

A stratum is specified by its coordinate equivalences at arbitrary primes.
Its closure is the variety of its prime diagonal ideal. Removing all strata
of larger codimension makes each remaining top-codimension stratum closed.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open PrimeSpectrum Coloring Cx MvPolynomial
open scoped Classical
variable {n m : ℕ} {α β : Type*}

abbrev Ambient (n m : ℕ) := PrimeSpectrum (TestPoly n m)

def filtration (n m r : ℕ) : Set (Ambient n m) :=
  {x | (PrimeStratum x.asIdeal).rank ≤ r}

variable (s : Stratum n m α)

def locus : Set (Ambient n m) := {x | (PrimeStratum x.asIdeal).diagonal = s.diagonal}

def neighbourhood : Set (Ambient n m) :=
  {x | (PrimeStratum x.asIdeal).diagonal ≤ s.diagonal}

lemma mem_locus (x : Ambient n m) : x ∈ s.locus ↔
    ∀ a b, (PrimeStratum x.asIdeal).label a = (PrimeStratum x.asIdeal).label b ↔
      s.label a = s.label b := by
  change (PrimeStratum x.asIdeal).diagonal = s.diagonal ↔ _
  rw [le_antisymm_iff,diagonal_le_diagonal,diagonal_le_diagonal]
  exact ⟨fun h a b => ⟨h.1 a b,h.2 a b⟩,fun h => ⟨fun a b => (h a b).mp,fun a b => (h a b).mpr⟩⟩

lemma prime_mem (x : Ambient n m) : x ∈ (PrimeStratum x.asIdeal).locus := rfl

lemma disjoint (t : Stratum n m β) (h : s.diagonal ≠ t.diagonal) :
    Disjoint s.locus t.locus := by
  apply Set.disjoint_left.mpr
  exact fun _ hs ht => h (Eq.trans (Eq.symm hs) ht)

def genericPoint : Ambient n m := ⟨s.diagonal,inferInstance⟩

lemma generic_mem : s.genericPoint ∈ s.locus :=
  le_antisymm (prime_diagonal_le _) ((s.diagonal_le_iff _).mp le_rfl)

lemma closure_locus : closure s.locus = zeroLocus ↑s.diagonal := by
  apply le_antisymm
  · apply closure_minimal _ (isClosed_zeroLocus _)
    intro x hx
    change s.diagonal ≤ x.asIdeal
    rw [← show (PrimeStratum x.asIdeal).diagonal = s.diagonal from hx]
    exact prime_diagonal_le _
  change zeroLocus (R := TestPoly n m) ↑s.genericPoint.asIdeal ⊆ _
  rw [← PrimeSpectrum.closure_singleton]
  exact closure_mono (Set.singleton_subset_iff.mpr s.generic_mem)

lemma open_neighbourhood : IsOpen s.neighbourhood := by
  let O (a b : Label n m) : Set (Ambient n m) :=
    if s.label a = s.label b then Set.univ else
      ↑(basicOpen (X (R:=ℂ) (varX a) - X (varX b))) ∪
      ↑(basicOpen (X (R:=ℂ) (varY a) - X (varY b)))
  have he : s.neighbourhood = ⋂ a, ⋂ b, O a b := by
    ext x
    simp only [neighbourhood,Set.mem_ofPred_eq,diagonal_le_diagonal,Set.mem_iInter,
      label_residue,residue,Prod.mk.injEq,Ideal.Quotient.eq]
    refine forall_congr' fun a => forall_congr' fun b => ?_
    by_cases h : s.label a = s.label b
    · simp [O,h]
    · simp only [O,ite_eq_right h,Set.mem_union,
        SetLike.mem_coe,mem_basicOpen]
      tauto
  rw [he]
  apply isOpen_iInter_of_finite
  intro a
  apply isOpen_iInter_of_finite
  intro b
  unfold O
  split
  · exact isOpen_univ
  exact (basicOpen _).isOpen.union (basicOpen _).isOpen

lemma rank_mono [DecidableEq α] [DecidableEq β] {t : Stratum n m β}
    (h : s.diagonal ≤ t.diagonal) : s.rank ≤ t.rank := by
  have hh := Ideal.height_mono h
  rw [s.codimension,t.codimension,Nat.cast_le] at hh
  omega

lemma rank_strict [DecidableEq α] [DecidableEq β] {t : Stratum n m β}
    (h : s.diagonal < t.diagonal) : s.rank < t.rank := by
  have hh := Ideal.height_add_one_le_of_lt_of_isPrime h
  rw [s.codimension,t.codimension,← Nat.cast_one (R:=ℕ∞),← Nat.cast_add,Nat.cast_le] at hh
  omega

theorem open_filtration (n m r : ℕ) : IsOpen (filtration n m r) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  exact ⟨(PrimeStratum x.asIdeal).neighbourhood,
    fun y hy => ((PrimeStratum y.asIdeal).rank_mono
      (t:=PrimeStratum x.asIdeal) hy).trans hx,
    (PrimeStratum x.asIdeal).open_neighbourhood,show (PrimeStratum x.asIdeal).diagonal ≤ _ from le_rfl⟩

variable [DecidableEq α]

theorem locus_eq : s.locus = filtration n m s.rank ∩ zeroLocus ↑s.diagonal := by
  ext x
  change (PrimeStratum x.asIdeal).diagonal = s.diagonal ↔
    (PrimeStratum x.asIdeal).rank ≤ s.rank ∧ s.diagonal ≤ x.asIdeal
  rw [s.diagonal_le_iff]
  refine ⟨fun he => ⟨(PrimeStratum x.asIdeal).rank_mono he.le,he.ge⟩,fun h => ?_⟩
  exact (h.2.eq_or_lt.resolve_right fun hh => (s.rank_strict hh).not_ge h.1).symm

theorem closed_after_deletion :
    IsClosed ((Subtype.val : filtration n m s.rank → Ambient n m) ⁻¹' s.locus) := by
  have he : (Subtype.val : filtration n m s.rank → Ambient n m) ⁻¹' s.locus =
      Subtype.val ⁻¹' zeroLocus ↑s.diagonal := by
    rw [s.locus_eq]
    ext x
    exact and_iff_right x.property
  rw [he]
  exact (isClosed_zeroLocus _).preimage continuous_subtypeVal

end IsoComm.V19.Stratum
