import Proof.V23Depth
import Proof.V19Lemma43

/-! # Depth by regular sequences and vanishing along a whole stratum -/

noncomputable section
namespace IsoComm.V23
open V19 V19.Cx V19.Stratum V19.Hilb V19.Hyper RingTheory.Sequence
open CategoryTheory.Limits
open scoped Classical

/-- The length definition of depth in a local ring, with infinite depth
for a zero module. -/
def sequenceDepth {A : Type} [CommRing A] (I : Ideal A) (M : ModuleCat.{0} A) : ℕ∞ :=
  if Subsingleton M then ⊤ else
    sSup { (rs.length : ℕ∞) | (rs : List A) (_ : IsRegular M rs) (_ : ∀ r ∈ rs, r ∈ I) }

lemma sequenceDepth_eq {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (I : Ideal A) (hI : I ≠ ⊤) (M : ModuleCat.{0} A) [Module.Finite A M] :
    sequenceDepth I M = I.depth M := by
  unfold sequenceDepth
  rcases subsingleton_or_nontrivial M with h|h
  · rw [ite_eq_left h,Ideal.depth_eq_top_of_subsingleton]
  · rw [ite_eq_right (not_subsingleton _),IsLocalRing.ideal_depth_eq_sSup_length_isRegular I hI M]

variable {n m : ℕ} {α : Type*} [DecidableEq α] (s : Stratum n m α)

def stratumDepth (M : Type) [AddCommGroup M] [Module (R n m) M] :=
  ⨅ x : s.locus, sequenceDepth (s.stalkIdeal x.val.asIdeal) (loc x.val.asIdeal M)

omit [DecidableEq α] in
theorem stratumDepth_eq (M : Type) [AddCommGroup M] [Module (R n m) M]
    [Module.Finite (R n m) M] : stratumDepth s M = depthOn s M := by
  apply iInf_congr
  intro x
  have hx : s.diagonal ≤ x.val.asIdeal :=
    (show (PrimeStratum x.val.asIdeal).diagonal = s.diagonal from x.property).symm.le.trans
      (prime_diagonal_le _)
  have hi : s.stalkIdeal x.val.asIdeal ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (s.stalkIdeal_le_maximal _ hx)
  exact sequenceDepth_eq _ hi _

/-- Both lower bounds in Lemma 4.11, with the depth defined by lengths
of regular sequences in all the nonzero stalks. -/
theorem lemma411_sequences (d : ℕ) :
    (↑(s.rank - d) : ℕ∞) ≤ stratumDepth s (term n m d) ∧
    (Function.Injective s.z →
      (↑(2 * (s.rank - d)) : ℕ∞) ≤ stratumDepth s (term n m d)) := by
  have : Module.Finite (R n m) (term n m d) := finite_term n m d
  rw [stratumDepth_eq]
  exact lemma411 s d

/-- Lemma 4.8 on the stalks along a stratum. No incidence or lower
codimension assumption is needed. A bundle is allowed to depend on
the spectator points as well. -/
theorem lemma48 (E : Bundle n m) (a : ℤ) (ha : a < s.rank) :
    ∀ x : s.locus, IsZero (localH (s.stalkIdeal x.val.asIdeal) a
      (image (stalk x.val.asIdeal (E.transform Finset.univ)))) :=
  fun x => s.lemma43 E x.val a ha

end IsoComm.V23
