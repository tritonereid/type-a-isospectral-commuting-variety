import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Height in a relative polynomial line

The relative height of a prime in a polynomial ring over a Noetherian
ring is at most one. The presence of a monic polynomial forces equality.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open Polynomial Ideal IsLocalization
variable {R : Type} [CommRing R] [IsNoetherianRing R]

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
lemma line_upper (p : Ideal R) [p.IsPrime] (P : Ideal R[X]) [P.IsPrime] [P.LiesOver p] :
    P.height ≤ p.height + 1 := by
  let A := Localization.AtPrime p
  let q := p.map (algebraMap R A)
  have hq : q.IsMaximal := by
    rw [show q = IsLocalRing.maximalIdeal A from Localization.AtPrime.map_eq_maximalIdeal]
    exact IsLocalRing.maximalIdeal.isMaximal A
  let Q := P.map (algebraMap R[X] A[X])
  have h : Disjoint (p.primeCompl.map C : Set R[X]) P := by
    refine Set.disjoint_left.mpr fun a ⟨b,hb⟩ ha => hb.1 ?_
    rwa [SetLike.mem_coe, P.over_def p, under_def, mem_comap, algebraMap_eq, hb.2]
  have hQ : Q.IsPrime := isPrime_of_isPrime_disjoint _ _ P inferInstance h
  have hL : Q.LiesOver q := liesOver_of_isPrime_of_disjoint p.primeCompl _ _ h
  obtain ⟨J,hJ,hQJ⟩ := Q.exists_le_maximal hQ.ne_top
  have : J.LiesOver q :=
    ⟨hq.eq_of_le IsPrime.ne_top' ((Q.over_def q).le.trans (comap_mono hQJ))⟩
  have hP : Q.height = P.height := height_map_of_disjoint _ _ h
  have hp : q.height = p.height := height_map_of_disjoint p.primeCompl p
    (Disjoint.symm (Set.disjoint_left.mpr fun _ a b => b a))
  rw [← hP, ← hp, ← Polynomial.height_eq_height_add_one q J]
  exact height_mono hQJ

lemma line_height (P : Ideal R[X]) [P.IsPrime]
    {f : R[X]} (hf : f.Monic) (h : f ∈ P) :
    P.height = (P.under R).height + 1 := by
  let p := P.under R
  have : p.IsPrime := inferInstanceAs ((P.under R).IsPrime)
  refine le_antisymm (line_upper _ _) ?_
  have hlt : p.map C < P := by
    refine lt_of_le_not_ge map_comap_le fun hle => ?_
    have hn : f.leadingCoeff ∈ p := (mem_map_C_iff.mp (hle h)) f.natDegree
    exact this.ne_top ((Ideal.eq_top_iff_one p).mpr (hf.leadingCoeff ▸ hn))
  have he : (p.map C).height = p.height := by
    have : (p.map C).LiesOver p := ⟨by
      apply le_antisymm le_comap_map
      exact comap_mono hlt.le⟩
    rw [height_eq_height_add_of_liesOver_of_hasGoingDown p (p.map C),
      algebraMap_eq, map_quotient_self, height_bot, add_zero]
  exact (congrArg (· + 1) he.symm).le.trans (height_add_one_le_of_lt_of_isPrime hlt)

end IsoComm.V23.DepthInput
