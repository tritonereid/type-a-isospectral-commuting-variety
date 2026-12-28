import Proof.V24DepthInputFinite
import Proof.V24DepthInputDepth
import Proof.V19CovSmooth

/-!
# Cohen–Macaulayness and finite flat morphisms

We transfer regular sequences on localizations to a prime above the
chosen prime. Finiteness supplies the matching height equality; this
proves the full Cohen–Macaulay equality, including at non-closed points.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open IsLocalRing RingTheory.Sequence V19.Hilb
variable [IsNoetherianRing R]

abbrev depthAt (P : Ideal R) [P.IsPrime] :=
  IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (Localization.AtPrime P))

lemma depthAt_le (P : Ideal R) [P.IsPrime] : depthAt P ≤ P.height := by
  apply WithBot.coe_le_coe.mp
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P)]
  exact depth_le_dimension

lemma local_depth_flat [IsNoetherianRing S] [Algebra R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p] :
    depthAt p ≤ depthAt q := by
  unfold depthAt
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  apply sSup_le
  rintro _ ⟨l,hr,hm,rfl⟩
  cases hl : l.length with
  | zero => simp
  | succ r =>
    obtain ⟨u,hu,hm',hr'⟩ := Smooth.transfer p q l hl hm hr.toIsWeaklyRegular
    rw [← hu]
    exact Acyclic.depth_of_regular (maximalIdeal _) _ u hm' hr'

/-- Finite flat ascent of Cohen–Macaulayness over an arbitrary Noetherian ring. -/
theorem CohenMacaulay.finite_flat [IsNoetherianRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S] (h : CohenMacaulay R) : CohenMacaulay S := by
  intro Q _
  refine le_antisymm (depthAt_le Q) ?_
  rw [finite_flat_height (R:=R) Q, ← h (Q.under R)]
  exact local_depth_flat (Q.under R) Q

lemma cm_of_sequences (p : Ideal R) [p.IsPrime]
    (h : ∀ r : ℕ, (↑(r + 1) : ℕ∞) = p.height →
      ∃ u : List (Localization.AtPrime p), u.length = r+1 ∧
        (∀ x ∈ u, x ∈ maximalIdeal (Localization.AtPrime p)) ∧
          IsWeaklyRegular (Localization.AtPrime p) u) :
    depthAt p = p.height := by
  refine le_antisymm (depthAt_le p) ?_
  obtain ⟨r,hr⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I:=p))
  cases r with
  | zero => rw [← hr]; simp
  | succ r =>
    obtain ⟨u,hu,hm,hs⟩ := h r hr
    rw [← hr, ← hu]
    exact Acyclic.depth_of_regular (maximalIdeal _) _ u hm hs

end IsoComm.V23.DepthInput
