import Proof.V24DepthInputFinite
import Proof.V19CxFramePull
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Projective dimension one at every point of the family

We track the height of each component through all the flat extensions.
At a point on the family a projective ideal would be a principal ideal
of height two in the local ring, contradicting the principal ideal theorem.
-/

noncomputable section
namespace IsoComm.V23.DepthInput
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped Classical TensorProduct
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 95000
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
open Ideal V19.Hilb

/-- The two properties to preserve under flat base change. -/
structure PlaneIdeal (I : Ideal R) : Prop where
  bound : HasProjectiveDimensionLE (ModuleCat.of R I) 1
  components (P : Ideal R) (h : P ∈ I.minimalPrimes) : P.height = 2

theorem of_finite_projective [IsNoetherianRing R] (I : Ideal (plane R))
    [Module.Finite R (plane R ⧸ I)] [Module.Projective R (plane R ⧸ I)] :
    PlaneIdeal I := ⟨plane_ideal I, component_height I⟩

section Flat
variable [Algebra R S] [Module.Flat R S] {I : Ideal R}

lemma flat_ideal (h : HasProjectiveDimensionLE (ModuleCat.of R I) d) :
    HasProjectiveDimensionLE (ModuleCat.of S (I.map (algebraMap R S))) d := by
  have := flat_change (S:=S) (ModuleCat.of R I) h
  exact hasProjectiveDimensionLE_of_linearEquiv (M:=ModuleCat.of S (S ⊗[R] I))
    (External.pull S I) d

lemma minimal_under {Q : Ideal S} (h : Q ∈ (I.map (algebraMap R S)).minimalPrimes) :
    Q.under R ∈ I.minimalPrimes := by
  have := h.1.1
  refine ⟨⟨inferInstance, map_le_iff_le_comap.mp h.1.2⟩, ?_⟩
  intro p hp hle
  have := hp.1
  obtain ⟨P,hPQ,hP,hpP⟩ := Ideal.exists_ideal_le_liesOver_of_le (p:=p) (q:=Q.under R) Q hle
  have hIP : I.map (algebraMap R S) ≤ P :=
    map_le_iff_le_comap.mpr (hp.2.trans (P.over_def p).le)
  exact (comap_mono (h.2 ⟨hP,hIP⟩ hPQ)).trans (P.over_def p).ge

theorem PlaneIdeal.pull [IsNoetherianRing R] [IsNoetherianRing S]
    (h : PlaneIdeal I) : PlaneIdeal (I.map (algebraMap R S)) := by
  refine ⟨flat_ideal h.bound, fun Q hm => ?_⟩
  have := hm.1.1
  have hQ : Q ∈ ((Q.under R).map (algebraMap R S)).minimalPrimes := by
    refine ⟨⟨inferInstance,map_comap_le⟩,?_⟩
    intro P hP hle
    exact hm.2 ⟨hP.1,(map_mono (map_le_iff_le_comap.mp hm.1.2)).trans hP.2⟩ hle
  have h' := minimal_quotient hQ
  have := h'.1.1
  rw [height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under R) Q,
    h.components _ (minimal_under hm), height_eq_zero_iff.mpr h', add_zero]

end Flat

variable [IsNoetherianRing R] {I : Ideal R}

omit [IsNoetherianRing R] in
lemma PlaneIdeal.height (h : PlaneIdeal I) (hi : I ≠ ⊤) : I.height = 2 := by
  obtain ⟨P,hP,hle⟩ := I.exists_le_maximal hi
  obtain ⟨Q,hQ,_⟩ := Ideal.exists_minimalPrimes_le hle
  refine le_antisymm ((height_mono hQ.1.2).trans (h.components Q hQ).le) ?_
  rw [height_eq_inf_minimalPrimes]
  exact le_iInf₂ fun Q hQ => (h.components Q hQ).ge

theorem PlaneIdeal.not_projective [IsLocalRing R] (h : PlaneIdeal I) (hi : I ≠ ⊤) :
    ¬ Module.Projective R I := by
  intro hp
  have : Module.Free R I := Module.free_of_flat_of_isLocalRing
  have : I.IsPrincipal := (Submodule.rank_le_one_iff_isPrincipal I).mp
    (I.rank_le.trans (Module.rank_self R).le)
  obtain ⟨P,hP,hle⟩ := I.exists_le_maximal hi
  obtain ⟨Q,hQ,_⟩ := Ideal.exists_minimalPrimes_le hle
  have he := height_le_one_of_isPrincipal_of_mem_minimalPrimes I Q hQ
  rw [h.components Q hQ] at he
  exact (by norm_num : ¬(2 : ℕ∞) ≤ 1) he

theorem PlaneIdeal.dimension [IsLocalRing R] (h : PlaneIdeal I) (hi : I ≠ ⊤) :
    projectiveDimension (ModuleCat.of R I) = 1 := by
  rw [← Nat.cast_one (R:=WithBot ℕ∞)]
  refine le_antisymm ((projectiveDimension_le_iff _ 1).mpr h.bound)
    ((projectiveDimension_ge_iff _ 1).mpr ?_)
  rw [← projective_iff_hasProjectiveDimensionLT_one, ← IsProjective.iff_projective]
  exact h.not_projective hi

abbrev atPoint (P : Ideal R) [P.IsPrime] (I : Ideal R) : Ideal (Localization.AtPrime P) :=
  I.map (algebraMap R (Localization.AtPrime P))

omit [IsNoetherianRing R] in
lemma proper_at (P : Ideal R) [P.IsPrime] (h : I ≤ P) : atPoint P I ≠ ⊤ := by
  apply ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact map_mono h

theorem PlaneIdeal.at_prime (h : PlaneIdeal I) (P : Ideal R) [P.IsPrime] (hi : I ≤ P) :
    (atPoint P I).height = 2 ∧
      projectiveDimension (ModuleCat.of (Localization.AtPrime P) (atPoint P I)) = 1 :=
  ⟨(h.pull (S:=Localization.AtPrime P)).height (proper_at P hi),
   (h.pull (S:=Localization.AtPrime P)).dimension (proper_at P hi)⟩

end IsoComm.V23.DepthInput
