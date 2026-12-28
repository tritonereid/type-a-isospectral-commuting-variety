import Proof.V19CxTrace

/-!
# Trace detection for stable subquotients over a local ring

A subquotient is specified by two submodules N < M of V. We prove
the stronger assertion that a nonzero fixed class has a fixed lift
in M. In fact N needs only be stable under the commuting polynomials.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

variable {P : Ideal (TestPoly n m)} [P.IsPrime] {c : Labels n m}

abbrev Loc (P : Ideal (TestPoly n m)) [P.IsPrime] := Localization.AtPrime P

variable {V : Type} [AddCommGroup V] [Module (Loc P) V]

def Stable (P : Ideal (TestPoly n m)) [P.IsPrime] {V : Type} [AddCommGroup V]
    [Module (Loc P) V] (s : Orderings m → Module.End (Loc P) V)
    (q : TestPoly n m → Module.End (Loc P) V) (M : Submodule (Loc P) V) : Prop :=
  (∀ τ x, x ∈ M → s τ x ∈ M) ∧ (∀ H x, x ∈ M → q H x ∈ M)

def Detects (P : Ideal (TestPoly n m)) [P.IsPrime] {V : Type} [AddCommGroup V]
    [Module (Loc P) V] (s : Orderings m → Module.End (Loc P) V)
    (q : TestPoly n m → Module.End (Loc P) V) : Prop :=
  ∀ M N : Submodule (Loc P) V, N < M → Stable P s q M → Stable P s q N →
    ∃ x : V, x ∈ M ∧ x ∉ N ∧ ∀ τ, s τ x = x

lemma detects_of_subsingleton (P : Ideal (TestPoly n m)) [P.IsPrime]
    {V : Type} [AddCommGroup V] [Module (Loc P) V] [Subsingleton V]
    (s : Orderings m → Module.End (Loc P) V) (q : TestPoly n m → Module.End (Loc P) V) :
    Detects P s q := by
  intro M N h _ _
  exact (h.not_ge (fun x _ => (Subsingleton.elim (0 : V) x) ▸ N.zero_mem)).elim

variable [Module (TestPoly n m) V] [IsScalarTower (TestPoly n m) (Loc P) V]

lemma sat_mem {M : Submodule (Loc P) V} {x : V} {d : TestPoly n m} (hd : d ∉ P)
    (hx : d • x ∈ M) : x ∈ M := by
  have hu : IsUnit (algebraMap (TestPoly n m) (Loc P) d) :=
    IsLocalization.map_units (Loc P) (⟨d,hd⟩ : P.primeCompl)
  rw [← IsScalarTower.algebraMap_smul (Loc P)] at hx
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at hx
  simpa [smul_smul] using M.smul_mem (↑(u⁻¹) : Loc P) hx

variable {s : Orderings m → Module.End (Loc P) V}
  {q : TestPoly n m → Module.End (Loc P) V}

structure StalkTable (P : Ideal (TestPoly n m)) [P.IsPrime] (c : Labels n m)
    {V : Type} [AddCommGroup V] [Module (Loc P) V]
    [Module (TestPoly n m) V] (s : Orderings m → Module.End (Loc P) V)
    (q : TestPoly n m → Module.End (Loc P) V) where
  f : Raw n m →ₗ[TestPoly n m] V
  denominators : ∀ x : V, ∃ F : Raw n m, ∃ d : TestPoly n m, d ∉ P ∧ f F = d • x
  eq : ∀ F G, (∀ t, entry c t F = entry c t G) → f F = f G
  perm : ∀ τ F, f (rawS n τ F) = s τ (f F)
  poly : ∀ H F, f (rawQ H F) = q H (f F)

namespace StalkTable
variable (L : StalkTable P c s q)

def pullback (M : Submodule (Loc P) V) : Submodule (TestPoly n m) (Raw n m) :=
  (M.restrictScalars (TestPoly n m)).comap L.f

lemma mem_pullback (M : Submodule (Loc P) V) (F : Raw n m) :
    F ∈ L.pullback M ↔ L.f F ∈ M := Iff.rfl

lemma closed {M : Submodule (Loc P) V} (h : Stable P s q M) : Closed P c (L.pullback M) where
  polynomial H F hF := (L.mem_pullback _ _).mpr (by rw [L.poly]; exact h.2 H _ hF)
  saturated d hd F hF := by
    rw [mem_pullback,map_smul] at hF
    exact sat_mem hd hF
  congr F G he hF := by rw [mem_pullback,← L.eq _ _ he]; exact hF

lemma pullback_le {M N : Submodule (Loc P) V} (h : L.pullback M ≤ L.pullback N) : M ≤ N := by
  intro x hx
  obtain ⟨F,d,hd,e⟩ := L.denominators x
  have hM : F ∈ L.pullback M := by
    rw [mem_pullback,e]
    exact (M.restrictScalars (TestPoly n m)).smul_mem d hx
  have hN := h hM
  rw [mem_pullback,e] at hN
  exact sat_mem hd hN

include L in
theorem detects (hsep : Separated P c) : Detects P s q := by
  intro M N hNM hM hN
  by_contra! h
  refine hNM.not_ge (L.pullback_le (le_of_traces hsep (L.closed hM) (L.closed hN) ?_))
  intro F hF
  have ha : L.f (traceS F) ∈ M := by
    rw [traceS,map_sum]
    refine M.sum_mem fun τ _ => ?_
    rw [L.perm]
    exact hM.1 τ _ hF
  rw [mem_pullback]
  by_contra hn
  obtain ⟨τ,hτ⟩ := h _ ha hn
  exact hτ (by rw [← L.perm,rawS_traceS])

end StalkTable

end IsoComm.V19.Cx
