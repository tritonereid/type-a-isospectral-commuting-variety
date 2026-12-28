import Proof.RowDepth

/-!
# Acyclicity with local splittings in the high degrees

The number t(P) of relevant degrees may vary monotonically with the prime.
At P the usual depth bounds through degree t(P) suffice, provided all later
terms have positive depth and the images in degrees ≥ t(P) split after
localization. The splitting hypothesis uses an explicit denominator.
-/

noncomputable section
namespace IsoComm.Acyclic

universe u
variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- An inverse on the image up to multiplication by an element outside P. -/
def SplitAt (P : Ideal R) (d : M →ₗ[R] N) : Prop :=
  ∃ c : R, c ∉ P ∧ ∃ h : N →ₗ[R] M, ∀ x : M, d (h (d x)) = c • d x

abbrev localDepth (P : Ideal R) [P.IsPrime] (M : Type u) [AddCommGroup M] [Module R M] : ℕ∞ :=
  IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P) (LocalizedModule.AtPrime P M))

lemma local_depth_retract (P : Ideal R) [P.IsPrime] (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    {c : R} (hc : c ∉ P) (h : ∀ x, g (f x) = c • x) :
    localDepth P N ≤ localDepth P M := by
  let S := Localization.AtPrime P
  have hu : IsUnit (algebraMap R S c) :=
    IsLocalization.map_units S (⟨c,hc⟩ : P.primeCompl)
  let u := hu.unit
  let f' := (↑u⁻¹ : S) • LocalizedModule.map P.primeCompl f
  let g' := LocalizedModule.map P.primeCompl g
  have he : Function.LeftInverse g' f' := by
    intro z
    induction z using LocalizedModule.induction_on with
    | _ m s =>
      unfold f' g'
      rw [LinearMap.smul_apply, map_smul, LocalizedModule.map_mk, LocalizedModule.map_mk,
        h, ← LocalizedModule.smul'_mk, ← IsScalarTower.algebraMap_smul S c]
      change (↑u⁻¹ : S) • (↑u : S) • _ = _
      rw [smul_smul, Units.inv_mul, one_smul]
  exact depth_retract _ f' g' he

lemma SplitAt.depth {P : Ideal R} [P.IsPrime] {d : M →ₗ[R] N} (h : SplitAt P d) :
    localDepth P N ≤ localDepth P (N ⧸ LinearMap.range d) := by
  obtain ⟨c,hc,s,hs⟩ := h
  let p := LinearMap.range d
  let f : N →ₗ[R] N := c • LinearMap.id - d.comp s
  have hf : p ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    change c • d x - d (s (d x)) = 0
    rw [hs, sub_self]
  apply local_depth_retract P (p.liftQ f hf) p.mkQ hc
  intro x
  obtain ⟨y,rfl⟩ := p.mkQ_surjective x
  change p.mkQ (c • y - d (s y)) = _
  have hz : p.mkQ (d (s y)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_,rfl⟩
  rw [map_sub, hz, sub_zero, map_smul]

variable {I : Ideal R} {t : Ideal R → ℕ}

/-- Standard lower bounds up to t(P), positive depth afterwards. -/
def Profile (I : Ideal R) (t : Ideal R → ℕ) (i : ℕ) (M : ModuleCat.{u} R) : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], I ≤ P →
    (((if i ≤ t P then i else 0) + 1 : ℕ) : ℕ∞) ≤ localDepth P M

lemma Profile.one {i : ℕ} {M : ModuleCat.{u} R} (h : Profile I t i M) :
    LocalBound I 0 M := by
  intro P hp hI
  exact le_trans (ENat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le _))) (h P hI)

lemma Profile.at {i : ℕ} {M : ModuleCat.{u} R} (h : Profile I t i M) (ht : Monotone t)
    (P : Ideal R) (hp : I ≤ P) (hi : i ≤ t P) :
    LocalBound P i M := by
  intro J hJ hPJ
  have hh := h J (hp.trans hPJ)
  rw [ite_eq_left (hi.trans (ht hPJ))] at hh
  exact hh

variable (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
  (d : ∀ i, K (i+1) →ₗ[R] K i)

/-- The acyclicity lemma with a variable bound for the split part. -/
theorem acyclic_split [IsNoetherianRing R] (ht : Monotone t)
    (hcomp : ∀ i, (d i).comp (d (i+1)) = 0)
    (hbd : ∃ N, ∀ i ≥ N, Subsingleton (K i))
    (hoff : ExactOff K d I) (hdepth : ∀ i, Profile I t i (ModuleCat.of R (K i)))
    (hsplit : ∀ (P : Ideal R) [P.IsPrime], I ≤ P → ∀ i ≥ t P, SplitAt P (d i)) :
    Conclusion K d I (Profile I t) := by
  let Q (i : ℕ) := ModuleCat.of R (K i ⧸ LinearMap.range (d i))
  have he : ∀ i, Profile I t (i+1) (Q (i+1)) → Function.Exact (d (i+1)) (d i) := by
    intro i ih
    refine LinearMap.exact_iff.mpr (le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (hcomp i)))
    intro x hx
    exact (localBound_criterion I).saturated 0 _ ih.one x (hoff i x hx)
  obtain ⟨N,hN⟩ := hbd
  have hz : ∀ i ≥ N, Profile I t i (Q i) := by
    intro i hi P _ hp
    have := hN i hi
    have : Subsingleton (Q i) := (Submodule.mkQ_surjective _).subsingleton
    rw [localDepth, IsLocalRing.depth_eq_top_of_subsingleton]
    exact le_top
  have hq : ∀ i, Profile I t i (Q i) := by
    intro i
    rcases le_total N i with hi | hi
    · exact hz i hi
    refine Nat.decreasingInduction (motive := fun j _ => Profile I t j (Q j)) ?_ (hz N le_rfl) hi
    intro j _ ih P _ hp
    rcases le_or_gt (t P) j with hj|hj
    · exact le_trans (hdepth j P hp) (hsplit P hp j hj).depth
    rw [ite_eq_left hj.le]
    exact (localBound_criterion P).cokernel j _ _ (he j ih) (ih.at ht P hp hj)
      ((hdepth j).at ht P hp hj.le) P le_rfl
  exact ⟨fun i => he i (hq _),
    fun i => (localBound_criterion I).saturated 0 _ (hq i).one,hq⟩

end IsoComm.Acyclic
