import Proof.Clusters
import Proof.GeneratedPair
import Proof.RowBound

/-!
# Support of any remaining interpolation obstruction

If all smaller ranks interpolate, a failure is witnessed by one numerator
whose multiples by *all* pairwise coordinate differences are generated.
This uses only rank induction and maximal colon ideals. There is no
assumption on finiteness of the module of all numerators.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart

open Row Block
open scoped Row

variable {n r d : ℕ}

theorem exists_prime_multiplier {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] {N : Submodule R M} {x : M} (hx : x ∉ N) :
    ∃ f : R, f • x ∉ N ∧ (N.colon {f • x}).IsPrime := by
  let S := {J : Ideal R | ∃ f : R, f • x ∉ N ∧ J = N.colon {f • x}}
  have hs : S.Nonempty := ⟨_,1,by rwa [one_smul],rfl⟩
  obtain ⟨J,⟨f,hf,rfl⟩,hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherianRing R) S hs
  refine ⟨f,hf,?_,?_⟩
  · intro h
    have : (1 : R) ∈ N.colon {f • x} := h.symm ▸ Submodule.mem_top
    apply hf; simpa [Submodule.mem_colon_singleton] using this
  intro a b hab
  rw [or_iff_not_imp_left]
  intro ha
  rw [Submodule.mem_colon_singleton] at ha hab
  have hle : N.colon {f • x} ≤ N.colon {a • f • x} := by
    intro c hc
    rw [Submodule.mem_colon_singleton] at hc ⊢
    rw [smul_comm]
    exact N.smul_mem _ hc
  have hm : N.colon {a • f • x} ∈ S :=
    ⟨a*f,by rwa [mul_smul],by rw [mul_smul]⟩
  rwa [hle.eq_of_not_lt (hmax _ hm),Submodule.mem_colon_singleton,smul_comm,smul_smul]

def plane (c : Bool) (i : Fin n) : Coeff n := if c then first i else second i

def readPlane (r : ℕ) : PolyR n r →ₐ[ℂ] Coeff n := aeval (atZ plane)

theorem readPlane_right {D : PolyR n r} (h : Generated 0 D) :
    includeCoeff r (readPlane r D) = D := by
  have he (c : Bool) (i : Fin n) :
      includeCoeff r (readPlane r (X (axis c i))) = X (axis c i) := by
    rw [readPlane,aeval_X,atZ_axis]
    cases c <;> exact rename_X _ _
  refine h.zero_induction (motive := fun D => includeCoeff r (readPlane r D) = D) ?_ ?_ ?_ ?_
  · intro a; rw [readPlane,aeval_C]; exact rename_C _ _
  · intro A B ha hb; rw [map_add,map_add,ha,hb]
  · intro A i ha; rw [map_mul,map_mul,ha]; exact congrArg (A * ·) (he true i)
  · intro A i ha; rw [map_mul,map_mul,ha]; exact congrArg (A * ·) (he false i)

def modPlane (p : Ideal (Coeff n)) (c : Bool) (i : Fin n) :=
  Ideal.Quotient.mk p (plane c i)

lemma modPlane_apply (p : Ideal (Coeff n)) (D : PolyR n r) :
    Ideal.Quotient.mk p (readPlane r D) = aeval (atZ (modPlane p)) D := by
  let f := Ideal.Quotient.mkₐ ℂ p
  have he : f.comp (readPlane (n := n) r) = aeval (atZ (r := r) (modPlane p)) := by
    apply MvPolynomial.algHom_ext
    intro s
    rw [AlgHom.comp_apply,readPlane,aeval_X,aeval_X]
    rcases s with ⟨u,i⟩|i|i
    · exact map_zero f
    · rfl
    · rfl
  exact DFunLike.congr_fun he D

lemma onlySmall_of_ne {R : Type*} {z : Bool → Fin n → R}
    {c : Bool} {i j : Fin n} (h : z c i ≠ z c j) : OnlySmall (n-1) z := by
  intro m a ha
  have hle := Fintype.card_le_of_embedding a
  simp only [Fintype.card_fin] at hle
  by_contra! hm
  have hs : Function.Surjective a :=
    (Fintype.bijective_iff_injective_and_card a).mpr
      ⟨a.injective, by simp only [Fintype.card_fin]; omega⟩ |>.2
  obtain ⟨i,rfl⟩ := hs i
  obtain ⟨j,rfl⟩ := hs j
  exact h (ha c i j)

lemma supported_total (hn : 0 < n) (hi : ∀ m < n, Interpolation m r d)
    {Q : PolyR n r} (hw : IsWeightedHomogeneous (columnWeight n r) Q (fun _ => d))
    (hp : PairDivisible d Q) (h : ((generated n r d).colon {Q}).IsPrime)
    (c : Bool) (i j : Fin n) : Generated d ((plane c i - plane c j) • Q) := by
  let p := (generated n r d).colon {Q}
  have : p.IsPrime := h
  apply (Submodule.mem_colon_singleton (N := generated n r d) (x := Q)).mp
  change plane c i - plane c j ∈ p
  by_contra he
  have hne : modPlane p c i ≠ modPlane p c j := fun h => he (Ideal.Quotient.eq.mp h)
  obtain ⟨D,hD,hpD,hgen⟩ := local_of_small (r := r) (d := d)
    (fun m hm => hi m (by omega)) (modPlane p) (onlySmall_of_ne hne)
  apply hpD
  rw [← modPlane_apply,Ideal.Quotient.eq_zero_iff_mem]
  change readPlane r D ∈ (generated n r d).colon {Q}
  rw [Submodule.mem_colon_singleton,Row.smul_eq,readPlane_right hD,mul_comm]
  exact hgen Q hw hp

def NoSocle (n r d : ℕ) : Prop :=
  ∀ Q : PolyR n r, IsWeightedHomogeneous (columnWeight n r) Q (fun _ => d) →
    PairDivisible d Q → (∀ c (i j : Fin n), Generated d ((plane c i - plane c j) • Q)) →
    Generated d Q

theorem interpolation_step (hn : 0 < n) (hi : ∀ m < n, Interpolation m r d)
    (hs : NoSocle n r d) : Interpolation n r d := by
  intro P hw hp
  change P ∈ generated n r d
  by_contra h
  obtain ⟨f,hf,hg⟩ := exists_prime_multiplier h
  let Q := f • P
  have hw' : IsWeightedHomogeneous (columnWeight n r) Q (fun _ => d) := by
    have hz : IsWeightedHomogeneous (columnWeight n r) (includeCoeff r f) 0 := (coeff_generated f).weight
    simpa [Q,Row.smul_eq] using hz.mul hw
  have hp' : PairDivisible d Q := by
    intro i j hij g a b c u v
    unfold Q; rw [Row.smul_eq,pairPolynomial,map_mul]
    exact dvd_mul_of_dvd_right (hp i j hij g a b c u v) _
  exact hf (hs Q hw' hp' (supported_total hn hi hw' hp' hg))

theorem interpolation_iff_noSocle (r d : ℕ) :
    (∀ n, Interpolation n r d) ↔ ∀ n, 3 < n → NoSocle n r d := by
  refine ⟨fun h n _ P hw hp _ => h n P hw hp,?_⟩
  intro h n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 3 with hs|hs
    · exact interpolation_small r d n hs
    exact interpolation_step (by omega) ih (h n hs)

theorem theorem11_of_noSocle
    (h : ∀ n, 3 < n → ∀ d, NoSocle n n (d+1)) : Theorem11 := by
  apply theorem11_of_interpolation
  intro n _ d
  suffices ∀ k, Interpolation k k (d+1) from this n
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k 3 with hs|hs
    · exact interpolation_small k _ _ hs
    exact interpolation_step (by omega) (fun m hm => (ih m hm).rows k) (h k hs d)

end IsoComm.Chart
