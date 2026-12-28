import Proof.AcyclicSplit

/-!
# Depth from a projected exact complex

Consider a chain endomorphism e satisfying e² = c e. At a prime away
from c, depth can be propagated along the projected terms. It suffices
that the endomorphism be scalar on the zeroth cokernel and kill the
boundaries at the chosen top term.
-/

noncomputable section
namespace IsoComm.Acyclic

universe u

variable {R : Type u} [CommRing R] {M N T : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T]

lemma exact_at_prime (p : Ideal R) [p.IsPrime] {c : R} (hc : c ∉ p)
    (f : M →ₗ[R] N) (g : N →ₗ[R] T) (hz : ∀ x, g (f x) = 0)
    (he : ∀ y, g y = 0 → c • y ∈ LinearMap.range f) :
    Function.Exact (LocalizedModule.map p.primeCompl f) (LocalizedModule.map p.primeCompl g) := by
  intro y
  constructor
  · intro h
    induction y using LocalizedModule.induction_on with
    | _ y s =>
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : p.primeCompl),
        LocalizedModule.mk_eq] at h
      obtain ⟨u,hu⟩ := h
      rw [one_smul,smul_zero,smul_zero] at hu
      obtain ⟨x,hx⟩ := he ((u : R) • y) (by rw [map_smul]; exact hu)
      refine ⟨LocalizedModule.mk x ((⟨c,hc⟩ : p.primeCompl)*u*s), ?_⟩
      rw [LocalizedModule.map_mk, hx, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul,Submonoid.smul_def,mul_smul]
      rw [smul_comm (s : R) c,smul_comm (s : R) (u : R)]
  · rintro ⟨x,rfl⟩
    induction x using LocalizedModule.induction_on with
    | _ x s =>
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hz, LocalizedModule.zero_mk]

lemma step_at_prime (p : Ideal R) [p.IsPrime] {c : R} (hc : c ∉ p)
    (f : M →ₗ[R] N) (g : N →ₗ[R] T) (hz : ∀ x, g (f x) = 0)
    (he : ∀ y, g y = 0 → c • y ∈ LinearMap.range f)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (i : ℕ) (hM : ((i+2 : ℕ) : ℕ∞) ≤ localDepth p M)
    (hN : ((i+1 : ℕ) : ℕ∞) ≤ localDepth p N) :
    ((i+1 : ℕ) : ℕ∞) ≤ localDepth p T :=
  depth_step _ i _ _ (exact_at_prime p hc f g hz he)
    (LocalizedModule.map_injective p.primeCompl f hf)
    (LocalizedModule.map_surjective p.primeCompl g hg) hM hN

variable (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
  (d : ∀ i, K (i+1) →ₗ[R] K i)

/-- A chain projector after clearing a common denominator. -/
structure Projection (c : R) where
  e : ∀ i, Module.End R (K i)
  commute : ∀ i x, d i (e (i+1) x) = e i (d i x)
  square : ∀ i x, e i (e i x) = c • e i x

namespace Projection

variable {K d} {c : R} (E : Projection K d c)

abbrev term (i : ℕ) := ↥(LinearMap.range (E.e i))

def q (i : ℕ) : E.term i →ₗ[R] (K i ⧸ LinearMap.range (d i)) :=
  (LinearMap.range (d i)).mkQ.comp (LinearMap.range (E.e i)).subtype

abbrev image (i : ℕ) := ↥(LinearMap.range (E.q i))

lemma term_bound (p : Ideal R) [p.IsPrime] (hc : c ∉ p) (i : ℕ) :
    localDepth p (K i) ≤ localDepth p (E.term i) := by
  apply local_depth_retract p (LinearMap.range (E.e i)).subtype (E.e i).rangeRestrict hc
  rintro ⟨_,x,rfl⟩
  exact Subtype.ext (E.square i x)

lemma top_bound (p : Ideal R) [p.IsPrime] (hc : c ∉ p) (t : ℕ)
    (hz : ∀ x, E.e t (d t x) = 0) :
    localDepth p (E.term t) ≤ localDepth p (E.image t) := by
  let f := (E.e t).rangeRestrict
  have hf : LinearMap.range (d t) ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    exact Subtype.ext (hz x)
  let j := ((LinearMap.range (d t)).liftQ f hf).comp (LinearMap.range (E.q t)).subtype
  apply local_depth_retract p j (E.q t).rangeRestrict hc
  rintro ⟨_,⟨_,x,rfl⟩,rfl⟩
  apply Subtype.ext
  change (LinearMap.range (d t)).mkQ (E.e t (E.e t x)) =
    c • (LinearMap.range (d t)).mkQ (E.e t x)
  rw [E.square,map_smul]

lemma base_bound (p : Ideal R) [p.IsPrime] (hc : c ∉ p)
    (h0 : ∀ x, E.e 0 x - c • x ∈ LinearMap.range (d 0)) :
    localDepth p (E.image 0) ≤ localDepth p (K 0 ⧸ LinearMap.range (d 0)) := by
  let N := LinearMap.range (d 0)
  let f := (E.q 0).rangeRestrict.comp (E.e 0).rangeRestrict
  have he (x : K 0) : (f x).val = c • N.mkQ x := by
    change N.mkQ (E.e 0 x) = _
    rw [← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact h0 x
  have hf : N ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [he,show N.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,smul_zero]
    rfl
  apply local_depth_retract p (N.liftQ f hf) (LinearMap.range (E.q 0)).subtype hc
  intro y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  exact he x


lemma image_step (p : Ideal R) [p.IsPrime] (hc : c ∉ p)
    (i : ℕ) (hex : Function.Exact (d (i+1)) (d i))
    (hh : ((i+3 : ℕ) : ℕ∞) ≤ localDepth p (E.image (i+1)))
    (hK : ((i+2 : ℕ) : ℕ∞) ≤ localDepth p (E.term i)) :
    ((i+2 : ℕ) : ℕ∞) ≤ localDepth p (E.image i) := by
  let j := (LinearMap.range (d (i+1))).liftQ (d i) hex.linearMap_ker_eq.ge
  have hj : Function.Injective j := LinearMap.ker_eq_bot.mp
    (Submodule.ker_liftQ_eq_bot _ (d i) _ hex.linearMap_ker_eq.le)
  have hmem : ∀ z : E.image (i+1), j z.val ∈ LinearMap.range (E.e i) := by
    rintro ⟨_,⟨_,x,rfl⟩,rfl⟩
    exact ⟨d i x, (E.commute i x).symm⟩
  let f : E.image (i+1) →ₗ[R] E.term i :=
    (j.comp (LinearMap.range (E.q (i+1))).subtype).codRestrict _ hmem
  let g := (E.q i).rangeRestrict
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (hj (congrArg Subtype.val e))
  apply step_at_prime p hc f g _ _ hf (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩) (i+1) hh hK
  · rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero _).mpr (show d i x.val ∈ LinearMap.range (d i)
      from ⟨_,rfl⟩)
  · rintro ⟨_,x,rfl⟩ hz
    have he : (LinearMap.range (d i)).mkQ (E.e i x) = 0 := congrArg Subtype.val hz
    obtain ⟨y,hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp he
    refine ⟨(E.q (i+1)).rangeRestrict ((E.e (i+1)).rangeRestrict y), Subtype.ext ?_⟩
    change d i (E.e (i+1) y) = c • E.e i x
    rw [E.commute,hy,E.square]

/-- A complex can be shortened by a projection just at the prime where
a stronger depth bound on the zeroth homology is requested. -/
theorem depth_two (p : Ideal R) [p.IsPrime] (hc : c ∉ p) (t : ℕ)
    (he : ∀ i, Function.Exact (d (i+1)) (d i))
    (h0 : ∀ x, E.e 0 x - c • x ∈ LinearMap.range (d 0))
    (hz : ∀ x, E.e t (d t x) = 0)
    (hl : ∀ i < t, ((i+2 : ℕ) : ℕ∞) ≤ localDepth p (K i))
    (ht : ((t+2 : ℕ) : ℕ∞) ≤ localDepth p (E.term t)) :
    2 ≤ localDepth p (K 0 ⧸ LinearMap.range (d 0)) := by
  have h (i : ℕ) (hi : i ≤ t) : ((i+2 : ℕ) : ℕ∞) ≤ localDepth p (E.image i) := by
    refine Nat.decreasingInduction
      (motive := fun j _ => ((j+2 : ℕ) : ℕ∞) ≤ localDepth p (E.image j)) ?_
      (ht.trans (E.top_bound p hc t hz)) hi
    intro j hj ih
    exact E.image_step p hc j (he j) ih ((hl j hj).trans (E.term_bound p hc j))
  simpa using (h 0 (Nat.zero_le _)).trans (E.base_bound p hc h0)

end Projection
end IsoComm.Acyclic
