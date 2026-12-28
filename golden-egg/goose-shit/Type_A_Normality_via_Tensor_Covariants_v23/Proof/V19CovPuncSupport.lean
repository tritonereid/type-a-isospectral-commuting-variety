import Proof.V19CovPuncDetect
import Proof.V19CovCycleLength

/-!
# The trace test detects both the support and the multiplicities

This criterion applies to every finite projective family over a reduced
test algebra. The chosen positive weights are the local ranks of the
punctual factors.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function Hilb.Frame MvPolynomial
open scoped Classical
variable {k L T ι : Type} [Field k] [Field L] [CommRing T] [Algebra k L] [Algebra k T]
    [Fintype ι] {c : ι → Fin 2 → k} {d : ι → ℕ} {I : Ideal (Plane T)} {J : Ideal (Plane L)}

lemma support_le [CharZero L] (hc : Injective c) (hd : ∀ i, 0 < d i)
    (h : traceTest c d J) : J ≤ ⨅ i, atPoint L (c i) := by
  refine le_iInf fun i x hx => ?_
  obtain ⟨e,he,he'⟩ := separate (point_coprime L hc) i
  have he1 : MvPolynomial.eval (values L (c i)) e = 1 := by
    rw [mem_point,map_sub,map_one,sub_eq_zero] at he
    exact he.symm
  have H := (h (e*x)).symm
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_left e hx),map_zero,
    weights,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),map_mul,he1,one_mul,nsmul_eq_mul] at H
  · exact (mem_point x).mpr ((mul_eq_zero.mp H).resolve_left (Nat.cast_ne_zero.mpr (hd i).ne'))
  · intro j _ hj
    rw [map_mul,(mem_point e).mp (he' j hj),zero_mul,smul_zero]

lemma support_eq [CharZero L] [IsAlgClosed L] (hc : Injective c) (hd : ∀ i, 0 < d i)
    (hf : Family L J) (h : traceTest c d J) : Around J (⨅ i, atPoint L (c i)) := by
  have hl := support_le hc hd h
  have := hf.1
  let E := Plane L ⧸ J
  let ev : (Σ i, Fin (d i)) → E →ₐ[L] L := fun i =>
    Ideal.Quotient.liftₐ J (aeval (values L (c i.1)))
      (fun _ hx => Ideal.mem_iInf.mp (hl hx) i.1)
  have ht (y : E) : LinearMap.trace L E (LinearMap.mul L E y) = ∑ i, ev i y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine (h x).trans ?_
    rw [weights,Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => by
      change _ = ∑ _ : Fin (d i), MvPolynomial.eval (values L (c i)) x
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  refine ⟨hl,fun x hx => ?_⟩
  have hx' : Ideal.Quotient.mk J x ∈ nilradical E := by
    rw [PrimeSpectrum.nilradical_eq_iInf,Ideal.mem_iInf]
    intro P
    obtain ⟨⟨i,j⟩,rfl⟩ := Cycle.surjective ev ht P
    exact Ideal.mem_iInf.mp hx i
  obtain ⟨r,hr⟩ := mem_nilradical.mp hx'
  exact ⟨r,Ideal.Quotient.eq_zero_iff_mem.mp ((map_pow _ _ _).trans hr)⟩

def geometric (c : ι → Fin 2 → k) (d : ι → ℕ) (I : Ideal (Plane T)) : Prop :=
  Family T I ∧ ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] (f : T →ₐ[k] L),
    traceTest c d (extend f I)

theorem profile_iff [CharZero k] [IsReduced T] (hc : Injective c) (hd : ∀ i, 0 < d i) :
    profile c d I ↔ geometric c d I := by
  refine ⟨fun h => ⟨h.1,fun _ _ _ _ f => profile_trace hc h f⟩,fun h => ?_⟩
  apply profile_of_trace hc h.1 _ h.2
  apply support_detect
  intro L _ _ _ f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  exact support_eq hc hd (h.1.extend_to f) (h.2 L f)

end IsoComm.V19.Hilb.Punctual
