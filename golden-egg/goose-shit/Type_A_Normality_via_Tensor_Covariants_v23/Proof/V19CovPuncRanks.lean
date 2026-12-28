import Proof.V19CovPuncTrace

/-!
# Detecting the ranks of the components by geometric traces
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function Hilb.Frame MvPolynomial
open scoped Classical

variable {k L T ι : Type} [Field k] [Field L] [CommRing T] [Algebra k L] [Algebra k T]
    [Fintype ι] {c : ι → Fin 2 → k} {d : ι → ℕ} {I : Ideal (Plane T)}

def weights (L : Type) [Field L] [Algebra k L] (c : ι → Fin 2 → k)
    (d : ι → ℕ) (x : Plane L) : L :=
  ∑ i, d i • eval (values L (c i)) x

lemma weights_injective [CharZero L] (hc : Injective c) : Injective (weights L c) := by
  intro r s h
  funext i
  obtain ⟨e,he,he'⟩ := separate (point_coprime L hc) i
  have he1 : eval (values L (c i)) e = 1 := by
    rw [mem_point,map_sub,map_one,sub_eq_zero] at he
    exact he.symm
  have he2 (j : ι) (_ : j ∈ Finset.univ) (hji : j ≠ i) :
      eval (values L (c j)) e = 0 := he' j hji
  have he3 (t : ι → ℕ) : weights L c t e = (t i : L) := by
    rw [weights,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),he1,nsmul_eq_mul,mul_one]
    exact fun j hj hji => by rw [he2 j hj hji,smul_zero]
  exact Nat.cast_injective (R:=L) ((he3 r).symm.trans ((congrFun h e).trans (he3 s)))

def traceTest (c : ι → Fin 2 → k) (d : ι → ℕ) (J : Ideal (Plane L)) : Prop :=
  ∀ x, Algebra.trace L (Plane L ⧸ J) (Ideal.Quotient.mk J x) = weights L c d x

lemma fibre_trace (hc : Injective c) (hf : Family T I)
    (h : Around I (⨅ i, atPoint T (c i))) (f : T →ₐ[k] L) :
    traceTest c (fun i => Module.finrank L (Plane L ⧸ extend f (piece I (atPoint T (c i)))))
      (extend f I) := by
  let J := fun i => piece I (atPoint T (c i))
  have hJ (i : ι) : Around (J i) (atPoint T (c i)) := piece_around (point_coprime T hc) h i
  have hw : Pairwise (IsCoprime on J) := around_coprime (point_coprime T hc) hJ
  have he : (⨅ i, J i) = I := assemble h.2
  have hF (i : ι) : Family T (J i) := (family_iff T hw).mp (he.symm ▸ hf) i
  have he' : extend f I = ⨅ i, extend f (J i) := by rw [← extend_inter f hw,he]
  rw [he']
  exact trace_blocks hc (fun i => Around.extend_to f (hJ i)) (fun i => (hF i).extend_to f)

lemma profile_trace (hc : Injective c) (h : profile c d I) (f : T →ₐ[k] L) [IsAlgClosed L] :
    traceTest c d (extend f I) := by
  have ht := fibre_trace hc h.1 h.2.1 f
  have he : (fun i => Module.finrank L (Plane L ⧸ extend f (piece I (atPoint T (c i))))) = d :=
    funext fun i => h.2.2 i L f
  exact he ▸ ht

lemma profile_of_trace [CharZero k] (hc : Injective c) (hf : Family T I)
    (h : Around I (⨅ i, atPoint T (c i)))
    (ht : ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] (f : T →ₐ[k] L),
      traceTest c d (extend f I)) : profile c d I := by
  refine ⟨hf,h,fun i L _ _ _ f => ?_⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have he := weights_injective (L:=L) hc
    (funext fun x => ((fibre_trace hc hf h f) x).symm.trans (ht L f x))
  exact congrFun he i

end IsoComm.V19.Hilb.Punctual
