import Proof.V19CovPuncNatural
import Mathlib.RingTheory.Trace.Basic

/-!
# Traces of punctual blocks

A polynomial acts on each punctual factor by its value at the support
point plus a nilpotent endomorphism. Chinese remaindering therefore
expresses the trace as the weighted sum of evaluations.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function Hilb.Frame MvPolynomial
open scoped Classical
variable {k L ι : Type} [Field k] [Field L] [Algebra k L] [Fintype ι]
    {c : ι → Fin 2 → k} {J : ι → Ideal (Plane L)}

lemma trace_pi (L : Type) [Field L] {M : ι → Type} [∀ i, CommRing (M i)]
    [∀ i, Algebra L (M i)] [∀ i, Module.Finite L (M i)] (x : ∀ i, M i) :
    Algebra.trace L (∀ i, M i) x = ∑ i, Algebra.trace L (M i) (x i) := by
  let u := LinearMap.single L M
  let v (i : ι) := (LinearMap.proj i : (∀ j, M j) →ₗ[L] M i)
  let w (i : ι) := LinearMap.mul L (M i) (x i)
  have he : LinearMap.mul L (∀ i, M i) x = ∑ i, u i ∘ₗ (w i ∘ₗ v i) := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    exact (LinearMap.sum_single_apply M (x*y)).symm
  change LinearMap.trace L _ (LinearMap.mul L (∀ i, M i) x) = _
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm',LinearMap.comp_assoc]
  have hi : v i ∘ₗ u i = LinearMap.id := LinearMap.proj_comp_single_same L M i
  rw [hi,LinearMap.comp_id]
  rfl

lemma trace_block {p : Fin 2 → k} {I : Ideal (Plane L)} (h : Around I (atPoint L p))
    (x : Plane L) :
    Algebra.trace L (Plane L ⧸ I) (Ideal.Quotient.mk I x) =
      Module.finrank L (Plane L ⧸ I) • eval (values L p) x := by
  let a := eval (values L p) x
  have hn : IsNilpotent (Ideal.Quotient.mk I (x - C a)) := by
    obtain ⟨d,hd⟩ := h.2 (show x-C a ∈ atPoint L p by rw [mem_point,map_sub,eval_C,sub_self])
    exact ⟨d,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hd⟩
  have he := (Algebra.isNilpotent_trace_of_isNilpotent (R:=L) hn).eq_zero
  rw [map_sub,map_sub,sub_eq_zero] at he
  exact he.trans (Algebra.trace_algebraMap (R:=L) (S:=Plane L ⧸ I) a)

lemma trace_blocks (hc : Injective c) (h : ∀ i, Around (J i) (atPoint L (c i)))
    (hf : ∀ i, Family L (J i)) (x : Plane L) :
    Algebra.trace L (Plane L ⧸ (⨅ i, J i : Ideal (Plane L))) (Ideal.Quotient.mk _ x) =
      ∑ i, Module.finrank L (Plane L ⧸ J i) • eval (values L (c i)) x := by
  have hm (i : ι) : Module.Finite L (Plane L ⧸ J i) := (hf i).1
  let e := crt L (around_coprime (point_coprime L hc) h)
  rw [← Algebra.trace_eq_of_algEquiv e, trace_pi]
  exact Finset.sum_congr rfl fun i _ => trace_block (h i) x

end IsoComm.V19.Hilb.Punctual
