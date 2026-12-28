import Proof.V19CovPuncInter
import Proof.V19CxFramePlane

/-!
# Constant sections of the affine plane over arbitrary test rings
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open MvPolynomial Function Hilb.Frame
open scoped Classical
variable {k T B ι : Type*} [Field k] [CommRing T] [CommRing B] [Algebra k T] [Algebra k B]

def values (T : Type*) [CommRing T] [Algebra k T] (p : Fin 2 → k) : Fin 2 → T :=
  algebraMap k T ∘ p

def atPoint (T : Type*) [CommRing T] [Algebra k T] (p : Fin 2 → k) : Ideal (Plane T) :=
  RingHom.ker (eval (values T p))

lemma mem_point {p : Fin 2 → k} (x : Plane T) :
    x ∈ atPoint T p ↔ eval (values T p) x = 0 := Iff.rfl

lemma shift (M : Ideal (Plane T)) (z : Fin 2 → T) (h : ∀ i, X i - C (z i) ∈ M) (x : Plane T) :
    x - C (eval z x) ∈ M := by
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  induction x using MvPolynomial.induction_on with
  | C c => rw [eval_C]
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add,map_add]
  | mul_X x i hx =>
    have hi := Ideal.Quotient.eq_zero_iff_mem.mpr (h i)
    rw [map_sub,sub_eq_zero] at hi
    rw [map_mul,hx,hi,map_mul,eval_X,map_mul,map_mul]

lemma map_eval_point (f : T →ₐ[k] B) (p : Fin 2 → k) (x : Plane T) :
    eval (values B p) (MvPolynomial.map f.toRingHom x) = f (eval (values T p) x) := by
  have he : f.toRingHom ∘ values T p = values B p := funext fun _ => f.commutes _
  exact (he ▸ MvPolynomial.map_eval f.toRingHom (values T p) x).symm

lemma map_point (f : T →ₐ[k] B) (p : Fin 2 → k) :
    (atPoint T p).map (MvPolynomial.map f.toRingHom) = atPoint B p := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro x hx
    rw [Ideal.mem_comap,mem_point,map_eval_point,(mem_point x).mp hx,map_zero]
  · intro x hx
    have hh (i : Fin 2) :
        X i - C (values B p i) ∈ (atPoint T p).map (MvPolynomial.map f.toRingHom) := by
      have h : X i - C (values T p i) ∈ atPoint T p := by
        rw [mem_point,map_sub,eval_X,eval_C,sub_self]
      have hm := Ideal.mem_map_of_mem (MvPolynomial.map f.toRingHom) h
      rw [map_sub,map_X,map_C,show f.toRingHom (values T p i) = values B p i from f.commutes _] at hm
      exact hm
    have he := shift _ (values B p) hh x
    rwa [(mem_point x).mp hx,map_zero,sub_zero] at he

lemma point_coprime (T : Type*) [CommRing T] [Algebra k T]
    {c : ι → Fin 2 → k} (hc : Injective c) :
    Pairwise (IsCoprime on fun i => atPoint T (c i)) := by
  intro i j hij
  obtain ⟨s,hs⟩ := Function.ne_iff.mp (hc.ne hij)
  have hu : IsUnit (C (values T (c j) s - values T (c i) s) : Plane T) := by
    rw [values,values,Function.comp_apply,Function.comp_apply,← map_sub]
    exact ((sub_ne_zero.mpr hs.symm).isUnit.map (algebraMap k T)).map C
  change IsCoprime (atPoint T (c i)) (atPoint T (c j))
  apply Ideal.isCoprime_iff_sup_eq.mpr
  refine Ideal.eq_top_of_isUnit_mem _ ?_ hu
  rw [map_sub,show C (values T (c j) s) - C (values T (c i) s) =
    X s - C (values T (c i) s) + (C (values T (c j) s) - X s) by ring]
  exact Submodule.mem_sup.mpr ⟨X s - C (values T (c i) s),by rw [mem_point,map_sub,eval_X,eval_C,sub_self],
    C (values T (c j) s) - X s,by rw [mem_point,map_sub,eval_X,eval_C,sub_self],rfl⟩

end IsoComm.V19.Hilb.Punctual
