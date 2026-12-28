import Proof.V19CovPuncRanks
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Testing closed supports on geometric fibres

The forward inclusion uses reducedness of the test ring. The opposite
inclusion is detected at a prime of the polynomial algebra by passing to
an algebraic closure of its residue field.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Function Hilb.Frame MvPolynomial
open scoped Classical
variable {k T L ι : Type} [Field k] [CommRing T] [Algebra k T] [Field L] [Algebra k L]
    {c : ι → Fin 2 → k} {I : Ideal (Plane T)}

lemma detect_radical {I J : Ideal T} (h : ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L]
    (f : T →ₐ[k] L), I ≤ RingHom.ker f.toRingHom → J ≤ RingHom.ker f.toRingHom) :
    J ≤ I.radical := by
  rw [Ideal.radical_eq_sInf]
  apply le_sInf
  rintro P ⟨hP,hpr⟩
  let F := AlgebraicClosure P.ResidueField
  let φ := ((algebraMap P.ResidueField F).comp (algebraMap T P.ResidueField))
  let : Algebra k F := (φ.comp (algebraMap k T)).toAlgebra
  let f : T →ₐ[k] F := { __ := φ, commutes' := fun _ => rfl }
  have he : RingHom.ker f.toRingHom = P := by
    ext x
    change algebraMap P.ResidueField F (algebraMap T P.ResidueField x) = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap P.ResidueField F).injective,
      ← RingHom.mem_ker,Ideal.ker_algebraMap_residueField]
  exact (h F f (hP.trans he.ge)).trans he.le

lemma detect_zero [IsReduced T] (x : T)
    (h : ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] (f : T →ₐ[k] L), f x = 0) :
    x = 0 := by
  have he : Ideal.span {x} ≤ (⊥ : Ideal T).radical :=
    detect_radical (k:=k) fun L _ _ _ f _ => Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (h L f))
  exact Ideal.isRadical_bot (he (Ideal.subset_span (Set.mem_singleton x)))

def onScalars (g : Plane T →ₐ[k] L) : T →ₐ[k] L :=
  g.comp (IsScalarTower.toAlgHom k T _)

lemma eval_from_hom (g : Plane T →ₐ[k] L) (x : Plane T) :
    eval (fun i => g (X i)) (map (onScalars g).toRingHom x) = g x := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [map_C,eval_C];rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | mul_X x i hx => rw [map_mul,map_X,map_mul,hx,eval_X,map_mul]

lemma support_detect [IsReduced T]
    (h : ∀ (L : Type) [Field L] [Algebra k L] [IsAlgClosed L] (f : T →ₐ[k] L),
      Around (extend f I) (⨅ i, atPoint L (c i))) :
    Around I (⨅ i, atPoint T (c i)) := by
  constructor
  · refine le_iInf fun i p hp => (mem_point p).mpr (detect_zero (k:=k) _ ?_)
    intro L _ _ _ f
    rw [← map_eval_point]
    exact (mem_point _).mp (Ideal.mem_iInf.mp ((h L f).1 (Ideal.mem_map_of_mem _ hp)) i)
  · apply detect_radical (k:=k)
    intro L _ _ _ g hg x hx
    let f := onScalars g
    let G := MvPolynomial.eval (fun i => g (X i))
    have hv : extend f I ≤ RingHom.ker G := by
      apply Ideal.map_le_iff_le_comap.mpr
      exact fun y hy => (eval_from_hom g y).trans (hg hy)
    have hs : (⨅ i, atPoint L (c i)) ≤ RingHom.ker G :=
      (h L f).2.trans ((RingHom.ker_isPrime G).radical_le_iff.mpr hv)
    have hy : map f.toRingHom x ∈ (⨅ i, atPoint L (c i) : Ideal (Plane L)) := by
      rw [Ideal.mem_iInf]
      intro i
      rw [← map_point f]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_iInf.mp hx i)
    exact (eval_from_hom g x).symm.trans (hs hy)

end IsoComm.V19.Hilb.Punctual
