import Proof.V19CovPuncChart
import Proof.V19DepthFamRepresent

/-!
# The constant-rank condition on the full Hilbert functor
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Hilb.Frame Hilb.Smooth Cx Coloring
open scoped Classical TensorProduct
variable {k L T ι : Type} [Field k] [CharZero k] [CommRing T] [Algebra k T]
    [Fintype ι] {m : ℕ} {c : ι → Fin 2 → k} {v : Fin m → ι} {I : Ideal (Plane T)}

lemma total_rank (hc : Function.Injective c)
    (h : profile c (multiplicities v) I) : Rank k I m := by
  intro L _ _ _ f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have := (h.1.extend_to f).1
  have ht := profile_trace hc h f (1 : Plane L)
  rw [weight_sum,map_one] at ht
  apply Nat.cast_injective (R:=L)
  change LinearMap.trace L _ (LinearMap.mul L (Plane L ⧸ extend f I) 1) = _ at ht
  have he : LinearMap.mul L (Plane L ⧸ extend f I) 1 = LinearMap.id := LinearMap.ext fun _ => one_mul _
  simpa only [he,LinearMap.trace_id,map_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using ht

omit [CharZero k] in
lemma stalk_rank (hf : Family T I) (h : Rank k I m) (p : PrimeSpectrum T) :
    Module.rankAtStalk (Plane T ⧸ I) p = m := by
  let K := AlgebraicClosure p.asIdeal.ResidueField
  let f := ((algebraMap p.asIdeal.ResidueField K).comp (algebraMap T p.asIdeal.ResidueField))
  let : Algebra T K := f.toAlgebra
  let : Algebra k K := (f.comp (algebraMap k T)).toAlgebra
  let g : T →ₐ[k] K := { __ := f, commutes' := fun _ => rfl }
  let q : PrimeSpectrum K := ⟨⊥,inferInstance⟩
  have he : q.comap (algebraMap T K) = p := by
    ext x
    change algebraMap p.asIdeal.ResidueField K (algebraMap T p.asIdeal.ResidueField x) = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap p.asIdeal.ResidueField K).injective,
      ← RingHom.mem_ker,Ideal.ker_algebraMap_residueField]
  have := hf.1
  have := hf.2
  have hr := Module.rankAtStalk_baseChange (R:=T) (M:=Plane T ⧸ I) q
  rw [he,Module.rankAtStalk_eq_finrank_of_free] at hr
  exact hr.symm.trans ((quotientLinear K I).finrank_eq.trans (h K g))

lemma profile_good {n : ℕ} (hc : Function.Injective c)
    {P : Global.Family n T} (h : profile c (multiplicities v) P.I) : P.Good m :=
  ⟨h.1.1,h.1.2,stalk_rank h.1 (total_rank hc h)⟩

end IsoComm.V19.Hilb.Punctual
