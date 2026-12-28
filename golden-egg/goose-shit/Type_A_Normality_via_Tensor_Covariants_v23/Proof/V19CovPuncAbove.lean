import Proof.V19CovPuncGlobal

/-!
# Classifying the reduced Hilbert–Chow fibre on arbitrary test algebras
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open Hilb.Frame Hilb.Smooth Cx Coloring
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {k T L ι : Type}
    [Field k] [Algebra ℂ k] [CommRing T] [Algebra k T] [Algebra ℂ T] [IsScalarTower ℂ k T]
    [Fintype ι] {c : ι → Fin 2 → k} {v : Fin m → ι}
    (F : Global.Points n m T) (u : R n m →ₐ[ℂ] k)

def above (u : R n m →ₐ[ℂ] k) (F : Global.Points n m T) : Prop :=
  ∀ r : Symmetric.B n m, cycle F r = algebraMap k T (u r.val)

def marked (u : R n m →ₐ[ℂ] k) (P : Global.Family n T) : Prop :=
  ∀ i, P.x i = algebraMap k T (u (zx m i)) ∧ P.y i = algebraMap k T (u (zy m i))

variable [Field L] [Algebra k L] [Algebra ℂ L] [IsScalarTower ℂ k L]

lemma test_push [CharZero L] [IsAlgClosed L] (hv : ∀ j, c (v j) = tuple u j)
    (g : T →ₐ[k] L) :
    (∀ r : Symmetric.B n m, g (cycle F r) = algebraMap k L (u r.val)) ↔
      (∀ i, g ((Global.classify n m T F).val.x i) = algebraMap k L (u (zx m i)) ∧
        g ((Global.classify n m T F).val.y i) = algebraMap k L (u (zy m i))) ∧
      traceTest c (multiplicities v) (extend g (Global.classify n m T F).val.I) := by
  have he := field_condition (Global.pull F (g.restrictScalars ℂ))
    ((IsScalarTower.toAlgHom ℂ k L).comp u)
  rw [cycle_pull,Global.classify_natural] at he
  refine he.trans (and_congr Iff.rfl (forall_congr' fun p => ?_))
  rw [tuple_map u hv]
  rfl

lemma mark_of_above [IsReduced T] (hv : ∀ j, c (v j) = tuple u j)
    (h : above u F) : marked u (Global.classify n m T F).val := by
  intro i
  rw [← sub_eq_zero,← sub_eq_zero (a:=(Global.classify n m T F).val.y i)]
  constructor <;> apply detect_zero (k:=k) <;> intro L _ _ _ g
  all_goals
    let : Algebra ℂ L := ((algebraMap k L).comp (algebraMap ℂ k)).toAlgebra
    have : IsScalarTower ℂ k L := .of_algebraMap_eq fun _ => rfl
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    have he := ((test_push F u hv g).mp fun r => (congrArg g (h r)).trans (g.commutes _)).1 i
    rw [map_sub,g.commutes,sub_eq_zero]
    first | exact he.1 | exact he.2

theorem above_iff [IsReduced T] (hc : Function.Injective c) (hs : Function.Surjective v)
    (hv : ∀ j, c (v j) = tuple u j) :
    above u F ↔ marked u (Global.classify n m T F).val ∧
      profile c (multiplicities v) (Global.classify n m T F).val.I := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℂ k).injective
  rw [profile_iff hc (mult_pos v hs)]
  constructor
  · intro h
    have hG := (Global.classify n m T F).property
    refine ⟨mark_of_above F u hv h,⟨hG.1,hG.2.1⟩,fun L _ _ _ g => ?_⟩
    let : Algebra ℂ L := ((algebraMap k L).comp (algebraMap ℂ k)).toAlgebra
    have : IsScalarTower ℂ k L := .of_algebraMap_eq fun _ => rfl
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    exact ((test_push F u hv g).mp fun r => (congrArg g (h r)).trans (g.commutes _)).2
  · rintro ⟨hz,_,h⟩ r
    apply sub_eq_zero.mp
    apply detect_zero (k:=k)
    intro L _ _ _ g
    let : Algebra ℂ L := ((algebraMap k L).comp (algebraMap ℂ k)).toAlgebra
    have : IsScalarTower ℂ k L := .of_algebraMap_eq fun _ => rfl
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
    rw [map_sub,g.commutes,sub_eq_zero]
    exact (test_push F u hv g).mpr
      ⟨fun i => ⟨(congrArg g (hz i).1).trans (g.commutes _),
        (congrArg g (hz i).2).trans (g.commutes _)⟩,h L g⟩ r

end IsoComm.V19.Hilb.Punctual
