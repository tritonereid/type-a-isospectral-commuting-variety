import Proof.V19CxPolyZero

/-!
# The degree-zero comparison for the second transform in Lemma 3.6
-/

noncomputable section
namespace IsoComm.V19.Hilb.Incidence
open Cx
open scoped Classical

variable {n m : ℕ} {S T : Finset (Fin (count n m))} {i : Fin n}

abbrev switch (n m : ℕ) : R n m ≃+* R m n := (exchange n m).toRingEquiv

attribute [local instance] RingHomInvPair.of_ringEquiv

def exchangeIdeal (n m : ℕ) :
    unionIdeal n m ≃ₛₗ[(switch n m : R n m →+* R m n)] supportIdeal n (Finset.univ : Finset (Fin m)) where
  toFun x := ⟨exchange n m x.val,exchange_union.mpr x.property⟩
  invFun x := ⟨(exchange n m).symm x.val,
    exchange_union.mp (by rw [AlgEquiv.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext ((exchange n m).symm_apply_apply _)
  right_inv x := Subtype.ext ((exchange n m).apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (map_mul (exchange n m) r x.val)

def comparison36H0 (n m : ℕ) :
    LinearMap.ker ((polyCube n m).d 0) ≃ₛₗ[(switch n m : R n m →+* R m n)]
      LinearMap.ker ((plain n (Finset.univ : Finset (Fin m))).cube.d 1) :=
  ((polyH0 n m).symm.trans (exchangeIdeal n m)).trans (plainH0 n _)

theorem comparison36H0_apply (p : unionIdeal n m) (E : Cell (count m n) 1) :
    ((comparison36H0 n m (polyH0 n m p)).val E :
      (plain n (Finset.univ : Finset (Fin m))).part E.val).val = embed m n (exchange n m p.val) := by
  exact congrArg (fun q : unionIdeal n m => embed m n (exchange n m q.val))
    ((polyH0 n m).symm_apply_apply p)

end IsoComm.V19.Hilb.Incidence
