import Proof.V23McKayCubeEdge

/-!
# Changing coefficients and charts in the nonaugmented Čech complex

Only the additive structure and the restriction to nonempty faces are
needed to compare the signed differentials.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open CategoryTheory Cx
open scoped Classical
set_option maxHeartbeats 350000

variable {t : ℕ} {R S : Type} [CommRing R] [CommRing S]

structure OnFaces (C : Cube R t) (D : Cube S t) where
  read : ∀ (i : Finset (Fin t)), i.Nonempty → C.obj i ≃+ D.obj i
  natural : ∀ {i j : Finset (Fin t)} (hi : i.Nonempty) (h : i ⊆ j) (x : C.obj i),
    read j (hi.mono h) (C.map h x) = D.map h (read i hi x)

namespace OnFaces
variable {C : Cube R t} {D : Cube S t} (e : OnFaces C D)

lemma cell_nonempty {d : ℕ} (i : Cell t (d+1)) : i.val.Nonempty :=
  Finset.card_pos.mp (i.property.symm ▸ Nat.succ_pos d)

def term (d : ℕ) : C.Term (d+1) ≃+ D.Term (d+1) where
  toFun x i := e.read i.val (cell_nonempty i) (x i)
  invFun x i := (e.read i.val (cell_nonempty i)).symm (x i)
  left_inv _ := funext fun _ => AddEquiv.symm_apply_apply _ _
  right_inv _ := funext fun _ => AddEquiv.apply_symm_apply _ _
  map_add' x y := funext fun i => map_add _ (x i) (y i)

lemma signs {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M ≃+ N) (d : ℕ) (x : M) : f ((-1:R)^d • x) = (-1:S)^d • f x := by
  induction d with
  | zero => rw [pow_zero,pow_zero,one_smul,one_smul]
  | succ d ih => rw [pow_succ',pow_succ',mul_smul,mul_smul,neg_one_smul,neg_one_smul,map_neg,ih]

theorem term_d (d : ℕ) (x : C.Term (d+1)) :
    e.term (d+1) (C.d (d+1) x) = D.d (d+1) (e.term d x) := by
  funext i
  change e.read i.val (cell_nonempty i) (C.d (d+1) x i) = _
  rw [C.d_apply,D.d_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sign,sign,signs (R:=R) (S:=S)]
  exact congrArg (_ • ·) (e.natural (cell_nonempty (without i j))
    (without_subset i j) (x (without i j)))

include e in
theorem transfer (h : ∀ (d : ℕ) (x : D.Term (d+2)), D.d (d+2) x = 0 → ∃ y, D.d (d+1) y = x)
    (d : ℕ) (x : C.Term (d+2)) (hx : C.d (d+2) x = 0) : ∃ y, C.d (d+1) y = x := by
  have h' : D.d (d+2) (e.term (d+1) x) = 0 := by rw [← e.term_d,hx,map_zero]
  obtain ⟨y,hy⟩ := h d _ h'
  obtain ⟨z,rfl⟩ := (e.term d).surjective y
  exact ⟨z,(e.term (d+1)).injective ((e.term_d d z).trans hy)⟩

end OnFaces
end IsoComm.V19.Hilb.Geometric
