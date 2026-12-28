import Proof.V19CxTotal

/-!
# The alternating differential squares to zero

Index double deletions by ordered pairs of distinct elements of a
cell. Interchanging them preserves the composite face map and reverses
the tensor-product sign.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

variable {R : Type} [CommRing R] {a : ℕ}

lemma sign_erase_lt (R : Type) [CommRing R] {k l : Fin m} (hk : k ∈ E) (h : k < l) :
    sign R E l = - sign R (E.erase k) l := by
  unfold sign
  rw [Finset.filter_erase,
    ← Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hk,h⟩),
    pow_succ, mul_neg, mul_one]

lemma sign_erase_gt (R : Type) [CommRing R] {k l : Fin m} (h : k < l) :
    sign R (E.erase l) k = sign R E k := by
  unfold sign
  rw [Finset.filter_erase,Finset.erase_eq_of_notMem (by simp [not_lt_of_ge h.le])]

lemma sign_pair (R : Type) [CommRing R] {k l : Fin m} (hk : k ∈ E) (hl : l ∈ E) (h : k ≠ l) :
    sign R E k * sign R (E.erase k) l + sign R E l * sign R (E.erase l) k = 0 := by
  rcases lt_or_gt_of_ne h with e|e
  · rw [sign_erase_lt R hk e, sign_erase_gt R e, neg_mul, mul_comm, add_neg_cancel]
  · rw [sign_erase_lt R hl e, sign_erase_gt R e, neg_mul, mul_comm, neg_add_cancel]

namespace Cube

abbrev Cuts (E : Cell m (a+1+1)) := Σ k : ↥E.val, ↥(without E k).val

def reverseCuts (E : Cell m (a+1+1)) (p : Cuts E) : Cuts E :=
  let hl := Finset.mem_erase.mp p.2.property
  ⟨⟨p.2.val, hl.2⟩, ⟨p.1.val, Finset.mem_erase.mpr ⟨Ne.symm hl.1,p.1.property⟩⟩⟩

lemma reverseCuts_ne (E : Cell m (a+1+1)) (p : Cuts E) : reverseCuts E p ≠ p := by
  intro he
  exact (Finset.mem_erase.mp p.2.property).1 (congrArg (fun q : Cuts E => q.1.val) he)

lemma reverseCuts_reverse (E : Cell m (a+1+1)) (p : Cuts E) :
    reverseCuts E (reverseCuts E p) = p := rfl

def remainder (E : Cell m (a+1+1)) (p : Cuts E) : Cell m a :=
  without (without E p.1) p.2

lemma remainder_subset (E : Cell m (a+1+1)) (p : Cuts E) :
    (remainder E p).val ⊆ E.val :=
  Finset.Subset.trans (without_subset _ p.2) (without_subset E p.1)

lemma remainder_reverse (E : Cell m (a+1+1)) (p : Cuts E) :
    remainder E (reverseCuts E p) = remainder E p :=
  Subtype.ext Finset.erase_right_comm

variable (X : Cube R m)

lemma map_congr (x : X.Term a) {E : Finset (Fin m)} {U V : Cell m a}
    (hu : U.val ⊆ E) (hv : V.val ⊆ E) (e : U = V) :
    X.map hu (x U) = X.map hv (x V) := by subst V; rfl

def pairValue (x : X.Term a) (E : Cell m (a+1+1)) (p : Cuts E) : X.obj E.val :=
  (sign R E.val p.1.val * sign R (E.val.erase p.1.val) p.2.val) •
    X.map (remainder_subset E p) (x (remainder E p))

lemma pairValue_reverse (x : X.Term a) (E : Cell m (a+1+1)) (p : Cuts E) :
    X.pairValue x E p + X.pairValue x E (reverseCuts E p) = 0 := by
  unfold pairValue
  rw [X.map_congr x _ (remainder_subset E p) (remainder_reverse E p), ← add_smul]
  have hl := Finset.mem_erase.mp p.2.property
  rw [show sign R E.val p.1.val * sign R (E.val.erase p.1.val) p.2.val +
      sign R E.val (reverseCuts E p).1.val *
        sign R (E.val.erase (reverseCuts E p).1.val) (reverseCuts E p).2.val = 0 from
    sign_pair R p.1.property hl.2 hl.1.symm,zero_smul]

theorem d_d (a : ℕ) (x : X.Term a) : X.d (a+1) (X.d a x) = 0 := by
  funext E
  have h : ∑ p : Cuts E, X.pairValue x E p = 0 :=
    Finset.sum_ninvolution (reverseCuts E) (X.pairValue_reverse x E)
      (fun p _ => reverseCuts_ne E p) (fun _ => Finset.mem_univ _) (reverseCuts_reverse E)
  rw [Fintype.sum_sigma] at h
  simp only [d_apply,map_sum,map_smul,Finset.smul_sum,smul_smul,X.trans]
  exact h

end Cube

end IsoComm.V19.Cx
