import Proof.V19CxStalk

/-!
# Lemma 4.4 on arbitrary prime stalks

At the highest possible degree there is at most one nonzero face.
A single edge surjects onto this face, including its orientation.
The subquotient assertion is the trace-detection theorem.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open scoped Classical

variable {a : ℕ}

lemma without_injective (E : Cell m (a+1)) : Function.Injective (without E) := by
  intro k l h
  exact Subtype.ext ((Finset.erase_inj _ k.property).mp (congrArg Subtype.val h))

def edgeLift (E : Cell m (a+1)) (k : ↥E.val) (F : Raw n m) : term n m a :=
  fun D => if D = without E k then sign (TestPoly n m) E.val k.val • pack n D.val F else 0

lemma d_edgeLift (E : Cell m (a+1)) (k : ↥E.val) (F : Raw n m) :
    (covCube n m).d a (edgeLift E k F) E = pack n E.val F := by
  rw [Cube.d_apply]
  rw [Finset.sum_eq_single k]
  · have hv : edgeLift E k F (without E k) =
        sign (TestPoly n m) E.val k.val • pack n (without E k).val F :=
      ite_eq_left rfl
    rw [hv]
    change sign (TestPoly n m) E.val k.val • faceMap n (without_subset E k)
      (sign (TestPoly n m) E.val k.val • pack n (without E k).val F) = pack n E.val F
    rw [map_smul,smul_smul,sign_square,one_smul,faceMap_pack]
  · intro j _ hne
    have hv : edgeLift E k F (without E j) = 0 :=
      ite_eq_right (fun e => hne (without_injective E e))
    rw [hv,map_zero,smul_zero]
  · simp

lemma coface_surjective (E : Cell m (a+1)) (x : Face n E.val) :
    ∃ y : term n m a, (covCube n m).d a y E = x := by
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < E.val.card by rw [E.property]; omega)
  obtain ⟨F,rfl⟩ := pack_surjective n E.val x
  exact ⟨edgeLift E ⟨k,hk⟩ F,d_edgeLift E ⟨k,hk⟩ F⟩

variable (P : Ideal (TestPoly n m)) [P.IsPrime]

theorem stalk_surj (a : ℕ) (h : (PrimeStratum P).hits.card ≤ a+1) :
    Function.Surjective ((covCube n m).delta P.primeCompl a) := by
  intro x
  rcases h.eq_or_lt with e|h
  · let E : Cell m (a+1) := ⟨(PrimeStratum P).hits,e⟩
    induction x using LocalizedModule.induction_on with
    | _ x s =>
      obtain ⟨y,hy⟩ := coface_surjective (n := n) E (x E)
      refine ⟨LocalizedModule.mk y s, ?_⟩
      rw [LocalizedModule.map_mk]
      apply stalk_eq_of_eq
      intro J hJ
      have ee : J = E := Subtype.ext
        (Finset.eq_of_subset_of_card_le hJ (by rw [e,J.property]))
      subst J
      exact hy
  · exact ⟨0,(stalk_zero P h).elim _ _⟩

theorem stalk_exact (a : ℕ) (h : (PrimeStratum P).hits.card ≤ a+1) :
    Function.Exact ((covCube n m).delta P.primeCompl a)
      ((covCube n m).delta P.primeCompl (a+1)) := by
  intro x
  constructor
  · exact fun _ => stalk_surj P a h x
  · rintro ⟨y,rfl⟩
    exact Cube.delta_delta _ _ _ _

theorem lemma44 (a : ℕ) (ha : (PrimeStratum P).rank = a+1) :
    (∀ d : ℕ, (PrimeStratum P).rank < d → Subsingleton (stalkTerm P d)) ∧
    Function.Exact ((covCube n m).delta P.primeCompl a)
      ((covCube n m).delta P.primeCompl (a+1)) ∧
    Detects P (stalkS P (a+1)) (stalkQ P (a+1)) := by
  refine ⟨fun _ h => stalk_zero P (lt_of_le_of_lt (PrimeStratum P).hits_le h),
    stalk_exact P a (ha ▸ (PrimeStratum P).hits_le),?_⟩
  rw [← ha]
  exact stalk_detects P

end IsoComm.V19.Cx
