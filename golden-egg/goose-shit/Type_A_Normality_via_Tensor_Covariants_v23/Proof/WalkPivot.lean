import Proof.WalkMoment
import Proof.WalkSeparator
import Proof.StairOrder

/-!
# A necessary divisibility at the leading polarized monomial

All lower coefficients vanish from the chosen moment. The remaining
coefficient is multiplied by a nonzero scalar. Its order of vanishing
on the pair diagonal is therefore at least the crossing count.
-/

noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n m d : ℕ} {i j : Fin n} {a z : Idx n m}
variable {S : Finset (Idx n m)} {F : Idx n m → MvPolynomial (Fin n) ℂ}

lemma fuse_outside (he : fuse i j a = fuse i j z) {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) :
    z.1 k = a.1 k ∧ ∀ t, (z.2 t = k ↔ a.2 t = k) := by
  unfold fuse at he
  have hx := DFunLike.congr_fun he (xVar k)
  rw [Pivot.colour_x i j _ hi hj,Pivot.colour_x i j _ hi hj,exps_x,exps_x] at hx
  refine ⟨hx.symm,fun t => ?_⟩
  have hg := DFunLike.congr_fun he (gVar t k)
  rw [Pivot.colour_g i j _ _ hi hj,Pivot.colour_g i j _ _ hi hj,exps_g,exps_g] at hg
  split_ifs at hg <;> grind

lemma fuse_same (hij : i ≠ j) (he : fuse i j a = fuse i j z) :
    z.1 i + z.1 j = a.1 i + a.1 j := by
  unfold fuse at he
  have hx := DFunLike.congr_fun he (xVar i)
  rw [Pivot.colour_x_pair i j hij,Pivot.colour_x_pair i j hij,exps_x,exps_x,exps_x,exps_x] at hx
  exact hx.symm

lemma fuse_steps (he : fuse i j a = fuse i j z) (t : Fin m) :
    z.2 t = a.2 t ∨ ((z.2 t = i ∨ z.2 t = j) ∧ (a.2 t = i ∨ a.2 t = j)) := by
  by_cases h : z.2 t = a.2 t
  · exact .inl h
  right
  constructor
  · by_contra! hn
    exact h (((fuse_outside he hn.1 hn.2).2 t).mp rfl).symm
  · by_contra! hn
    exact h (((fuse_outside he hn.1 hn.2).2 t).mpr rfl)


variable {A : Finset ℕ} {T : Finset (Fin m)}

lemma weight_start (hw : testWeight i a A T z ≠ 0) : z.1 i ∉ A := by
  intro h
  apply hw
  unfold testWeight
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero h (by simp))

lemma weight_steps (hw : testWeight i a A T z ≠ 0) (t : Fin m) (ht : t ∈ T) :
    z.2 t = a.2 t := by
  by_contra h
  apply hw
  unfold testWeight
  exact mul_eq_zero_of_left (Finset.prod_eq_zero ht (by simp [Ne.symm h])) _

lemma weight_self (h : a.1 i ∉ A) (T : Finset (Fin m)) : IsUnit (testWeight i a A T a) := by
  simp only [testWeight,exps_g,↓reduceIte,Nat.cast_one,sub_zero,map_one,
    Finset.prod_const_one,one_mul,exps_x,← map_prod]
  apply IsUnit.map
  apply isUnit_iff_ne_zero.mpr
  refine Finset.prod_ne_zero_iff.mpr fun b hb => sub_ne_zero.mpr ?_
  exact fun e => h ((Nat.cast_injective (R:=ℂ) e).symm ▸ hb)

theorem leading_dvd (hp : PairDivisible d (poly S F))
    (hs : ∀ z ∈ S, ∀ i, degree z.2 i = d)
    (ha : a ∈ S) (hl : ∀ z ∈ S, z ≠ a → Lower z a) (hij : i < j) :
    (X i - X j) ^ cost a.1 a.2 i j ∣ F a := by
  rcases Nat.eq_zero_or_pos (cost a.1 a.2 i j) with hz|hc
  · rw [hz,pow_zero]; exact one_dvd _
  obtain ⟨B,U,hb,h0,_,hsep⟩ := separator hij (hs a ha i) (hs a ha j) hc
  have hm := (order_of_pair hp hij.ne).moment a B U hb
  rw [Finset.sum_eq_single_of_mem a ha,ite_eq_left rfl] at hm
  · exact (weight_self h0 U).dvd_mul_left.mp hm
  intro z hz hne
  split
  · rename_i he
    by_cases hw : testWeight i a B U z = 0
    · rw [hw,zero_mul]
    have hx := fuse_same hij.ne he
    have hstep := lower_pair hij (hl z hz hne) (fun _ h k => (fuse_outside he h k).1) hx
    exact (hsep z.1 z.2 (hs z hz i) (hs z hz j) hx (fuse_steps he)
      (weight_start hw) (weight_steps hw) hstep).elim
  · rfl

end IsoComm.Chart.Stair
