import Proof.StairWallDvd

/-!
# Signed difference operators and the lower-side filtration
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath
open MvPolynomial Equiv Word
variable {n m d k : ℕ} {P Q : PolyR (n+2) m} {a b z : Idx (n+2) m}
  {x y : Fin (n+2) → ℕ} {i j : Fin (n+2)}

def opposite (d : ℕ) (P : PolyR (n+2) m) : Prop :=
  permuteCols (flip n) P = C ((-1:ℂ)^(d+1)) * P

def gap (d : ℕ) (P : PolyR (n+2) m) := P - twisted d (flip n) P

lemma Space.gap (hs : Space d P) : Space d (ModulePath.gap d P) :=
  hs.sub (hs.twisted _)

lemma gap_pair (hp : PairDivisible d P) : PairDivisible d (gap d P) :=
  pair_sub hp (twisted_pair hp _)

lemma gap_opposite (d : ℕ) (P : PolyR (n+2) m) : opposite d (gap d P) :=
  gap_parity _ _ (by simp)

lemma gap_sub (d : ℕ) (P Q : PolyR (n+2) m) :
    gap d (P-Q) = gap d P - gap d Q := by
  simp only [gap,twisted,map_sub,mul_sub]
  abel

lemma opposite.sub (h : opposite d P) (g : opposite d Q) : opposite d (P-Q) := by
  rw [opposite,map_sub,h,g,mul_sub]

lemma opposite.order (h : opposite d P) (hp : PairDivisible d P) :
    Order 0 1 (d+1) P := order_of_pair_parity hp (by simp) h

lemma opposite.twisted (h : opposite d P) : ModulePath.twisted d (flip n) P = -P := by
  have hs : (-1:ℂ)^d * (-1:ℂ)^d = 1 := by rw [← mul_pow];simp
  rw [ModulePath.twisted,h,← mul_assoc,← map_mul,phase,Word.flip,Perm.sign_swap (by simp)]
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,pow_succ,← mul_assoc,hs,
    one_mul,map_neg,map_one,neg_one_mul]

lemma component_gap (hg : Generated d (homogeneousComponent k P)) :
    Generated d (homogeneousComponent k (gap d P)) := by
  rw [gap,twisted,map_sub,← algebraMap_eq,← Algebra.smul_def,map_smul,← perm_component]
  exact hg.sub ((hg.permuteCols _).smul _)

lemma opposite.of_gap (h : opposite d P)
    (hg : Generated d (homogeneousComponent k (gap d P))) :
    Generated d (homogeneousComponent k P) := by
  rw [gap,h.twisted,sub_neg_eq_add,map_add] at hg
  have he : Generated d ((2:ℂ) • homogeneousComponent k P) := by rwa [two_smul]
  simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using he.smul (2:ℂ)⁻¹

lemma Space.reflect (hs : Space d P) (z : Idx (n+2) m) (d' : ℕ)
    (h0 : slice (exchange z) P = 0) : slice z (ModulePath.twisted d' (flip n) P) = 0 := by
  have he := hs.slice_move (flip n) (exchange z)
  change slice (exchange (exchange z)) _ = _ at he
  rw [exchange_exchange,h0,map_zero] at he
  rw [ModulePath.twisted,slice_const,he,mul_zero]

lemma Bound.reflect (hb : Bound a P) (hs : Space d P) (ha : a.1 1 < a.1 0) :
    Bound a (twisted d (flip n) P) := by
  intro z hz
  have he := hb (exchange z) (fun h => hz (hs.reflect z d h))
  by_cases hne : z.1 0 ≠ z.1 1
  · rwa [low_flip hne] at he
  have hz' := not_ne_iff.mp hne
  have hf : (low (exchange z)).1 = z.1 := by
    have ht : (exchange z).1 = z.1 := by rw [exchange_fst,exchange_eq hz']
    rw [low_eq (by rw [ht,hz']),ht]
  have hg : (low (exchange z)).1 ≠ a.1 := by
    rw [hf]
    intro h
    rw [h] at hz'
    omega
  have hu : Before z.1 a.1 := by
    rcases he with h|h|h
    · exact (hg (congrArg Prod.fst h)).elim
    · rwa [hf] at h
    · exact (hg h.1).elim
  exact .inr (low_lower (Or.inl hu))

lemma Bound.gap (hb : Bound a P) (hs : Space d P) (ha : a.1 1 < a.1 0) :
    Bound a (ModulePath.gap d P) :=
  hb.sub (hb.reflect hs ha)

lemma Bound.at_opposite (h : Bound a P) (hs : Space d P) (ho : opposite d P)
    (he : slice a P = 0) : Below a P := by
  intro z hz
  rcases h z hz with e|e
  · rcases low_any e with rfl|rfl
    · exact (hz he).elim
    have ht := hs.reflect (exchange a) d (by rwa [exchange_exchange])
    rw [ho.twisted] at ht
    exfalso
    apply hz
    have hw := slice_sub (exchange a) 0 P
    rwa [zero_sub,ht,slice_zero,zero_sub,eq_comm,neg_eq_zero] at hw
  exact e

end IsoComm.Chart.Stair.ModulePath
