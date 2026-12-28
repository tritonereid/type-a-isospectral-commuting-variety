import Proof.WordOrbit

/-!
# Reflection and the equation on the first pair

An invariant leading orbit with a pivot on the first pair is divisible
by the first y difference. Dividing produces a skew orbit, hence the
equation on that pair is preserved. The other equations are preserved
by coprimality.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.Word
variable {n r D : ℕ}
variable {m q : Word (n+2) r D} {F G : Family (n+2) r D}

def dy (n : ℕ) : CRT.Ring (n+2) := X 1 - X 0
def sy (n : ℕ) : CRT.Ring (n+2) →ₐ[ℂ] CRT.Ring (n+2) := rename (flip n)
def refl (F : Family (n+2) r D) : Family (n+2) r D := fun q => sy n (F q.sw)
def Fixed (F : Family (n+2) r D) := refl F = F

theorem dy_ne (n : ℕ) : dy n ≠ 0 := sub_ne_zero.mpr (X_injective.ne first_lt.ne')

@[simp] theorem sy_X (i : Fin (n+2)) : sy n (X i) = X (flip n i) := rename_X _ _
@[simp] theorem sy_dy (n : ℕ) : sy n (dy n) = - dy n := by simp [dy]
@[simp] theorem sy_sy (a : CRT.Ring (n+2)) : sy n (sy n a) = a := by
  have h : (sy n).comp (sy n) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i; simp
  exact DFunLike.congr_fun h a

theorem res_sy (a : CRT.Ring (n+2)) :
    CRT.restrict (0,1) (sy n a) = CRT.restrict (0,1) a := by
  have h : (CRT.restrict (0,1)).comp (sy n) = CRT.restrict (0,1) := by
    apply MvPolynomial.algHom_ext
    intro i
    by_cases h₀ : i = 0
    · simp [h₀,CRT.merge,first_lt.ne]
    by_cases h₁ : i = 1
    · simp [h₁,CRT.merge,first_lt.ne]
    simp [flip_of_ne h₀ h₁]
  exact DFunLike.congr_fun h a

@[simp] theorem refl_refl (F : Family (n+2) r D) : refl (refl F) = F := by
  funext q; simp [refl]
@[simp] theorem refl_add (F G : Family (n+2) r D) : refl (F+G) = refl F + refl G := by
  funext q; simp [refl]
@[simp] theorem refl_sub (F G : Family (n+2) r D) : refl (F-G) = refl F - refl G := by
  funext q; simp [refl]
@[simp] theorem refl_smul (a : CRT.Ring (n+2)) (F : Family (n+2) r D) :
    refl (a • F) = sy n a • refl F := by
  funext q; simp [refl]

theorem Fixed.at_sw (h : Fixed F) (q : Word (n+2) r D) : F q.sw = sy n (F q) := by
  simpa [refl] using (congrFun h q.sw).symm

theorem Bounded.refl (h : Bounded F m) : Bounded (Word.refl F) m := by
  intro q hq
  simp [Word.refl,h q.sw (by simpa using hq)]

theorem refl_mem (hf : F ∈ space (n+2) r D) : refl F ∈ space (n+2) r D := by
  rw [mem_space_iff] at hf ⊢
  intro m i j hij
  have he : Res (refl F) m i j = sy n (Res F m.sw (flip n i) (flip n j)) := by
    rw [Res,Res,map_sum]
    exact Finset.sum_bij' (fun q _ => q.sw) (fun q _ => q.sw) (fun _ h => sw_row h)
      (fun _ h => by simpa using sw_row h) (fun _ _ => sw_sw _) (fun _ _ => sw_sw _)
      (fun _ _ => rfl)
  rw [he]
  simpa using map_dvd (sy n) (hf m.sw _ _ ((flip n).injective.ne hij))

theorem Bounded.first_res (h : Bounded F m) (hp : m.Pivot 0 1) :
    Res F m 0 1 = if m = m.sw then F m else F m + F m.sw := by
  classical
  have he : ({m,m.sw} : Finset _) ⊆ m.Row 0 1 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact q.self_mem_row 0 1
    obtain rfl := Finset.mem_singleton.mp h
    exact m.sw_mem
  have hs : ∑ q ∈ ({m,m.sw} : Finset _), F q = Res F m 0 1 := by
    apply Finset.sum_subset he
    intro q hq hn
    have heq : q.orbit ≠ m.orbit := fun e => hn (by simpa using orbit_eq_iff.mp e)
    exact h q (lt_of_le_of_ne (orbit_first hp hq) heq.symm)
  rw [←hs]
  split
  · rename_i e
    rw [←e]
    simp
  · rename_i e
    exact Finset.sum_pair e


theorem Fixed.first_dvd (hs : Fixed F) (hf : F ∈ space (n+2) r D)
    (hb : Bounded F m) (hp : m.Pivot 0 1) : dy n ∣ F m := by
  have hd := (CRT.diff_dvd_iff (0,1) _).mp (hf m 0 1 hp)
  apply (CRT.diff_dvd_iff (0,1) _).mpr
  rw [hb.first_res hp] at hd
  split at hd
  · exact hd
  rw [map_add,hs.at_sw,res_sy] at hd
  exact add_self_eq_zero.mp hd

theorem skew_first (h : refl G = -G) (q : Word (n+2) r D) :
    dy n ∣ Res G q 0 1 := by
  apply (CRT.diff_dvd_iff (0,1) _).mpr
  rw [Res,map_sum]
  apply neg_eq_self.mp
  rw [←Finset.sum_neg_distrib]
  refine Finset.sum_bij' (fun q _ => q.sw) (fun q _ => q.sw) (fun _ h => sw_mem' h)
    (fun _ h => sw_mem' h) (fun _ _ => sw_sw _) (fun _ _ => sw_sw _) ?_
  intro p _
  have he : sy n (G p.sw) = -G p := congrFun h p
  rw [←map_neg,←he,res_sy]

theorem Bounded.outer_quotient (hb : Bounded F m) (hf : F ∈ space (n+2) r D)
    (hg : G m * dy n = F m) {i j : Fin (n+2)} (hp : m.Pivot i j)
    (ho : Outside i j) : X j - X i ∣ G m := by
  have he : (i,j) ≠ ((0,1) : Fin (n+2) × Fin (n+2)) := by
    intro e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; simp [Outside] at ho
  have he' : (i,j) ≠ ((1,0) : Fin (n+2) × Fin (n+2)) := by
    intro e; obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; simp [Outside] at ho
  refine (relPrime_yDiff (m.pivot_ne hp) first_lt.ne he he').dvd_of_dvd_mul_right ?_
  rw [show X (1 : Fin (n+2)) - X 0 = dy n from rfl,hg]
  exact hb.outer_dvd hf hp ho

theorem Bounded.correct_quotient (hb : Bounded F m) (hf : F ∈ space (n+2) r D)
    (hg : G m * dy n = F m) (hb' : Bounded G m) (hs : Word.refl G = -G) : Correct G m := by
  intro i j hp
  by_cases ho : Outside i j
  · have he : Res G m i j = G m := Finset.sum_eq_single_of_mem m (m.self_mem_row i j)
      (fun q hq hne => hb' q (ho.orbit_lt hp hq hne.symm))
    rw [he]
    exact hb.outer_quotient hf hg hp ho
  have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by unfold Outside at ho; tauto
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact skew_first hs m
  rw [res_comm,←neg_sub,neg_dvd]
  exact skew_first hs m


theorem Fixed.pivot_lift (hs : Fixed F) (hf : F ∈ space (n+2) r D)
    (hb : Bounded F m) (hp : m.Pivot 0 1) :
    ∃ G : Family (n+2) r D, G ∈ space (n+2) r D ∧
      ∀ q, m.orbit ≤ q.orbit → (dy n • G) q = F q := by
  classical
  let U : Family (n+2) r D := fun q => if m.orbit = q.orbit then F q else 0
  have hU : Fixed U := by
    funext q
    by_cases h : m.orbit = q.orbit
    · simp [refl,U,h,hs.at_sw]
    simp [refl,U,h]
  have hd : dy n ∣ F m := hs.first_dvd hf hb hp
  have hu (q : Word (n+2) r D) : dy n ∣ U q := by
    unfold U
    split
    · rename_i h
      rcases orbit_eq_iff.mp h.symm with rfl|rfl
      · exact hd
      rw [hs.at_sw]; simpa using map_dvd (sy n) hd
    exact dvd_zero _
  choose L hL using hu
  have he : U = dy n • L := by funext q; exact hL q
  have hsk : refl L = -L := by
    rw [Fixed,he,refl_smul,sy_dy] at hU
    funext q
    have h := congrFun hU q
    simp only [Pi.smul_apply,smul_eq_mul,neg_mul] at h
    exact mul_left_cancel₀ (dy_ne n) (by simpa using (neg_eq_iff_eq_neg.mp h))
  have hq (q : Word (n+2) r D) (hq : m.orbit ≤ q.orbit) :
      L q * dy n = F q := by
    rw [mul_comm,←hL]
    rcases hq.eq_or_lt with h|h
    · simp [U,h]
    simp [U,hb q h]
  have hc (q : Word (n+2) r D) (hq' : m.orbit ≤ q.orbit) : Correct L q := by
    have hb' : Bounded F q := fun p hp => hb p (hq'.trans_lt hp)
    have hl : Bounded L q := by
      intro p hp
      have e := hq p (hq'.trans hp.le)
      rw [hb' p hp] at e
      exact (mul_eq_zero.mp e).resolve_right (dy_ne n)
    exact hb'.correct_quotient hf (hq q hq') hl hsk
  obtain ⟨G,hg,hG⟩ := complete_orbit m L hc
  refine ⟨G,hg,fun q h => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,hG q h,mul_comm,hq q h]

end IsoComm.Chart.Word

