import Proof.CRT

/-!
# Polynomial interpolation with arbitrary pair multiplicities

Add one edge at a time. At order k on the new edge, subtract the
current lift and divide by the k-th power. The local lifts show that
the residual on the edge is divisible by the earlier factors, grouped
by their common restriction. This gives the correction at order k+1.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.CRT

variable {n : ℕ}

def SolvesPow (s : Finset (Edge n)) (w : Edge n → ℕ) (v : Edge n → Ring n)
    (P : Ring n) : Prop :=
  ∀ a ∈ s, diff a ^ w a ∣ P - v a

variable {s : Finset (Edge n)} {w : Edge n → ℕ} {v : Edge n → Ring n}
  {e : Edge n} {k : ℕ} {P U : Ring n}

private lemma restrict_fixed (e : Edge n) (Q : Ring n) :
    restrict e (restrict e Q) = restrict e Q := by
  have hi : (restrict e).comp (restrict e) = restrict e := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,restrict_X]
    unfold merge
    split_ifs <;> grind
  exact DFunLike.congr_fun hi Q

private lemma restrict_group_pow (hs : Simple (insert e s)) (he : e ∉ s)
    (hP : SolvesPow s w v P) (hU : P - v e = diff e ^ k * U) (hk : k < w e)
    (a : Edge n) (Q : Ring n)
    (hQ : SolvesPow (insert e (s.filter fun b => key e b = key e a)) w v Q) :
    restrict e (∏ b ∈ s.filter (fun b => key e b = key e a), diff b ^ w b) ∣ restrict e U := by
  obtain ⟨V,hV⟩ := dvd_trans (pow_dvd_pow (diff e) (show k+1 ≤ w e from hk))
    (hQ e (Finset.mem_insert_self ..))
  have hqp : P - Q = diff e ^ k * (U - diff e * V) := by
    rw [mul_sub,← hU,← mul_assoc,← pow_succ,← hV,sub_sub_sub_cancel_right]
  let t := s.filter fun b => key e b = key e a
  have hsub : t ⊆ insert e s := (Finset.filter_subset _ _).trans (Finset.subset_insert _ _)
  have hd : (∏ b ∈ t, diff b ^ w b) ∣ U - diff e * V := by
    refine yDiff_prod_dvd t (fun i j => w (i,j)) (hs.mono hsub) ?_
    intro b hb
    have hbs := (Finset.mem_filter.mp hb).1
    have hbe : b ≠ e := fun h => he (h ▸ hbs)
    have hbe' : b ≠ e.swap := fun h =>
      hs e (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (h ▸ hbs))
    have hr : IsRelPrime (diff b ^ w b) (diff e ^ k) :=
      (relPrime_yDiff (hs.ne b (hsub hb)) (hs.ne e (Finset.mem_insert_self ..)) hbe hbe').pow
    apply hr.dvd_of_dvd_mul_left
    rw [← hqp]
    simpa only [sub_sub_sub_cancel_right] using
      dvd_sub (hP b hbs) (hQ b (Finset.mem_insert_of_mem hb))
  have hh := map_dvd (restrict e) hd
  have hz : restrict e (diff e) = 0 := (diff_dvd_iff e _).mp dvd_rfl
  rwa [map_sub,map_mul,hz,zero_mul,sub_zero] at hh

private lemma restrict_prod_pow (hs : Simple (insert e s)) (he : e ∉ s)
    (hP : SolvesPow s w v P) (hU : P - v e = diff e ^ k * U) (hk : k < w e)
    (hloc : ∀ a ∈ s, ∃ Q, SolvesPow (insert e (s.filter fun b => key e b = key e a)) w v Q) :
    restrict e (∏ a ∈ s, diff a ^ w a) ∣ restrict e U := by
  have hne (a : Edge n) (ha : a ∈ s) : merge e a.1 ≠ merge e a.2 := by
    refine merge_ne (hs.ne a (Finset.mem_insert_of_mem ha)) (fun h => he (h ▸ ha)) ?_
    intro h
    exact hs e (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (h ▸ ha))
  rw [map_prod, ← Finset.prod_fiberwise_of_maps_to
    (g := key e) (t := s.image (key e)) (fun a ha => Finset.mem_image_of_mem _ ha)]
  apply Finset.prod_dvd_of_isRelPrime
  · intro a _ b _ hab
    refine IsRelPrime.prod_left fun c hc => IsRelPrime.prod_right fun d hd => ?_
    obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
    obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
    rw [map_pow,map_pow]
    exact (relPrime_restrict (hne c hc) (hne d hd) (by rw [hc',hd']; exact hab)).pow
  intro t ht
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨Q,hQ⟩ := hloc a ha
  rw [← map_prod]
  exact restrict_group_pow hs he hP hU hk a Q hQ


private lemma insert_one_power (hs : Simple (insert e s)) (he : e ∉ s)
    (hP : SolvesPow s w v P) (hE : diff e ^ k ∣ P - v e) (hk : k < w e)
    (hloc : ∀ a ∈ s, ∃ Q, SolvesPow (insert e (s.filter fun b => key e b = key e a)) w v Q) :
    ∃ R, SolvesPow s w v R ∧ diff e ^ (k+1) ∣ R - v e := by
  obtain ⟨U,hU⟩ := hE
  obtain ⟨T,hT⟩ := restrict_prod_pow hs he hP hU hk hloc
  let D := ∏ a ∈ s, diff a ^ w a
  have hd : diff e ∣ U - D*T := by
    apply (diff_dvd_iff e _).mpr
    rw [map_sub,map_mul,sub_eq_zero]
    have hh := congrArg (restrict e) hT
    rw [restrict_fixed,map_mul,restrict_fixed] at hh
    exact hh
  refine ⟨P - diff e ^ k * (D*T),?_,?_⟩
  · intro a ha
    rw [sub_right_comm]
    have hda : diff a ^ w a ∣ D := Finset.dvd_prod_of_mem (fun a => diff a ^ w a) ha
    exact dvd_sub (hP a ha) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hda _) _)
  rw [sub_right_comm,hU,← mul_sub,pow_succ]
  exact mul_dvd_mul_left _ hd

theorem insert_solution_pow (hs : Simple (insert e s)) (he : e ∉ s) (hP : SolvesPow s w v P)
    (hloc : ∀ a ∈ s, ∃ Q, SolvesPow (insert e (s.filter fun b => key e b = key e a)) w v Q) :
    ∃ R, SolvesPow (insert e s) w v R := by
  have hk (k : ℕ) (hle : k ≤ w e) :
      ∃ R, SolvesPow s w v R ∧ diff e ^ k ∣ R - v e := by
    induction k with
    | zero => exact ⟨P,hP,by rw [pow_zero]; exact one_dvd _⟩
    | succ k ih =>
      obtain ⟨R,hR,hr⟩ := ih (Nat.le_of_succ_le hle)
      exact insert_one_power hs he hR hr hle hloc
  obtain ⟨Q,hQ,hq⟩ := hk (w e) le_rfl
  refine ⟨Q,fun a ha => ?_⟩
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact hq
  exact hQ a ha

theorem interpolate_pow_key (w : Edge n → ℕ) (v : Edge n → Ring n)
    (h : ∀ e a : Edge n, e.1 < e.2 → a.1 < a.2 → ∃ P : Ring n,
      ∀ b : Edge n, b.1 < b.2 → (b = e ∨ key e b = key e a) → diff b ^ w b ∣ P - v b) :
    ∃ P : Ring n, ∀ e : Edge n, e.1 < e.2 → diff e ^ w e ∣ P - v e := by
  have aux (s : Finset (Edge n)) (hs : ∀ e ∈ s, e.1 < e.2) : ∃ P, SolvesPow s w v P := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,fun _ ha => (Finset.notMem_empty _ ha).elim⟩
    | @insert e s he ih =>
      obtain ⟨P,hP⟩ := ih (fun a ha => hs _ (Finset.mem_insert_of_mem ha))
      have hsimple : Simple (insert e s) := fun a ha hb => (hs a ha).asymm (hs a.swap hb)
      apply insert_solution_pow hsimple he hP
      intro a ha
      obtain ⟨Q,hQ⟩ := h e a (hs _ (Finset.mem_insert_self ..)) (hs _ (Finset.mem_insert_of_mem ha))
      refine ⟨Q,fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact hQ _ (hs _ (Finset.mem_insert_self ..)) (.inl rfl)
      obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
      exact hQ b (hs b (Finset.mem_insert_of_mem hb)) (.inr hb')
  let s := Finset.univ.filter (fun a : Edge n => a.1 < a.2)
  obtain ⟨P,hP⟩ := aux s fun _ ha => (Finset.mem_filter.mp ha).2
  exact ⟨P,fun e he => hP e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)⟩

/-- The two given edges together with the third side of their triangle,
when they have a common endpoint. -/
def Cluster (e a b : Edge n) : Prop :=
  b = e ∨ b = a ∨
    ((e.1 = a.1 ∨ e.1 = a.2 ∨ e.2 = a.1 ∨ e.2 = a.2) ∧
      (b.1 = e.1 ∨ b.1 = e.2 ∨ b.1 = a.1 ∨ b.1 = a.2) ∧
      (b.2 = e.1 ∨ b.2 = e.2 ∨ b.2 = a.1 ∨ b.2 = a.2))

lemma cluster_of_key {a b : Edge n} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (h : key e b = key e a) : Cluster e a b := by
  by_cases hd : e.1 ≠ a.1 ∧ e.1 ≠ a.2 ∧ e.2 ≠ a.1 ∧ e.2 ≠ a.2
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hd
    rcases key_disjoint h h₁ h₂ h₃ h₄ hb.ne with he|he
    · exact .inr (.inl he)
    subst b
    exact (ha.asymm hb).elim
  exact .inr (.inr ⟨by tauto,key_left h,key_right h⟩)

theorem interpolate_pow (w : Edge n → ℕ) (v : Edge n → Ring n)
    (h : ∀ e a : Edge n, e.1 < e.2 → a.1 < a.2 → ∃ P : Ring n,
      ∀ b : Edge n, b.1 < b.2 → Cluster e a b → diff b ^ w b ∣ P - v b) :
    ∃ P : Ring n, ∀ e : Edge n, e.1 < e.2 → diff e ^ w e ∣ P - v e := by
  apply interpolate_pow_key
  intro e a he ha
  obtain ⟨P,hP⟩ := h e a he ha
  exact ⟨P,fun b hb hba => hP b hb (hba.elim Or.inl (cluster_of_key ha hb))⟩

end IsoComm.Chart.CRT
