import Proof.PivotProd

/-!
# Interpolation on the braid arrangement

A tuple of polynomials prescribed modulo distinct pair differences has
a global lift if it has one on each pair and each triangle. On setting
two variables equal, previous factors can coincide. Grouping the coincident
factors before division retains the full multiplicity on that hyperplane.
-/

noncomputable section
open MvPolynomial
namespace IsoComm.Chart.CRT

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Ring (n : ℕ) := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

def diff (e : Edge n) : Ring n := X e.2 - X e.1
def merge (e : Edge n) (i : Fin n) := if i = e.2 then e.1 else i
def restrict (e : Edge n) : Ring n →ₐ[ℂ] Ring n := aeval fun i => X (merge e i)

@[simp] lemma restrict_X (e : Edge n) (i : Fin n) :
    restrict e (X i) = X (merge e i) := aeval_X _ _

theorem diff_dvd_iff (e : Edge n) (P : Ring n) : diff e ∣ P ↔ restrict e P = 0 := by
  constructor
  · intro h
    have := map_dvd (restrict e) h
    simpa [diff,merge] using this
  intro h
  have hh (i : Fin n) : diff e ∣ (X i : Ring n) - X (merge e i) := by
    by_cases hi : i = e.2 <;> simp [diff,merge,hi]
  unfold restrict at h
  simpa only [aeval_X_left_apply, h, sub_zero] using dvd_aeval_sub_of_forall_dvd_sub P hh

def key (e a : Edge n) : Finset (Fin n) := {merge e a.1, merge e a.2}

lemma relPrime_restrict {e a b : Edge n}
    (ha : merge e a.1 ≠ merge e a.2) (hb : merge e b.1 ≠ merge e b.2)
    (hk : key e a ≠ key e b) : IsRelPrime (restrict e (diff a)) (restrict e (diff b)) := by
  simp only [diff,map_sub,restrict_X]
  apply relPrime_yDiff ha hb
  · intro h
    exact hk (by simp [key,(Prod.mk.inj h).1,(Prod.mk.inj h).2])
  · intro h
    exact hk (by simp [key,(Prod.mk.inj h).1,(Prod.mk.inj h).2,Finset.pair_comm])

lemma merge_ne {e a : Edge n} (ha : a.1 ≠ a.2) (hne : a ≠ e) (hs : a ≠ e.swap) :
    merge e a.1 ≠ merge e a.2 := by
  unfold merge
  simp only [Prod.swap] at hs
  grind

def Solves (s : Finset (Edge n)) (v : Edge n → Ring n) (P : Ring n) :=
  ∀ a ∈ s, diff a ∣ P - v a

def Simple (s : Finset (Edge n)) : Prop := ∀ a ∈ s, a.swap ∉ s

lemma Simple.ne {s : Finset (Edge n)} (hs : Simple s) (a : Edge n) (ha : a ∈ s) :
    a.1 ≠ a.2 := by
  intro h
  exact hs a ha ((show a.swap = a from Prod.ext h.symm h).symm ▸ ha)

lemma Simple.mono {s t : Finset (Edge n)} (hs : Simple s) (ht : t ⊆ s) : Simple t :=
  fun a ha hb => hs a (ht ha) (ht hb)

lemma prod_dvd {s : Finset (Edge n)} {v : Edge n → Ring n} {P Q : Ring n}
    (hs : Simple s) (hP : Solves s v P) (hQ : Solves s v Q) :
    (∏ a ∈ s, diff a) ∣ P - Q := by
  have h (a : Edge n) (ha : a ∈ s) : diff a ∣ P - Q := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hP a ha) (hQ a ha)
  simpa only [pow_one,diff] using yDiff_prod_dvd s (fun _ _ => 1) hs
    (P := P - Q) (fun a ha => by simpa only [pow_one,diff] using h a ha)

lemma insert_solution {s : Finset (Edge n)} {e : Edge n} {v : Edge n → Ring n}
    (hs : Simple (insert e s)) (he : e ∉ s)
    (P : Ring n) (hP : Solves s v P)
    (hloc : ∀ a ∈ s, ∃ Q : Ring n, Solves (insert e (s.filter fun b => key e b = key e a)) v Q) :
    ∃ R, Solves (insert e s) v R := by
  have hne (a : Edge n) (ha : a ∈ s) : merge e a.1 ≠ merge e a.2 := by
    refine merge_ne (hs.ne a (Finset.mem_insert_of_mem ha)) (fun h => he (h ▸ ha)) ?_
    intro h
    exact hs e (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (h ▸ ha))
  have hd : restrict e (∏ a ∈ s, diff a) ∣ restrict e (v e - P) := by
    rw [map_prod, ← Finset.prod_fiberwise_of_maps_to
      (g := key e) (t := s.image (key e)) (fun a ha => Finset.mem_image_of_mem _ ha)]
    apply Finset.prod_dvd_of_isRelPrime
    · intro a _ b _ hab
      refine IsRelPrime.prod_left fun c hc => IsRelPrime.prod_right fun d hd => ?_
      obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp hc
      obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
      exact relPrime_restrict (hne c hc) (hne d hd) (by rw [hc',hd']; exact hab)
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨Q,hQ⟩ := hloc a ha
    have hEq := (diff_dvd_iff e _).mp (hQ e (Finset.mem_insert_self ..))
    rw [map_sub, sub_eq_zero] at hEq
    let u := s.filter fun b => key e b = key e a
    have hsub : u ⊆ insert e s := (Finset.filter_subset _ _).trans (Finset.subset_insert _ _)
    have hdu := prod_dvd (v := v) (P := Q) (Q := P) (hs.mono hsub)
      (fun b hb => hQ b (Finset.mem_insert_of_mem hb)) (fun b hb => hP b (Finset.mem_filter.mp hb).1)
    rw [map_sub, ← hEq, ← map_sub, ← map_prod]
    exact map_dvd (restrict e) hdu
  obtain ⟨T,hT⟩ := hd
  let D := ∏ a ∈ s, diff a
  refine ⟨P + D*T, ?_⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · have ht := (diff_dvd_iff a _).mpr (show restrict a (v a - P - D*T) = 0 from by
      have hi : (restrict a).comp (restrict a) = restrict a := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply,restrict_X]
        unfold merge
        split_ifs <;> grind
      have hid (x : Ring n) : restrict a (restrict a x) = restrict a x :=
        DFunLike.congr_fun hi x
      have hr := congrArg (restrict a) hT
      rw [hid,map_mul,hid] at hr
      rw [map_sub,map_mul,sub_eq_zero]
      exact hr)
    rw [show P + D*T - v a = -(v a - P - D*T) by ring]
    exact dvd_neg.mpr ht
  · rw [add_sub_right_comm]
    exact dvd_add (hP a ha) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem diff ha) _)


variable (E : Fin n → Fin n → Prop) (v : Fin n → Fin n → Ring n)

def Fit (P : Ring n) (i j : Fin n) : Prop :=
  (X j - X i) ∣ P - v i j

def Compatible : Prop :=
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k → E i j → E i k →
    ∃ P, Fit v P i j ∧ Fit v P i k ∧ (E j k → Fit v P j k)) ∧
  (∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → E i j → E k l →
    ∃ P, Fit v P i j ∧ Fit v P k l)

lemma fit_symm (hv : ∀ i j, v i j = v j i) (P : Ring n) (i j : Fin n) :
    Fit v P i j ↔ Fit v P j i := by
  unfold Fit
  rw [hv i j, ← neg_sub (X i : Ring n) (X j), neg_dvd]

lemma key_left {e a b : Edge n} (he : key e b = key e a) :
    b.1 = e.1 ∨ b.1 = e.2 ∨ b.1 = a.1 ∨ b.1 = a.2 := by
  have h : merge e b.1 ∈ key e a := he ▸ Finset.mem_insert_self _ _
  simp only [key,Finset.mem_insert,Finset.mem_singleton,merge] at h
  grind

lemma key_right {e a b : Edge n} (he : key e b = key e a) :
    b.2 = e.1 ∨ b.2 = e.2 ∨ b.2 = a.1 ∨ b.2 = a.2 := by
  have h : merge e b.2 ∈ key e a := by rw [← he]; simp [key]
  simp only [key,Finset.mem_insert,Finset.mem_singleton,merge] at h
  grind

lemma key_disjoint {e a b : Edge n} (he : key e b = key e a)
    (h1 : e.1 ≠ a.1) (h2 : e.1 ≠ a.2) (h3 : e.2 ≠ a.1) (h4 : e.2 ≠ a.2)
    (hb : b.1 ≠ b.2) : b = a ∨ b = a.swap := by
  have h : merge e b.1 ∈ key e a := by rw [← he]; simp [key]
  have k : merge e b.2 ∈ key e a := by rw [← he]; simp [key]
  simp only [key,Finset.mem_insert,Finset.mem_singleton,merge] at h k
  simp only [Prod.swap,Prod.ext_iff]
  grind


lemma triangle {e a : Edge n} (he : e.1 ≠ e.2) (ha : a.1 ≠ a.2)
    (hne : a ≠ e) (hs : a ≠ e.swap)
    (h : ¬(e.1 ≠ a.1 ∧ e.1 ≠ a.2 ∧ e.2 ≠ a.1 ∧ e.2 ≠ a.2)) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (e = (i,j) ∨ e = (j,i)) ∧ (a = (i,k) ∨ a = (k,i)) := by
  obtain ⟨u,v⟩ := e
  obtain ⟨w,t⟩ := a
  simp only [Prod.swap,Prod.mk.injEq] at *
  by_cases h1 : u = w
  · exact ⟨u,v,t,by grind⟩
  by_cases h2 : u = t
  · exact ⟨u,v,w,by grind⟩
  by_cases h3 : v = w
  · exact ⟨v,u,t,by grind⟩
  exact ⟨v,u,w,by grind⟩

lemma fit_triangle (hE : ∀ i j, E i j → E j i) (hv : ∀ i j, v i j = v j i)
    {i j k : Fin n} {P : Ring n} (hp : Fit v P i j) (hq : Fit v P i k)
    (hr : E j k → Fit v P j k) {a b : Fin n} (hne : a ≠ b) (he : E a b)
    (ha : a = i ∨ a = j ∨ a = k) (hb : b = i ∨ b = j ∨ b = k) : Fit v P a b := by
  have h1 := (fit_symm v hv P i j).mp hp
  have h2 := (fit_symm v hv P i k).mp hq
  have h3 (h : E k j) := (fit_symm v hv P j k).mp (hr (hE k j h))
  grind

theorem solve (s : Finset (Edge n)) (hE : ∀ i j, E i j → E j i)
    (hv : ∀ i j, v i j = v j i) (hc : Compatible E v)
    (hs : Simple s) (h : ∀ a ∈ s, E a.1 a.2) : ∃ P, Solves s (Function.uncurry v) P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ ha => (Finset.notMem_empty _ ha).elim⟩
  | @insert e s he ih =>
    obtain ⟨P,hP⟩ := ih (hs.mono (Finset.subset_insert _ _)) (fun a ha =>
      h a (Finset.mem_insert_of_mem ha))
    apply insert_solution hs he P hP
    intro a ha
    have hm := hs.ne e (Finset.mem_insert_self ..)
    have hn := hs.ne a (Finset.mem_insert_of_mem ha)
    have hem := h e (Finset.mem_insert_self ..)
    have hen := h a (Finset.mem_insert_of_mem ha)
    by_cases hdis : e.1 ≠ a.1 ∧ e.1 ≠ a.2 ∧ e.2 ≠ a.1 ∧ e.2 ≠ a.2
    · obtain ⟨h1,h2,h3,h4⟩ := hdis
      obtain ⟨Q,hQ,hQ'⟩ := hc.2 _ _ _ _ hm hn h1 h2 h3 h4 hem hen
      refine ⟨Q, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact hQ
      obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
      rcases key_disjoint hb' h1 h2 h3 h4 (hs.ne b (Finset.mem_insert_of_mem hb)) with rfl|hba
      · exact hQ'
      · rw [hba]; exact (fit_symm v hv Q _ _).mp hQ'
    have hne : a ≠ e := by rintro rfl; exact he ha
    have hswap : a ≠ e.swap := by
      rintro rfl
      exact hs e (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem ha)
    obtain ⟨i,j,k,hij,hik,hjk,hei,hai⟩ := triangle hm hn hne hswap hdis
    have h1 : E i j := by rcases hei with rfl|rfl; exact hem; exact hE j i hem
    have h2 : E i k := by rcases hai with rfl|rfl; exact hen; exact hE k i hen
    obtain ⟨Q,hQ,hQ',hQ''⟩ := hc.1 i j k hij hik hjk h1 h2
    refine ⟨Q, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · rcases hei with rfl|rfl
      · exact hQ
      · exact (fit_symm v hv Q _ _).mp hQ
    obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
    have hu := key_left hb'
    have hw := key_right hb'
    have hbm : b ∈ insert e s := Finset.mem_insert_of_mem hb
    exact fit_triangle E v hE hv hQ hQ' hQ'' (hs.ne b hbm) (h b hbm) (by grind) (by grind)

theorem interpolate (hE : ∀ i j, E i j → E j i) (hn : ∀ i j, E i j → i ≠ j)
    (hv : ∀ i j, v i j = v j i) (hc : Compatible E v) : ∃ P, ∀ i j, E i j → Fit v P i j := by
  classical
  let s := Finset.univ.filter (fun a : Edge n => a.1 < a.2 ∧ E a.1 a.2)
  have hs : Simple s := by
    intro a ha hb
    exact (Finset.mem_filter.mp ha).2.1.asymm (Finset.mem_filter.mp hb).2.1
  obtain ⟨P,hP⟩ := solve E v s hE hv hc hs (fun _ ha => (Finset.mem_filter.mp ha).2.2)
  refine ⟨P, ?_⟩
  intro i j he
  rcases (hn i j he).lt_or_gt with h|h
  · exact hP (i,j) (by simp [s,h,he])
  · exact (fit_symm v hv P i j).mpr (hP (j,i) (by simp [s,h,hE i j he]))

end IsoComm.Chart.CRT
