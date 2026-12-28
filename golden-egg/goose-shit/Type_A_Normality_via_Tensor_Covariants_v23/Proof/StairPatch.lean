import Proof.StairSimultaneous

/-!
# Patching one polarized coefficient
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open MvPolynomial Equiv
variable {n m d : ℕ} {P Q : PolyR n m} {a b : Idx n m} {i j : Fin n}


open CRT

def Clusters (n m d : ℕ) : Prop :=
  ∀ e a : Edge n, e.1 < e.2 → a.1 < a.2 → ∀ z : Idx n m, Balanced d z →
    LocalSharp (fun i j => Cluster e a (i,j)) d z

lemma Clusters.one (h : Clusters n m d) (ha : Balanced d a) (hij : i < j)
    (p : Y n) (hd : (X i - X j)^cost a.1 a.2 i j ∣ p) :
    ∃ Q : PolyR n m, Space d Q ∧ Leading a Q ∧ slice a Q = p ∧ Along i j d Q := by
  have hg := h (i,j) (i,j) hij hij a ha
  obtain ⟨Q,hs,hl,hq,he⟩ := hg.lift p (by
    intro k l hkl hc
    have h' : k = i ∧ l = j := by
      simp only [Cluster,Prod.mk.injEq] at hc
      grind
    rwa [h'.1,h'.2])
  exact ⟨Q,hs,hl,hq,he i j hij (.inl rfl)⟩

def Above (a z : Idx n m) : Prop := ¬ Lower z a

lemma Above.strict (hab : Above a b) (hne : b ≠ a) : Lower a b := by
  by_contra h
  exact hne (Std.Trichotomous.trichotomous b a hab h)

lemma Space.term (ha : Balanced d a) (p : Y n) :
    Space d (rename yVar p * mon a.2 a.1) :=
  ⟨{a},fun _ => p, by simpa,by simp [poly]⟩

lemma Clusters.patch_value (h : Clusters n m d) (hs : Space d P)
    (hp : PartialAll d (Lower a) P) :
    ∃ p : Y n, ∀ i j, i < j → ∃ Q : PolyR n m, Space d Q ∧ Along i j d Q ∧
      (∀ z, Lower a z → slice z Q = slice z P) ∧
      (X i - X j)^cost a.1 a.2 i j ∣ p - slice a Q := by
  classical
  have h0 (e : Edge n) : ∃ Q : PolyR n m, e.1 < e.2 → Space d Q ∧ Along e.1 e.2 d Q ∧
      ∀ z, Lower a z → slice z Q = slice z P := by
    by_cases he : e.1 < e.2
    · obtain ⟨Q,hq⟩ := hp _ _ he
      exact ⟨Q,fun _ => hq⟩
    exact ⟨0,fun g => (he g).elim⟩
  choose T ht using h0
  let w (e : Edge n) := cost a.1 a.2 e.1 e.2
  let v (e : Edge n) := slice a (T e)
  have eqv (e : Edge n) (R : Y n) : diff e ^ w e ∣ R ↔
      (X e.1 - X e.2)^w e ∣ R := by
    rw [diff,← neg_sub (X e.1 : Y n) (X e.2),neg_pow]
    constructor
    · exact fun h => dvd_trans (dvd_mul_left _ _) h
    · intro h
      simpa only [one_mul] using mul_dvd_mul
        (show (-1:Y n)^w e ∣ 1 from (isUnit_one.neg.pow _).dvd) h
  have hw : ∃ p, ∀ e : Edge n, e.1 < e.2 → diff e ^ w e ∣ p - v e := by
    apply interpolate_pow
    intro e f he hf
    obtain ⟨R,hr,hg,hk⟩ := simultaneous (h e f he hf) (K := Lower a)
      (fun _ _ h1 h2 => h1.trans h2) hs (fun i j hij _ => hp i j hij)
    refine ⟨slice a R,fun b hb hcl => ?_⟩
    obtain ⟨hu,hy,hz⟩ := ht b hb
    rw [eqv,show v b = slice a (T b) from rfl,← slice_sub]
    apply ((hg _ _ hb hcl).sub hy).dvd (hr.sub hu) _ hb
    exact leading_of_slice fun z hl => by rw [slice_sub,hk z hl,hz z hl,sub_self]
  obtain ⟨p,hp'⟩ := hw
  refine ⟨p,fun i j hij => ?_⟩
  obtain ⟨hu,hy,hz⟩ := ht (i,j) hij
  exact ⟨_,hu,hy,hz,(eqv (i,j) _).mp (hp' _ hij)⟩

theorem Clusters.patch (h : Clusters n m d) (hs : Space d P)
    (hp : PartialAll d (Lower a) P) :
    ∃ R, Space d R ∧ PartialAll d (Above a) R ∧ ∀ z, Lower a z → slice z R = slice z P := by
  by_cases ha : Balanced d a
  · obtain ⟨p,hp'⟩ := h.patch_value hs hp
    let R := P + rename yVar (p - slice a P) * mon a.2 a.1
    have he (z : Idx n m) (hz : Lower a z) : slice z R = slice z P := by
      have hne : z ≠ a := by rintro rfl;exact irrefl _ hz
      simp only [R,slice_add,slice_term,ite_eq_right hne,add_zero]
    refine ⟨R,hs.add (.term ha _),?_,he⟩
    intro i j hij
    obtain ⟨Q,hq,hu,hv,hd⟩ := hp' i j hij
    obtain ⟨T,ht,hl,hg,hb⟩ := h.one ha hij _ hd
    refine ⟨Q+T,hq.add ht,hu.add hb,?_⟩
    intro z hz
    rw [slice_add]
    by_cases hza : z = a
    · subst z
      rw [hg,show slice a R = p by unfold R; rw [slice_add,slice_term,ite_eq_left rfl,add_comm,sub_add_cancel]]
      rw [add_comm,sub_add_cancel]
    have hx := hz.strict hza
    rw [he z hx,hv z hx,hl.zero hx,add_zero]
  refine ⟨P,hs,?_,fun _ _ => rfl⟩
  intro i j hij
  obtain ⟨Q,hq,hu,hv⟩ := hp _ _ hij
  refine ⟨Q,hq,hu,fun z hz => ?_⟩
  by_cases hza : z = a
  · subst z
    rw [not_ne_iff.mp (fun h => ha (hq.balanced h)),
      not_ne_iff.mp (fun h => ha (hs.balanced h))]
  exact hv z (hz.strict hza)

end IsoComm.Chart.Stair.ModulePath
