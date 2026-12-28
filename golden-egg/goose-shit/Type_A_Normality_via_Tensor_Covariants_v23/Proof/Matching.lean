import Proof.Pair

/-!
# Matching two column multiplicities

List the two multisets of colours in increasing order. Rotate the first
list by the maximal prefix deficit. Every pair past that initial segment
then has its first colour strictly below its second colour.
-/

noncomputable section
namespace IsoComm.Chart
variable {r d : ℕ}

def defect (α β : Fin r → ℕ) : ℕ :=
  Finset.univ.sup fun c => (∑ a with a ≤ c, β a) - (∑ a with a < c, α a)

theorem defect_le_count (α β : Fin r → ℕ) (hb : ∑ a, β a = d) : defect α β ≤ d := by
  refine Finset.sup_le fun c _ => Nat.sub_le _ _ |>.trans ?_
  rw [← hb]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)

namespace Match

def before (α : Fin r → ℕ) (a : Fin r) := ∑ b with b < a, α b

theorem through (α : Fin r → ℕ) (a : Fin r) :
    (∑ b with b ≤ a, α b) = before α a + α a := by
  have eq : Finset.univ.filter (· ≤ a) = insert a (Finset.univ.filter (· < a)) := by
    ext b
    simp [le_iff_lt_or_eq, or_comm]
  rw [eq, Finset.sum_insert (by simp), add_comm]
  rfl

theorem before_step (α : Fin r → ℕ) {a b : Fin r} (h : a < b) :
    before α a + α a ≤ before α b := by
  rw [← through]
  refine Finset.sum_le_sum_of_subset ?_
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (Finset.mem_filter.mp hc).2 h⟩

theorem before_mono (α : Fin r → ℕ) : Monotone (before α) := by
  intro a b h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (Nat.le_add_right _ _).trans (before_step α h)

def position {α : Fin r → ℕ} (h : ∑ a, α a = d) (x : Σ a, Fin (α a)) : Fin d :=
  ⟨before α x.1 + x.2.val, by
    apply lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _)
    rw [← through, ← h]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)⟩

theorem position_lt {α : Fin r → ℕ} (h : ∑ a, α a = d) {x y : Σ a, Fin (α a)}
    (hxy : x.1 < y.1) : position h x < position h y :=
  Fin.lt_def.mpr <| lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _)
    ((before_step α hxy).trans (Nat.le_add_right _ y.2.val))

def enumeration {α : Fin r → ℕ} (h : ∑ a, α a = d) : (Σ a, Fin (α a)) ≃ Fin d :=
  Equiv.ofBijective (position h) <| (Fintype.bijective_iff_injective_and_card _).mpr <| by
    refine ⟨?_, by simp [Fintype.card_sigma, h]⟩
    rintro ⟨a,k⟩ ⟨b,l⟩ he
    rcases lt_trichotomy a b with hab|rfl|hab
    · exact absurd he (position_lt h (x := ⟨a,k⟩) (y := ⟨b,l⟩) hab).ne
    · have e : k.val = l.val := Nat.add_left_cancel (congrArg Fin.val he)
      rw [Fin.ext e]
    · exact absurd he.symm (position_lt h (x := ⟨b,l⟩) (y := ⟨a,k⟩) hab).ne

theorem count_eq {α : Fin r → ℕ} (f : Fin d ≃ Σ a, Fin (α a)) (a : Fin r) :
    (Finset.univ.filter (fun k => (f k).1 = a)).card = α a := by
  have he := f.sum_comp fun x => if x.1 = a then (1 : ℕ) else 0
  rw [Fintype.sum_sigma] at he
  have hs (b : Fin r) : (∑ _ : Fin (α b), if b = a then (1 : ℕ) else 0) =
      if b = a then α b else 0 := by by_cases h : b = a <;> simp [h]
  change _ = (∑ b, ∑ _ : Fin (α b), if b = a then (1 : ℕ) else 0) at he
  simp only [hs, Fintype.sum_ite_eq'] at he
  simpa [← Finset.sum_filter] using he

theorem interval {α : Fin r → ℕ} (h : ∑ a, α a = d) (k : Fin d) :
    before α ((enumeration h).symm k).1 ≤ k.val ∧
    k.val < before α ((enumeration h).symm k).1 + α ((enumeration h).symm k).1 := by
  generalize he : (enumeration h).symm k = x
  have e : before α x.1 + x.2.val = k.val :=
    congrArg Fin.val ((Equiv.symm_apply_eq _).mp he).symm
  omega

def rotate (e : ℕ) (h : e ≤ d) : Equiv.Perm (Fin d) :=
  let f (k : Fin d) : Fin d :=
    ⟨if e ≤ k.val then k.val - e else d - e + k.val, by split <;> omega⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card _).mpr <| by
    refine ⟨?_, rfl⟩
    intro k l he
    have eq := congrArg Fin.val he
    dsimp only [f] at eq
    apply Fin.ext
    split at eq <;> split at eq <;> omega

theorem rotate_val {e : ℕ} (h : e ≤ d) (k : Fin d) (hk : e ≤ k.val) :
    (rotate e h k).val = k.val - e := ite_eq_left hk

end Match

theorem match_colours (α β : Fin r → ℕ) (ha : ∑ a, α a = d) (hb : ∑ b, β b = d) :
    ∃ u v : Fin d → Fin r,
      (∀ a, (Finset.univ.filter (fun k => u k = a)).card = α a) ∧
      (∀ b, (Finset.univ.filter (fun k => v k = b)).card = β b) ∧
      (∀ k, defect α β ≤ k.val → u k < v k) := by
  let e := defect α β
  have he : e ≤ d := defect_le_count α β hb
  let f := (Match.rotate e he).trans (Match.enumeration ha).symm
  let g := (Match.enumeration hb).symm
  refine ⟨fun k => (f k).1, fun k => (g k).1, Match.count_eq f, Match.count_eq g, ?_⟩
  intro k hk
  have cut : Match.before β (g k).1 + β (g k).1 - Match.before α (g k).1 ≤ e := by
    rw [← Match.through]
    exact Finset.le_sup (f := fun c => (∑ a with a ≤ c, β a) - (∑ a with a < c, α a))
      (Finset.mem_univ _)
  have h₁ : Match.before α (f k).1 ≤ k.val - e := by
    rw [← Match.rotate_val he k hk]
    exact (Match.interval ha _).1
  have h₂ : k.val < Match.before β (g k).1 + β (g k).1 := (Match.interval hb _).2
  change e ≤ k.val at hk
  by_contra! h
  have := Match.before_mono α h
  omega

end IsoComm.Chart
