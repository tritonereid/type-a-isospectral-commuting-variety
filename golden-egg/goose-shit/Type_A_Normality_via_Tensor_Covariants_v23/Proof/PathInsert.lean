import Proof.PathWindow

/-!
# Inserting a smaller path in a window
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

variable {n r N M d : ℕ}

def plug (p : Fin n ↪o Fin N) (t : Fin r ↪o Fin M) (a : Idx N M) (b : Idx n r) : Idx N M :=
  (Function.extend p b.1 a.1, Function.extend t (p ∘ b.2) a.2)

variable {p : Fin n ↪o Fin N} {t : Fin r ↪o Fin M}
  {a : Idx N M} {b z : Idx n r}

@[simp] lemma plug_col (i : Fin n) : (plug p t a z).1 (p i) = z.1 i :=
  p.injective.extend_apply _ _ i

@[simp] lemma plug_row (s : Fin r) : (plug p t a z).2 (t s) = p (z.2 s) :=
  t.injective.extend_apply _ _ s

lemma plug_col_out {i : Fin N} (hi : i ∉ Set.range p) :
    (plug p t a z).1 i = a.1 i := Function.extend_apply' _ _ _ hi

lemma plug_row_out {u : Fin M} (hu : u ∉ Set.range t) :
    (plug p t a z).2 u = a.2 u := Function.extend_apply' _ _ _ hu

namespace Window

lemma plugged (h : Window p t a b) (z : Idx n r) : Window p t (plug p t a z) z := by
  refine ⟨fun i => plug_col i,fun s => plug_row s,?_⟩
  intro u hu
  rw [plug_row_out hu]
  exact h.outside _ hu

lemma plug_eq (h : Window p t a b) : plug p t a b = a := by
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ Set.range p
    · obtain ⟨i,rfl⟩ := hi
      rw [plug_col,h.levels]
    exact plug_col_out hi
  funext s
  by_cases hs : s ∈ Set.range t
  · obtain ⟨s,rfl⟩ := hs
    rw [plug_row,h.steps]
  exact plug_row_out hs

lemma plug_balanced (h : Window p t a b) (ha : Balanced d a) (hz : Balanced d z) :
    Balanced d (plug p t a z) := by
  intro i
  by_cases hi : i ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hi
    rw [← (h.plugged z).degree_eq, hz]
  rw [← ha i,degree,degree]
  congr 1
  ext u
  by_cases hu : u ∈ Set.range t
  · obtain ⟨s,rfl⟩ := hu
    have hne (j : Fin n) : p j ≠ i := fun he => hi ⟨j,he⟩
    simp [plug_row,h.steps,hne]
  simp [plug_row_out hu]

lemma plug_lower (h : Window p t a b) (hl : Lower z b) : Lower (plug p t a z) a := by
  rcases hl with ⟨i,hi,hg⟩|⟨he,s,hpre,hlt⟩
  · left
    refine ⟨p i,?_,?_⟩
    · rwa [ht_lt,plug_col,h.levels,← ht_lt]
    intro j hj
    by_cases hj' : j ∈ Set.range p
    · obtain ⟨j,rfl⟩ := hj'
      rw [ht_lt,plug_col,h.levels] at hj
      have hh := hg j (ht_lt.mpr hj)
      simpa only [ht,plug_col,h.levels,encoded_lt,p.lt_iff_lt] using hh
    rw [ht_lt,plug_col_out hj'] at hj
    exact hj.false.elim
  right
  refine ⟨?_,t s,?_,?_⟩
  · change Function.extend p z.1 a.1 = _
    rw [he]
    exact congrArg Prod.fst h.plug_eq
  · intro u hu
    by_cases hu' : u ∈ Set.range t
    · obtain ⟨v,rfl⟩ := hu'
      rw [plug_row,h.steps,hpre v (t.lt_iff_lt.mp hu)]
    exact plug_row_out hu'
  simpa only [plug_row,h.steps,encoded_lt,h.ht_eq,p.lt_iff_lt] using hlt

variable {k l : ℕ} {q : Fin k ↪o Fin N} {u : Fin l ↪o Fin M} {c : Idx k l}

lemma rows_disjoint (h : Window p t a b) (g : Window q u a c)
    (hd : ∀ i j, p i ≠ q j) (s : Fin r) (v : Fin l) : t s ≠ u v := by
  intro e
  exact hd (b.2 s) (c.2 v) ((h.steps s).symm.trans ((congrArg a.2 e).trans (g.steps v)))

lemma other (h : Window p t a b) (g : Window q u a c)
    (hd : ∀ i j, p i ≠ q j) (z : Idx n r) : Window q u (plug p t a z) c := by
  constructor
  · intro j
    have hj : q j ∉ Set.range p := fun ⟨i,e⟩ => hd i j e
    rw [plug_col_out hj,g.levels]
  · intro v
    have hv : u v ∉ Set.range t := fun ⟨s,e⟩ => h.rows_disjoint g hd s v e
    rw [plug_row_out hv,g.steps]
  intro v hv
  by_cases hv' : v ∈ Set.range t
  · obtain ⟨s,rfl⟩ := hv'
    rw [plug_row]
    exact fun ⟨j,e⟩ => hd _ j e.symm
  rw [plug_row_out hv']
  exact g.outside _ hv

end Window
end IsoComm.Chart.Stair.ModulePath
