import Proof.WordThree
import Proof.WordFree

/-!
# Compatibility of the degree-one lifting equations

Two disjoint pairs give a Cartesian product of rows. Together with
the three-slot calculation this verifies all local hypotheses in the
interpolation theorem and gives a free module over the y-polynomials.
-/

noncomputable section
namespace IsoComm.Chart.Word
open MvPolynomial
variable {n r D : ℕ} {m p q : Word n r D} {i j k l : Fin n}

def box (m : Word n r D) (i j k l : Fin n) : Finset (Word n r D) :=
  (m.Row i j).biUnion fun p => p.Row k l

theorem box_stable : Stable (m.box i j k l) k l := by
  intro p hp q hq
  obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp hp
  rw [row_eq hp] at hq
  exact Finset.mem_biUnion.mpr ⟨a,ha,hq⟩

theorem box_mem : m ∈ m.box i j k l :=
  Finset.mem_biUnion.mpr ⟨m,m.self_mem_row i j,m.self_mem_row k l⟩

theorem box_subset (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    m.box i j k l ⊆ m.box k l i j := by
  intro q hq
  obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨he,hx,hc⟩ := mem_row.mp hp
  obtain ⟨he',hx',hc'⟩ := mem_row.mp hq
  let t : Word n r D := ⟨fun a => if a = i ∨ a = j then m.x a else q.x a,
    fun a => if a = i ∨ a = j then m.c a else q.c a⟩
  obtain ⟨e₁,e₂⟩ := he k hik.symm hjk.symm
  obtain ⟨e₃,e₄⟩ := he l hil.symm hjl.symm
  obtain ⟨e₅,e₆⟩ := he' i hik hil
  obtain ⟨e₇,e₈⟩ := he' j hjk hjl
  refine Finset.mem_biUnion.mpr ⟨t,mem_row.mpr ?_,mem_row.mpr ?_⟩
  · refine ⟨?_,?_,?_⟩
    · intro a ha hb
      by_cases h : a = i ∨ a = j
      · simp [t,h]
      obtain ⟨u,v⟩ := he a (not_or.mp h).1 (not_or.mp h).2
      obtain ⟨u',v'⟩ := he' a ha hb
      simp [t,h,u',v',u,v]
    · simpa [t,hik.symm,hjk.symm,hil.symm,hjl.symm,e₁,e₃] using hx'
    · simpa [t,hik.symm,hjk.symm,hil.symm,hjl.symm,e₂,e₄] using hc'
  exact ⟨fun a ha hb => by simp [t,ha,hb], by simpa [t,e₅,e₇] using hx,
    by simpa [t,e₆,e₈] using hc⟩

theorem box_min (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hij : m.Pivot i j) (hkl : m.Pivot k l) (q : Word n r D) (hq : q ∈ m.box i j k l) :
    m ≤ q := by
  obtain ⟨p,hp,hq⟩ := Finset.mem_biUnion.mp hq
  have he := (mem_row.mp hp).1
  obtain ⟨e₁,e₂⟩ := he k hik.symm hjk.symm
  obtain ⟨e₃,e₄⟩ := he l hil.symm hjl.symm
  have hp' : p.Pivot k l := by
    simpa only [Pivot,attack,height,e₁,e₂,e₃,e₄] using hkl
  exact (Row.le hp hij).trans (Row.le hq hp')

theorem compatibleRows (n r D : ℕ) : CompatibleRows n r D := by
  intro m F hs
  constructor
  · intro i j k hij hik hjk hp hq
    obtain ⟨P,h₁,h₂,h₃⟩ := tri_fit (m := m) (F := F) hs hij hik hjk
    exact ⟨P,h₁ hp,h₂ hq,h₃⟩
  · intro i j k l _ _ hik hil hjk hjl hp hq
    have he : m.box i j k l = m.box k l i j :=
      Finset.Subset.antisymm (box_subset hik hil hjk hjl)
        (box_subset hik.symm hjk.symm hil.symm hjl.symm)
    have hstable : Stable (m.box i j k l) i j := by rw [he]; exact box_stable
    have hl := box_min hik hil hjk hjl hp hq
    exact ⟨_,fit_sum hs hstable box_mem hp hl,fit_sum hs box_stable box_mem hq hl⟩

theorem free (n r D : ℕ) : Module.Free (CRT.Ring n) (space n r D) :=
  free_of_compatible (compatibleRows n r D)

theorem basis_exists (n r D : ℕ) :
    ∃ b : Module.Basis (Word n r D) (CRT.Ring n) (space n r D),
      ∀ m, (b m).val m = m.factor ∧ ∀ q, m < q → (b m).val q = 0 :=
  basis_of_compatible (compatibleRows n r D)

end IsoComm.Chart.Word
