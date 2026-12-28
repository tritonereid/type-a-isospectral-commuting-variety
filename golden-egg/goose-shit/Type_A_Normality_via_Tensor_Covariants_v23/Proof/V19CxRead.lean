import Proof.V19CxEdge
import Proof.V19CxStalk
import Proof.V19CovSlot

/-!
# Entrywise interpretation of (3) and the two input actions

The projection to the diagonal coefficient table is jointly faithful.
The multiplication by h(pₖ) before the edge becomes multiplication by
the diagonal entries of h(x,y) afterward. Every off-diagonal entry
vanishes. This verifies the edge on arbitrary polynomial inputs.
-/

noncomputable section

namespace IsoComm.V19.Cx
open Chart.Row Coloring MvPolynomial Equiv

variable {n m : ℕ} {D E J : Finset (Fin m)}

open Cov Diag Evaluation FFT
attribute [local instance] IsoComm.V19.FFT.normAlg IsoComm.V19.FFT.normMod

def read (x : Face n D) (c t : Labels n m) : TestPoly n m :=
  entry c t ((pack_surjective n D x).choose)

lemma read_pack {c : Labels n m} (hc : Valid D c) (t : Labels n m) (F : Raw n m) :
    read (pack n D F) c t = entry c t F := by
  have he := (pack_surjective n D (pack n D F)).choose_spec
  rw [← sub_eq_zero,← map_sub,pack_eq_zero] at he
  exact sub_eq_zero.mp ((entry_sub c t _ _).symm.trans (mem_rel.mp he c hc t))

theorem read_ext {x y : Face n D} (h : ∀ c, Valid D c → ∀ t, read x c t = read y c t) :
    x = y := by
  obtain ⟨F,rfl⟩ := pack_surjective n D x
  obtain ⟨G,rfl⟩ := pack_surjective n D y
  rw [← sub_eq_zero,← map_sub,pack_eq_zero]
  intro c hc t
  rw [entry_sub,← read_pack hc,← read_pack hc,h c hc t,sub_self]

theorem read_actS {c : Labels n m} (hc : Valid D c) (x : Face n D)
    (τ : Orderings m) (t : Labels n m) :
    read (actS n D τ x) c t = read x c (t ∘ τ) := by
  obtain ⟨F,rfl⟩ := pack_surjective n D x
  rw [actS_pack,read_pack hc,read_pack hc,entry_rawS]

theorem read_actQ {c : Labels n m} (hc : Valid D c) (x : Face n D)
    (H : TestPoly n m) (t : Labels n m) :
    read (actQ D H x) c t = ev t H * read x c t := by
  obtain ⟨F,rfl⟩ := pack_surjective n D x
  rw [actQ_pack,read_pack hc,read_pack hc,entry_rawQ]

theorem read_smul {c : Labels n m} (hc : Valid D c) (x : Face n D)
    (H : TestPoly n m) (t : Labels n m) :
    read (H • x) c t = ev c H * read x c t := by
  obtain ⟨F,rfl⟩ := pack_surjective n D x
  rw [← map_smul,read_pack hc,read_pack hc,entry_smul]

variable {k : Fin m} {c : Labels n m}

theorem read_edge (hc : Valid (insert k D) c) (hk : k ∉ D) (x : Face n D)
    (t : Labels n m) :
    read (faceMap n (Finset.subset_insert k D) x) c t = ∑ j, if t j = c k then
      ev c (read x (truncate D c) (Function.update t j (.inr k))) else 0 := by
  obtain ⟨F,rfl⟩ := pack_surjective n D x
  simp only [faceMap_pack,read_pack hc,read_pack (hc.truncate (Finset.subset_insert k D))]
  exact entry_edge hc hk t F

theorem ev_slot {i : Fin n} (hi : c k = .inl i) (h : Plane) :
    ev c (slot k h) = rename Sum.inl (label i h) := by
  rw [ev,slot,label,rename_rename,rename_rename]
  congr 2
  funext b
  cases b <;> simp [index,repl,hi,varX,varY]

theorem eval_edge {i l : Fin n} (hi : c k = .inl i) (h : Plane) :
    (if i = l then ev c (slot k h) else 0) =
      rename Sum.inl (restrictEntry n (xy n h i l)) := by
  have hx : restrictEntry n (xy n h i l) = Matrix.diagonal (fun j => label j h) i l :=
    congrFun (congrFun (xy_restrict n h) i) l
  rw [hx,ev_slot hi]
  by_cases e : i = l <;> simp [e]

end IsoComm.V19.Cx
