import Proof.PathInsert
import Proof.StairAlong

/-!
# Local factors of a polarized monomial

A path decomposes as the product of its monomial in one or two disjoint
windows and the monomial on all remaining columns and steps.
-/

noncomputable section
namespace IsoComm.Chart.Stair.ModulePath
open MvPolynomial
open scoped Classical

variable {n r N M d : ℕ}

lemma collapse_incl (p : Fin n ↪o Fin N) (t : Fin r ↪o Fin M)
    (i j : Fin n) (s : VarsR n r) :
    Word.collapse (p i) (p j) (inclVar p t s) =
      inclVar p t (Word.collapse i j s) := by
  have h (k : Fin n) : CRT.merge (p i,p j) (p k) = p (CRT.merge (i,j) k) := by
    simp only [CRT.merge,p.injective.eq_iff,apply_ite p]
  rcases s with ⟨a,k⟩|k|k <;>
    simp only [inclVar,gVar,xVar,yVar,Word.collapse,h]

lemma Along.incl {i j : Fin n} {P : PolyR n r} (h : Along i j d P)
    (p : Fin n ↪o Fin N) (t : Fin r ↪o Fin M) :
    Along (p i) (p j) d (rename (inclVar p t) P) := by
  refine ⟨⟨?_⟩,?_,?_⟩
  · intro A _ _ Z hz
    rw [aeval_rename]
    apply h.1.vanish
    intro s
    simp only [Function.comp_apply]
    rw [← collapse_incl]
    exact hz _
  · intro g a b c u v
    rw [pair_incl _ _ p.injective]
    exact h.2.1 _ _ _ _ _ _
  intro g a b c u v
  rw [pair_incl _ _ p.injective]
  exact h.2.2 _ _ _ _ _ _

lemma rename_y_incl (p : Fin n ↪o Fin N) (t : Fin r ↪o Fin M)
    (F : Y n) : rename (inclVar p t) (rename yVar F) = rename yVar (rename p F) := by
  rw [rename_rename,rename_rename]
  rfl

def tail (p : Fin n ↪o Fin N) (t : Fin r ↪o Fin M) (a : Idx N M) : PolyR N M :=
  (∏ s ∈ Finset.univ.filter (fun s => s ∉ Set.range t), X (gVar s (a.2 s))) *
  (∏ i ∈ Finset.univ.filter (fun i => i ∉ Set.range p), X (xVar i) ^ a.1 i)

private lemma prod_split {R : Type*} [CommMonoid R] (p : Fin n ↪o Fin N) (f : Fin N → R)
    (S : Finset (Fin N)) (hS : ∀ i, p i ∈ S) :
    ∏ i ∈ S, f i = (∏ i : Fin n, f (p i)) * (∏ i ∈ S.filter (fun i => i ∉ Set.range p), f i) := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => i ∈ Set.range p) f]
  congr 1
  symm
  refine Finset.prod_bij (fun i _ => p i) ?_ (fun _ _ _ _ he => p.injective he) ?_ (fun _ _ => rfl)
  · intro i _
    exact Finset.mem_filter.mpr ⟨hS i,i,rfl⟩
  intro j hj
  obtain ⟨i,rfl⟩ := (Finset.mem_filter.mp hj).2
  exact ⟨i,Finset.mem_univ _,rfl⟩

lemma plug_mon (p : Fin n ↪o Fin N) (t : Fin r ↪o Fin M) (a : Idx N M) (z : Idx n r) :
    mon (plug p t a z).2 (plug p t a z).1 =
    rename (inclVar p t) (mon z.2 z.1) * tail p t a := by
  rw [mon,prod_split t _ _ (fun _ => Finset.mem_univ _),
    prod_split p (fun i => (X (xVar i) : PolyR N M) ^ (plug p t a z).1 i) _
      (fun _ => Finset.mem_univ _),mul_mul_mul_comm,tail,mon]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [plug_col,plug_row,map_mul,map_prod,map_pow,rename_X]
    rfl
  · refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun s hs => ?_)
      (Finset.prod_congr rfl fun i hi => ?_)
    · rw [plug_row_out (Finset.mem_filter.mp hs).2]
    rw [plug_col_out (Finset.mem_filter.mp hi).2]

variable {k l : ℕ}

def doubleTail (p : Fin n ↪o Fin N) (t : Fin r ↪o Fin M)
    (q : Fin k ↪o Fin N) (u : Fin l ↪o Fin M) (a : Idx N M) : PolyR N M :=
  (∏ s ∈ (Finset.univ.filter (fun s => s ∉ Set.range u)).filter (fun s => s ∉ Set.range t),
    X (gVar s (a.2 s))) *
  (∏ i ∈ (Finset.univ.filter (fun i => i ∉ Set.range q)).filter (fun i => i ∉ Set.range p),
    X (xVar i) ^ a.1 i)

lemma double_mon {p : Fin n ↪o Fin N} {t : Fin r ↪o Fin M}
    {q : Fin k ↪o Fin N} {u : Fin l ↪o Fin M} {a : Idx N M} {b : Idx n r} {c : Idx k l}
    (h : Window p t a b) (g : Window q u a c) (hd : ∀ i j, p i ≠ q j)
    (z : Idx n r) (w : Idx k l) :
    mon (plug q u (plug p t a z) w).2 (plug q u (plug p t a z) w).1 =
    rename (inclVar p t) (mon z.2 z.1) * rename (inclVar q u) (mon w.2 w.1) *
    doubleTail p t q u a := by
  rw [plug_mon,mul_comm (rename (inclVar p t) _),mul_assoc]
  congr 1
  have ht (s : Fin r) : t s ∈ Finset.univ.filter (fun s => s ∉ Set.range u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun ⟨v,e⟩ => h.rows_disjoint g hd s v e.symm⟩
  have hp (i : Fin n) : p i ∈ Finset.univ.filter (fun i => i ∉ Set.range q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun ⟨j,e⟩ => hd i j e.symm⟩
  rw [tail,prod_split t _ _ ht,prod_split p _ _ hp,mul_mul_mul_comm,doubleTail,mon]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp only [plug_col,plug_row,map_mul,map_prod,map_pow,rename_X]
    rfl
  · refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun s hs => ?_)
      (Finset.prod_congr rfl fun i hi => ?_)
    · rw [plug_row_out (Finset.mem_filter.mp hs).2]
    rw [plug_col_out (Finset.mem_filter.mp hi).2]

end IsoComm.Chart.Stair.ModulePath
