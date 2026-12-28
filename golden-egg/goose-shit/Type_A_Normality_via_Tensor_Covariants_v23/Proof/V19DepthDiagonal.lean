import Proof.V19DepthHeight
import Proof.V19DepthStratum
import Proof.V19CxSupport
import Mathlib.Data.Finset.Sum

/-!
# Prime ideals of strata

Every equality between two plane points requires exactly two coordinate
equalities. Thus the label count agrees with Krull codimension on the
actual ambient affine space, including all non-closed primes.
-/

noncomputable section
namespace IsoComm.V19.Stratum
open MvPolynomial Coloring Cx
variable {n m : ℕ} {α β : Type*} (s : Stratum n m α)

def label : Label n m → α := Sum.elim s.z s.p

def colour : CoordIndex n m → α ⊕ α
  | .inl (.inl i) => .inl (s.z i)
  | .inl (.inr i) => .inr (s.z i)
  | .inr (.inl k) => .inl (s.p k)
  | .inr (.inr k) => .inr (s.p k)

def diagonal : Ideal (TestPoly n m) := Diagonal.ideal s.colour

instance diagonal_prime : s.diagonal.IsPrime := Diagonal.ideal_prime _

@[simp] lemma colour_X (a : Label n m) : s.colour (varX a) = .inl (s.label a) := by cases a <;> rfl
@[simp] lemma colour_Y (a : Label n m) : s.colour (varY a) = .inr (s.label a) := by cases a <;> rfl

lemma diff_X (a b : Label n m) :
    X (varX a) - X (varX b) ∈ s.diagonal ↔ s.label a = s.label b := by
  simp [diagonal,Diagonal.difference]

lemma diff_Y (a b : Label n m) :
    X (varY a) - X (varY b) ∈ s.diagonal ↔ s.label a = s.label b := by
  simp [diagonal,Diagonal.difference]

lemma all_coords (i : CoordIndex n m) : ∃ a, varX a = i ∨ varY a = i := by
  rcases i with (i|i)|(k|k)
  · exact ⟨.inl i,.inl rfl⟩
  · exact ⟨.inl i,.inr rfl⟩
  · exact ⟨.inr k,.inl rfl⟩
  · exact ⟨.inr k,.inr rfl⟩

lemma diagonal_le (I : Ideal (TestPoly n m)) :
    s.diagonal ≤ I ↔ ∀ a b, s.label a = s.label b →
      X (varX a) - X (varX b) ∈ I ∧ X (varY a) - X (varY b) ∈ I := by
  refine ⟨fun h a b hab => ⟨h ((s.diff_X _ _).mpr hab),h ((s.diff_Y _ _).mpr hab)⟩,fun h => ?_⟩
  apply Diagonal.ideal_le.mpr
  intro i j
  obtain ⟨a,ha|ha⟩ := all_coords i <;> obtain ⟨b,hb|hb⟩ := all_coords j <;>
    rw [← ha,← hb] <;> simp only [colour_X,colour_Y,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      false_implies]
  · exact fun he => (h a b he).1
  · exact fun he => (h a b he).2

lemma label_residue (I : Ideal (TestPoly n m)) (a : Label n m) :
    (PrimeStratum I).label a = residue I a := by cases a <;> rfl

lemma diagonal_le_ideal (I : Ideal (TestPoly n m)) :
    s.diagonal ≤ I ↔ ∀ a b, s.label a = s.label b →
      (PrimeStratum I).label a = (PrimeStratum I).label b := by
  simp only [diagonal_le,label_residue,residue,Prod.mk.injEq,Ideal.Quotient.eq]

lemma diagonal_le_diagonal (t : Stratum n m β) :
    s.diagonal ≤ t.diagonal ↔ ∀ a b, s.label a = s.label b → t.label a = t.label b := by
  simp only [diagonal_le,t.diff_X,t.diff_Y,and_self]

lemma diagonal_le_iff (I : Ideal (TestPoly n m)) :
    s.diagonal ≤ I ↔ s.diagonal ≤ (PrimeStratum I).diagonal := by
  rw [diagonal_le_ideal,diagonal_le_diagonal]

lemma prime_diagonal_le (I : Ideal (TestPoly n m)) : (PrimeStratum I).diagonal ≤ I :=
  ((PrimeStratum I).diagonal_le_iff I).mpr le_rfl

variable [DecidableEq α]

lemma colour_image : Finset.univ.image s.colour = s.points.disjSum s.points := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    obtain ⟨a,h|h⟩ := all_coords i <;> rw [← h]
    all_goals
      cases a <;> simp [label,points]
  intro hx
  cases x with
  | inl x =>
    rw [Finset.inl_mem_disjSum,points,Finset.mem_union,mem_zs,mem_ps] at hx
    rcases hx with ⟨i,rfl⟩|⟨k,rfl⟩
    · exact ⟨.inl (.inl i),Finset.mem_univ _,rfl⟩
    · exact ⟨.inr (.inl k),Finset.mem_univ _,rfl⟩
  | inr x =>
    rw [Finset.inr_mem_disjSum,points,Finset.mem_union,mem_zs,mem_ps] at hx
    rcases hx with ⟨i,rfl⟩|⟨k,rfl⟩
    · exact ⟨.inl (.inr i),Finset.mem_univ _,rfl⟩
    · exact ⟨.inr (.inr k),Finset.mem_univ _,rfl⟩

theorem codimension : s.diagonal.height = ↑(2 * s.rank) := by
  rw [diagonal,Diagonal.ideal_height,s.colour_image,Finset.card_disjSum,rank]
  simp only [Fintype.card_sum,Fintype.card_fin]
  congr 1
  omega

end IsoComm.V19.Stratum
