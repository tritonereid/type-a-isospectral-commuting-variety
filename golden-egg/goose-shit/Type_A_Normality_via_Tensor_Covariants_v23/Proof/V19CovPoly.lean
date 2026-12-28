import Proof.V19CovSym
import Mathlib.RingTheory.Nullstellensatz

/-!
# The reduced coordinate ring of the polygraph

The set of points is defined by literal membership of each output point in
the set of ordered eigenvalue pairs. The vanishing ideal of this set is
the kernel of simultaneous restriction to all graphs.
-/
noncomputable section
namespace IsoComm.V19.Polygraph
open Chart.Row Coloring Diag Cov MvPolynomial
variable {n m : ℕ}

abbrev Ambient (n m : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin m ⊕ Fin m)

def locus (n m : ℕ) : Set (Ambient n m → ℂ) :=
  { x | ∀ j : Fin m, ∃ i : Fin n,
    x (.inr (.inl j)) = x (.inl (.inl i)) ∧ x (.inr (.inr j)) = x (.inl (.inr i)) }

def onGraph (r : Word n m) (z : Fin n ⊕ Fin n → ℂ) : Ambient n m → ℂ :=
  z ∘ Sum.elim id (Sum.map r r)

lemma mem_locus {x : Ambient n m → ℂ} :
    x ∈ locus n m ↔ ∃ r : Word n m, ∃ z, onGraph r z = x := by
  constructor
  · intro h
    choose r hr using h
    refine ⟨r,x ∘ Sum.inl,?_⟩
    funext i
    rcases i with i|(j|j)
    · rfl
    · exact (hr j).1.symm
    · exact (hr j).2.symm
  · rintro ⟨r,z,rfl⟩ j
    exact ⟨r j,rfl,rfl⟩

def allPull (n m : ℕ) : TestPoly n m →ₐ[ℂ] Family n m where
  toFun H r := pull r H
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' H K := funext fun _ => map_add _ H K
  map_mul' H K := funext fun _ => map_mul _ H K
  commutes' a := funext fun r => (pull r).commutes a

@[simp] lemma allPull_apply (H : TestPoly n m) (r : Word n m) :
    allPull n m H r = pull r H := rfl

def ideal (n m : ℕ) : Ideal (TestPoly n m) := vanishingIdeal ℂ (locus n m)

lemma mem_ideal {H : TestPoly n m} : H ∈ ideal n m ↔ ∀ r, pull r H = 0 := by
  rw [ideal,mem_vanishingIdeal_iff]
  constructor
  · intro h r
    apply MvPolynomial.funext
    intro z
    rw [pull,eval_rename,map_zero]
    rw [← aeval_eq_eval]
    exact h _ (mem_locus.mpr ⟨r,z,rfl⟩)
  · intro h x hx
    obtain ⟨r,z,rfl⟩ := mem_locus.mp hx
    rw [aeval_eq_eval,onGraph,← eval_rename]
    change eval z (pull r H) = 0
    rw [h,map_zero]

lemma ideal_eq_ker (n m : ℕ) : ideal n m = RingHom.ker (allPull n m).toRingHom := by
  ext H
  rw [mem_ideal,RingHom.mem_ker,funext_iff]; rfl

abbrev Coordinate (n m : ℕ) := TestPoly n m ⧸ ideal n m

def coordEquiv (n m : ℕ) : Coordinate n m ≃ₐ[ℂ] (allPull n m).range :=
  (Ideal.quotientEquivAlgOfEq ℂ (ideal_eq_ker n m)).trans
    (Ideal.quotientKerEquivRange (allPull n m))

lemma coordEquiv_mk (H : TestPoly n m) :
    (coordEquiv n m (Ideal.Quotient.mk _ H)).val = allPull n m H := rfl

def rangeLin (n m : ℕ) : (allPull n m).range ≃ₗ[ℂ] poly n m where
  toFun F := ⟨F.val,by
    obtain ⟨H,hH⟩ := F.property
    exact mem_poly.mpr ⟨H,fun r => congrFun hH r⟩⟩
  invFun F := ⟨F.val,by
    obtain ⟨H,hH⟩ := mem_poly.mp F.property
    exact ⟨H,funext hH⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coordinateLin (n m : ℕ) : Coordinate n m ≃ₗ[ℂ] poly n m :=
  (coordEquiv n m).toLinearEquiv.trans (rangeLin n m)

@[simp] lemma coordinateLin_mk (H : TestPoly n m) (r : Word n m) :
    (coordinateLin n m (Ideal.Quotient.mk _ H)).val r = pull r H := rfl

lemma ideal_radical (n m : ℕ) : (ideal n m).IsRadical := by
  intro H hH
  obtain ⟨k,hk⟩ := hH
  apply mem_ideal.mpr
  intro r
  have h := mem_ideal.mp hk r
  rw [map_pow] at h
  exact eq_zero_of_pow_eq_zero h

instance reduced (n m : ℕ) : IsReduced (Coordinate n m) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (ideal_radical n m)

end IsoComm.V19.Polygraph
