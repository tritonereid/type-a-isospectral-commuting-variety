import Proof.V19OpTrace

/-!
# The affine form of the dual Procesi factor

On a chart let B be the invariant ring, U the ordered ring, and J the
ideal product in U. Realize Hom_B(U,J) inside the rational skew group
algebra. This description works with every intersection of the cover.
-/

noncomputable section
namespace IsoComm.V19.Hilb
open Cx Coloring Equiv
open scoped Classical

variable {n m : ℕ} {S : Finset (Fin (count n m))} {J : Finset (Fin n)}

def includeBase (S : Finset (Fin (count n m))) : base n m S →+* ordered n m S :=
  Subring.inclusion (T := (ordered n m S).toSubring) (fun _ hx => hx.1)

instance baseAlgebra (S : Finset (Fin (count n m))) :
    Algebra (base n m S) (ordered n m S) :=
  (includeBase S).toAlgebra

lemma base_smul (b : base n m S) (x : ordered n m S) :
    (↑(b • x) : K n m) = b.val * x.val := rfl

abbrev HomToField (S : Finset (Fin (count n m))) :=
  ordered n m S →ₗ[base n m S] K n m

def evalLinear (S : Finset (Fin (count n m))) (F : Op n m) : HomToField S where
  toFun x := applyOp F x
  map_add' _ _ := applyOp_add _ _ _
  map_smul' b _ := applyOp_fixed _ b.property.2 _

def onChart (S : Finset (Fin (count n m))) (p : R n m) : ordered n m S :=
  ⟨embed n m p,poly_mem _ _⟩

theorem evalLinear_inj (S : Finset (Fin (count n m))) :
    Function.Injective (evalLinear S) :=
  fun _ _ h => op_ext fun p => DFunLike.congr_fun h (onChart S p)

namespace Splitter
variable (s : Splitter n m)

def coeff (x : ordered n m S) (j : s.ι) : base n m S :=
  ⟨orbitSum (s.right j * x.val),orbitSum_mem (mul_mem (poly_mem _ _) x.property)⟩

def scalar (S : Finset (Fin (count n m))) : base n m S :=
  ⟨s.norm,poly_mem _ _,s.inv⟩

theorem expand (x : ordered n m S) :
    ∑ j, s.coeff x j • onChart S (s.a j) = s.scalar S • x := by
  apply (show Function.Injective (ordered n m S).val from fun _ _ h => Subtype.ext h)
  rw [map_sum]
  exact s.expansion x.val

def represent (f : HomToField S) : Op n m :=
  fun σ => (∑ j, perm n σ (s.right j) * f (onChart S (s.a j))) / s.norm

theorem eval_rep (f : HomToField S) (x : ordered n m S) :
    applyOp (s.represent f) x.val = f x := by
  have h : ∑ j, orbitSum (s.right j * x.val) * f (onChart S (s.a j)) = s.norm * f x := by
    have he := congrArg f (s.expand x)
    simp only [map_sum,map_smul] at he
    exact he
  apply mul_left_cancel₀ s.norm_ne
  rw [← h, applyOp,Finset.mul_sum]
  simp only [represent,← mul_assoc,mul_div_cancel₀ _ s.norm_ne,orbitSum,
    map_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

end Splitter

theorem evalLinear_surj (S : Finset (Fin (count n m))) :
    Function.Surjective (evalLinear S) := by
  obtain ⟨s⟩ := splitter_exists n m
  exact fun f => ⟨s.represent f,LinearMap.ext (s.eval_rep f)⟩

/-- The value condition on the sections of the ordered algebra. -/
def valued (J : Finset (Fin n)) (f : HomToField S) : Prop :=
  ∀ x, f x ∈ sections S J

theorem valued_iff (F : Op n m) : valued J (evalLinear S F) ↔ F ∈ operators S J := by
  rw [mem_ops_iff]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h x x.property⟩

def operatorEquiv (S : Finset (Fin (count n m))) (J : Finset (Fin n)) :
    operators S J ≃ {f : HomToField S // valued J f} :=
  Equiv.ofBijective (fun F => ⟨evalLinear S F.val,(valued_iff F.val).mpr F.property⟩) (by
    refine ⟨fun _ _ h => Subtype.ext (evalLinear_inj S (congrArg Subtype.val h)),?_⟩
    rintro ⟨f,hf⟩
    obtain ⟨F,rfl⟩ := evalLinear_surj S f
    exact ⟨⟨F,(valued_iff F).mp hf⟩,rfl⟩)

theorem operatorEquiv_apply (F : operators S J) (x : ordered n m S) :
    (operatorEquiv S J F).val x = applyOp F.val x.val := rfl

end IsoComm.V19.Hilb
