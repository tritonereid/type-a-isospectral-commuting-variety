import Proof.V19DepthIntersection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.TensorProduct.Submodule

/-!
# Separating polynomial expansions of the spectator point
-/

noncomputable section
namespace IsoComm.V19.Hilb.External
open TensorProduct Interpolation
open scoped Classical
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 650000
variable {n m : ℕ} {S T : Finset (Fin (count n m))}

open MvPolynomial

abbrev Series (L : Ideal (U S)) := (Bool →₀ ℕ) →₀ ↥L

def poly (L : Ideal (U S)) : Series L →+ MvPolynomial Bool (U S) :=
  Finsupp.liftAddHom fun d =>
    ((MvPolynomial.monomial d).comp L.subtype).toAddMonoidHom

lemma poly_single {L : Ideal (U S)} (d : Bool →₀ ℕ) (y : L) :
    poly L (Finsupp.single d y) = MvPolynomial.monomial d y.val :=
  Finsupp.liftAddHom_apply_single _ _ _

lemma poly_coeff {L : Ideal (U S)} (f : Series L) (d : Bool →₀ ℕ) :
    (poly L f).coeff d = (f d).val := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf,hg]
  | single e y =>
    rw [poly_single,coeff_monomial,Finsupp.single_apply]
    split <;> rfl

def coords (S : Finset (Fin (count n m))) (z w : R n m) : Bool → U S
  | true => inc S z
  | false => inc S w

lemma expansion_unique {L : Ideal (U S)} (f : Series L)
    (h : ∀ z w, eval (coords S z w) (poly L f) = 0) : f = 0 := by
  have he : poly L f = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (inc S))
      (fun _ => Set.infinite_range_of_injective (inc_inj S))
    intro u hu
    obtain ⟨z,hz⟩ := hu true (Set.mem_univ _)
    obtain ⟨w,hw⟩ := hu false (Set.mem_univ _)
    have eq : u = coords S z w := by
      funext b
      cases b
      · exact hw.symm
      · exact hz.symm
    rw [eq,h,map_zero]
  apply Finsupp.ext
  intro d
  exact Subtype.ext (by rw [← poly_coeff,he]; simp)

def degrees (p q : ℕ) := Finsupp.single true p + Finsupp.single false q

@[simp] lemma degrees_true (p q : ℕ) : degrees p q true = p := by simp [degrees]
@[simp] lemma degrees_false (p q : ℕ) : degrees p q false = q := by simp [degrees]

lemma eval_atom {L : Ideal (U S)} {i : Fin n} (p q : ℕ) (y : L)
    (hy : indep i y.val) (z w : R n m) :
    eval (coords S z w) (poly L (Finsupp.single (degrees p q) y)) =
      setZ S i z w (y.val * zpow S i p q) := by
  rw [poly_single,eval_monomial,degrees,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _),
    Finsupp.prod_single_index (h:=fun b e => coords S z w b ^ e) (pow_zero _),
    Finsupp.prod_single_index (h:=fun b e => coords S z w b ^ e) (pow_zero _)]
  rw [zpow,map_mul,hy z w,map_mul,map_pow,map_pow,setZ_Xe,setZ_Ye]
  rfl

end IsoComm.V19.Hilb.External

