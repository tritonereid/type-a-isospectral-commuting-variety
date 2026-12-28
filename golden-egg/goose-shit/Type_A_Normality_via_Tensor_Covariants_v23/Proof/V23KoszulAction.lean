import Proof.V23KoszulTerms
import Mathlib.RepresentationTheory.Invariants

/-!
# The equivariant complex

Permuting the coordinates, together with the given action on coefficients,
preserves contraction. Averaging supplies retractions and equivariant lifts
of boundaries.
-/

noncomputable section
namespace IsoComm.V23.Koszul

variable {D ι M G : Type} [CommRing D] [AddCommGroup M] [Module D M]
  [Group G] [MulAction G ι]

def pull (D ι : Type) [CommRing D] [MulAction G ι] (g : G) : Module.End D (ι → D) where
  toFun x i := x (g • i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (σ : Representation D G M)

def formAction (ι : Type) [MulAction G ι] (q : ℕ) : Representation D G (Form D ι M q) where
  toFun g :=
    { toFun z := post q (σ g) (z.compLinearMap (pull D ι g))
      map_add' z w := AlternatingMap.ext fun _ => map_add (σ g) _ _
      map_smul' a z := AlternatingMap.ext fun _ => map_smul (σ g) a _ }
  map_one' := by
    ext z v
    change σ 1 (z (pull D ι 1 ∘ v)) = z v
    rw [map_one]
    change z _ = _
    congr 1
    ext j i
    change v j ((1 : G) • i) = v j i
    rw [one_smul]
  map_mul' g h := by
    ext z v
    change σ (g*h) (z (pull D ι (g*h) ∘ v)) = σ g (σ h (z (pull D ι h ∘ pull D ι g ∘ v)))
    rw [map_mul,mul_apply_eq_comp]
    congr 3
    ext j i
    change v j ((g*h) • i) = v j (g • h • i)
    rw [mul_smul]

lemma formAction_apply (g : G) (q : ℕ) (z : Form D ι M q) (v : Fin q → ι → D) :
    formAction σ ι q g z v = σ g (z (pull D ι g ∘ v)) := rfl

abbrev fixedForm (ι : Type) [MulAction G ι] (q : ℕ) :=
  ↥(formAction σ ι q).invariants

section Diff
variable [Fintype ι] [DecidableEq ι] (δ : ι → Module.End D M)
  (hδ : ∀ (g : G) (i : ι) (m : M), σ g (δ i m) = δ (g • i) (σ g m))

omit [Fintype ι] in
lemma pull_unit (g : G) (i : ι) : pull D ι g (unit D (g • i)) = unit D i := by
  funext j
  change unit D (g • i) (g • j) = unit D i j
  simp only [unit, Pi.single_apply,(MulAction.injective g).eq_iff]

include hδ in
lemma equivariant (g : G) (q : ℕ) (z : Form D ι M (q+1)) :
    formAction σ ι q g (diff δ q z) = diff δ q (formAction σ ι (q+1) g z) := by
  apply AlternatingMap.ext
  intro v
  rw [formAction_apply,diff_apply,diff_apply,map_sum]
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro i
  rw [hδ, formAction_apply, MulAction.toPerm_apply]
  congr 3
  funext j
  cases j using Fin.cases with
  | zero => simpa using (pull_unit (D := D) g i).symm
  | succ => simp

def fixedDiff (q : ℕ) : fixedForm σ ι (q+1) →ₗ[D] fixedForm σ ι q :=
  (diff δ q).restrict fun z hz g => by
    rw [equivariant σ δ hδ, hz g]

end Diff

section Average

variable [Fintype G] [Invertible (Fintype.card G : D)]

def project : M →ₗ[D] σ.invariants :=
  σ.averageMap.codRestrict _ σ.averageMap_invariant

lemma project_id (x : σ.invariants) : project σ x = x :=
  Subtype.ext (σ.averageMap_id x x.property)

lemma project_act (g : G) (m : M) : project σ (σ g m) = project σ m := by
  apply Subtype.ext
  change σ.averageMap (σ g m) = σ.averageMap m
  rw [Representation.averageMap,← Representation.asAlgebraHom_single_one,
    ← mul_apply_eq_comp,← map_mul,GroupAlgebra.mul_average_right]

lemma project_eq (m : M) :
    (project σ m).val = ⅟(Fintype.card G : D) • ∑ g, σ g m := by
  change σ.averageMap m = _
  simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
    MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one, LinearMap.smul_apply,
    LinearMap.sum_apply]

lemma project_map {N : Type} [AddCommGroup N] [Module D N] (κ : Representation D G N)
    (f : M →ₗ[D] N) (hf : ∀ (g : G) x, κ g (f x) = f (σ g x)) (m : M) :
    (project κ (f m)).val = f (project σ m) := by
  simp only [project_eq, map_smul, map_sum, hf]

lemma project_fixed {N : Type} [AddCommGroup N] [Module D N] (f : M →ₗ[D] N)
    (hf : ∀ (g : G) x, f (σ g x) = f x) (m : M) : f (project σ m) = f m := by
  rw [project_eq,map_smul,map_sum]
  simp only [hf,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul D _ (f m),
    smul_smul,invOf_mul_self,one_smul]

lemma finite_fixed [Module.Finite D M] : Module.Finite D σ.invariants :=
  Module.Finite.of_surjective (project σ) fun x => ⟨x,project_id σ x⟩

lemma projective_fixed [Module.Projective D M] : Module.Projective D σ.invariants :=
  Module.Projective.of_split σ.invariants.subtype (project σ) (LinearMap.ext (project_id σ))

variable [Fintype ι] [DecidableEq ι] (δ : ι → Module.End D M)
  (hδ : ∀ (g : G) (i : ι) (m : M), σ g (δ i m) = δ (g • i) (σ g m))

lemma project_diff (q : ℕ) (z : Form D ι M (q+1)) :
    project (formAction σ ι q) (diff δ q z) =
      fixedDiff σ δ hδ q (project (formAction σ ι (q+1)) z) :=
  Subtype.ext (project_map _ _ (diff δ q) (fun g => equivariant σ δ hδ g q) z)

lemma fixed_exact (q : ℕ) (h : Function.Exact (diff δ (q+1)) (diff δ q)) :
    Function.Exact (fixedDiff σ δ hδ (q+1)) (fixedDiff σ δ hδ q) := by
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := (h z.val).mp (congrArg Subtype.val hz)
    exact ⟨project (formAction σ ι (q+2)) w,by rw [← project_diff,hw,project_id]⟩
  · rintro ⟨w,rfl⟩
    exact Subtype.ext ((h _).mpr ⟨w.val,rfl⟩)

omit [DecidableEq ι] in
lemma fixed_finite [Module.Finite D M] (q : ℕ) : Module.Finite D (fixedForm σ ι q) := by
  have := form_finite D ι M q
  exact finite_fixed _

omit [DecidableEq ι] in
lemma fixed_projective [Module.Projective D M] (q : ℕ) : Module.Projective D (fixedForm σ ι q) := by
  have := form_projective D ι M q
  exact projective_fixed _

omit [DecidableEq ι] [Fintype G] [Invertible (Fintype.card G : D)] in
lemma fixed_bounded (q : ℕ) (hq : Fintype.card ι < q) : Subsingleton (fixedForm σ ι q) := by
  have := bounded D ι M q hq
  exact inferInstance

omit [Fintype G] [Invertible (Fintype.card G : D)] in
lemma fixed_diff_diff (h : ∀ i j, Commute (δ i) (δ j)) (q : ℕ)
    (z : fixedForm σ ι (q+2)) :
    fixedDiff σ δ hδ q (fixedDiff σ δ hδ (q+1) z) = 0 :=
  Subtype.ext (diff_diff δ h q z.val)

end Average

end IsoComm.V23.Koszul
