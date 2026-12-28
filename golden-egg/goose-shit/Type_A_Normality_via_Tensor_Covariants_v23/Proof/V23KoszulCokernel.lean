import Proof.V23KoszulAction
import Proof.V23KoszulContraction

/-!
# Presentation of the degree zero homology of the invariant complex

The canonical map first averages the coefficients, then passes to the
actual quotient of the fixed term by the image of the fixed differential.
Its two relations are annihilation by the coordinates and invariance under
the group.
-/

noncomputable section
namespace IsoComm.V23.Koszul
variable {D ι M G : Type} [CommRing D] [AddCommGroup M] [Module D M]

def constants (D ι M : Type) [CommRing D] [AddCommGroup M] [Module D M] :
    M ≃ₗ[D] Form D ι M 0 where
  toFun := AlternatingMap.constOfIsEmpty D (ι → D) (Fin 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := AlternatingMap.ext fun v => congrArg z (Subsingleton.elim 0 v)

variable [Group G] [MulAction G ι] [Fintype ι] [DecidableEq ι]
  (σ : Representation D G M) (δ : ι → Module.End D M)
  (hδ : ∀ (g : G) (i : ι) (m : M), σ g (δ i m) = δ (g • i) (σ g m))

abbrev Hzero := fixedForm σ ι 0 ⧸ LinearMap.range (fixedDiff σ δ hδ 0)

variable [Fintype G] [Invertible (Fintype.card G : D)]

def generator : M →ₗ[D] Hzero σ δ hδ :=
  (LinearMap.range (fixedDiff σ δ hδ 0)).mkQ.comp
    ((project (formAction σ ι 0)).comp (constants D ι M).toLinearMap)

lemma generator_surjective : Function.Surjective (generator σ δ hδ) := by
  intro x
  obtain ⟨z,rfl⟩ := (LinearMap.range (fixedDiff σ δ hδ 0)).mkQ_surjective x
  refine ⟨(constants D ι M).symm z,?_⟩
  simp only [generator,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply,project_id]

lemma generator_act (g : G) (m : M) :
    generator σ δ hδ (σ g m) = generator σ δ hδ m := by
  have h : constants D ι M (σ g m) = formAction σ ι 0 g (constants D ι M m) := rfl
  simp only [generator,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,h,project_act]

lemma generator_delta (i : ι) (m : M) : generator σ δ hδ (δ i m) = 0 := by
  have h : constants D ι M (δ i m) = post 0 (δ i) (constants D ι M m) := rfl
  simp only [generator,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,h,
    ← contraction_zero δ,project_diff σ δ hδ,Submodule.mkQ_apply]
  rw [Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range_self _ _

variable (N : Type) [AddCommGroup N] [Module D N]

def relations : Submodule D (M →ₗ[D] N) where
  carrier := {f | (∀ i m, f (δ i m) = 0) ∧ (∀ g m, f (σ g m) = f m)}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨fun i m => by rw [LinearMap.add_apply,hf.1,hg.1,zero_add],
      fun s m => by rw [LinearMap.add_apply,hf.2,hg.2,LinearMap.add_apply]⟩
  smul_mem' := by
    intro a f hf
    exact ⟨fun i m => by rw [LinearMap.smul_apply,hf.1,smul_zero],
      fun s m => by rw [LinearMap.smul_apply,hf.2,LinearMap.smul_apply]⟩

def presentation : (Hzero σ δ hδ →ₗ[D] N) →ₗ[D] relations σ δ N :=
  ((generator σ δ hδ).lcomp D N).codRestrict _ fun f =>
    ⟨fun i m => by change f (generator σ δ hδ (δ i m)) = 0; rw [generator_delta,map_zero],
      fun g m => congrArg f (generator_act σ δ hδ g m)⟩

lemma presentation_bijective : Function.Bijective (presentation σ δ hδ N) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro x
    obtain ⟨m,rfl⟩ := generator_surjective σ δ hδ x
    exact DFunLike.congr_fun (congrArg Subtype.val h) m
  · intro f
    let T : Form D ι M 0 →ₗ[D] N := f.val.comp (ev 0)
    let U := T.comp (formAction σ ι 0).invariants.subtype
    have ht (g : G) (z : Form D ι M 0) : T (formAction σ ι 0 g z) = T z := by
      change f.val (σ g (z (pull D ι g ∘ 0))) = f.val (z 0)
      rw [f.property.2,Subsingleton.elim (pull D ι g ∘ (0 : Fin 0 → ι → D)) 0]
    have hu : LinearMap.range (fixedDiff σ δ hδ 0) ≤ LinearMap.ker U := by
      rintro _ ⟨z,rfl⟩
      change f.val (diff δ 0 z.val 0) = 0
      rw [diff_apply,map_sum]
      exact Finset.sum_eq_zero fun i _ => f.property.1 i _
    refine ⟨(LinearMap.range (fixedDiff σ δ hδ 0)).liftQ U hu,?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro m
    exact project_fixed _ T ht (constants D ι M m)

def presentationEquiv : (Hzero σ δ hδ →ₗ[D] N) ≃ₗ[D] relations σ δ N :=
  LinearEquiv.ofBijective _ (presentation_bijective σ δ hδ N)

lemma presentationEquiv_apply (f : Hzero σ δ hδ →ₗ[D] N) (m : M) :
    (presentationEquiv σ δ hδ N f).val m = f (generator σ δ hδ m) := rfl

end IsoComm.V23.Koszul
