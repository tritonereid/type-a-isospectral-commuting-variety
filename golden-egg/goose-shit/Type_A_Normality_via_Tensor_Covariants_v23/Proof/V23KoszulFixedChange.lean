import Proof.V23KoszulBaseChange
import Proof.V23KoszulRetract

/-! # Naturality of contraction and base change of the fixed terms -/

noncomputable section
namespace IsoComm.V23.Koszul

variable {D S M N G ι : Type} [CommRing D] [CommRing S] [Algebra D S]
  [AddCommGroup M] [Module D M]
  [AddCommGroup N] [Module D N] [Module S N] [IsScalarTower D S N]
  [Group G] [MulAction G ι] [Fintype ι]

section Invariants

variable (σ : Representation D G M) (τ : Representation S G N)
  (f : M →ₗ[D] N) (h : ∀ (g : G) (m : M), f (σ g m) = τ g (f m))

def onFixed : σ.invariants →ₗ[D] τ.invariants where
  toFun m := ⟨f m,fun g => by rw [← h,m.property g]⟩
  map_add' m n := Subtype.ext (map_add f m.val n.val)
  map_smul' a m := Subtype.ext (map_smul f a m.val)

variable [Fintype G] [Invertible (Fintype.card G : D)] [Invertible (Fintype.card G : S)]

lemma onFixed_project (m : M) :
    onFixed σ τ f h (project σ m) = project τ (f m) := by
  apply Subtype.ext
  change f (project σ m) = (project τ (f m)).val
  have e : (Fintype.card G : D) • f (project σ m) =
      (Fintype.card G : D) • (project τ (f m)).val := by
    rw [← map_smul,project_eq,smul_invOf_smul,map_sum,
      ← IsScalarTower.algebraMap_smul S (Fintype.card G : D),map_natCast,
      project_eq,smul_invOf_smul]
    exact Finset.sum_congr rfl fun g _ => h g m
  exact (invOf_smul_smul (Fintype.card G : D) _).symm.trans
    ((congrArg (fun z : N => ⅟(Fintype.card G : D) • z) e).trans (invOf_smul_smul _ _))

lemma onFixed_base (hf : IsBaseChange S f) : IsBaseChange S (onFixed σ τ f h) :=
  baseChange_retract hf σ.invariants.subtype (project σ) τ.invariants.subtype (project τ)
    (project_id σ) (project_id τ) (fun _ => rfl) (onFixed_project σ τ f h)

end Invariants

section Naturality

variable (f : M →ₗ[D] N)

lemma extendForm_id (q : ℕ) (z : Form D ι M q) :
    extendForm (D := D) (ι := ι) D (LinearMap.id (M := M)) q z = z := by
  apply AlternatingMap.ext
  intro v
  exact extendForm_apply (D := D) D LinearMap.id q z v

lemma extendForm_comp {T W : Type} [CommRing T] [Algebra D T] [Algebra S T]
    [IsScalarTower D S T] [AddCommGroup W] [Module D W] [Module S W] [Module T W]
    [IsScalarTower D S W] [IsScalarTower S T W] [IsScalarTower D T W]
    (g : N →ₗ[S] W) (q : ℕ) (z : Form D ι M q) :
    extendForm T g q (extendForm S f q z) = extendForm T ((g.restrictScalars D).comp f) q z := by
  apply ext_form (D := D) T
  intro v
  rw [extendForm_apply T ((g.restrictScalars D).comp f)]
  have he : scalar D T ι ∘ v = scalar S T ι ∘ (scalar D S ι ∘ v) :=
    funext fun i => funext fun j => IsScalarTower.algebraMap_apply D S T (v i j)
  rw [he,extendForm_apply,extendForm_apply]
  rfl

variable (σ : Representation D G M) (τ : Representation S G N)
  (h : ∀ (g : G) (m : M), f (σ g m) = τ g (f m))

include h in
lemma extendForm_action (q : ℕ) (g : G) (z : Form D ι M q) :
    extendForm S f q (formAction σ ι q g z) =
      formAction τ ι q g (extendForm S f q z) := by
  apply ext_form (D := D) S
  intro v
  rw [extendForm_apply,formAction_apply,formAction_apply,h]
  exact congrArg (τ g) (extendForm_apply S f q z (pull D ι g ∘ v)).symm

def extendFixed (ι : Type) [Fintype ι] [MulAction G ι] (q : ℕ) :
    fixedForm σ ι q →ₗ[D] fixedForm τ ι q :=
  onFixed _ _ (extendForm S f q) (extendForm_action f σ τ h q)

lemma extendFixed_base [Fintype G] [Invertible (Fintype.card G : D)]
    [Invertible (Fintype.card G : S)] (hf : IsBaseChange S f) (q : ℕ) :
    IsBaseChange S (extendFixed f σ τ h ι q) :=
  onFixed_base _ _ _ _ (extendForm_base _ f hf q)

variable [DecidableEq ι] (δ : ι → Module.End D M) (ε : ι → Module.End S N)
  (hd : ∀ i m, f (δ i m) = ε i (f m))

omit [Fintype ι] in
lemma scalar_unit (i : ι) : scalar D S ι (unit D i) = unit S i := by
  ext j
  change algebraMap D S (unit D i j) = unit S i j
  simp [unit,Pi.single_apply,apply_ite (algebraMap D S)]

include hd in
lemma extendForm_diff (q : ℕ) (z : Form D ι M (q+1)) :
    extendForm S f q (diff δ q z) = diff ε q (extendForm S f (q+1) z) := by
  apply ext_form (D := D) S
  intro v
  rw [extendForm_apply,diff_apply,diff_apply,map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hi : Matrix.vecCons (unit S i) (scalar D S ι ∘ v) =
      scalar D S ι ∘ Matrix.vecCons (unit D i) v := by
    funext j
    cases j using Fin.cases <;> simp [scalar_unit]
  rw [hd,hi,extendForm_apply]

include hd in
lemma extendFixed_diff
    (hδ : ∀ (g : G) (i : ι) (m : M), σ g (δ i m) = δ (g • i) (σ g m))
    (hε : ∀ (g : G) (i : ι) (n : N), τ g (ε i n) = ε (g • i) (τ g n))
    (q : ℕ) (z : fixedForm σ ι (q+1)) :
    extendFixed f σ τ h ι q (fixedDiff σ δ hδ q z) =
      fixedDiff τ ε hε q (extendFixed f σ τ h ι (q+1) z) :=
  Subtype.ext (extendForm_diff f δ ε hd q z.val)

end Naturality

end IsoComm.V23.Koszul
