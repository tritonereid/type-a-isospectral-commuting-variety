import Proof.V19CovForm
/-!
# Fixed vectors through finite-dimensional covers

A vector in a polynomial representation may be given as an image of several
tensor powers of different orders. Their orthogonal sum has adjoints. Taking
the residual modulo the kernel gives a fixed lift of any fixed image. The same
argument applied to differences yields a canonical Reynolds splitting.
-/
noncomputable section
namespace IsoComm.V19.Reynolds
open Matrix

variable {G V U : Type} [InvolutiveStar G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U]

def fixed (A : G → V →ₗ[ℂ] V) : Submodule ℂ V where
  carrier := { x | ∀ g, A g x = x }
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {x y} hx hy g => by rw [map_add,hx g,hy g]
  smul_mem' := fun c {x} hx g => by rw [map_smul,hx g]

def differences (A : G → V →ₗ[ℂ] V) : Submodule ℂ V :=
  Submodule.span ℂ { x | ∃ (g : G) (y : V), A g y - y = x }

omit [InvolutiveStar G] in
lemma diff_mem (A : G → V →ₗ[ℂ] V) (g : G) (x : V) : A g x - x ∈ differences A :=
  Submodule.subset_span ⟨g,x,rfl⟩

/-- A finite-dimensional source with adjoints, with specified bounds on the
image of its fixed subspace. -/
structure Source (A : G → V →ₗ[ℂ] V) (W : Submodule ℂ V) where
  space : Type
  [add : AddCommGroup space]
  [module : Module ℂ space]
  [fin : Module.Finite ℂ space]
  form : Pairing space
  act : G → space →ₗ[ℂ] space
  adj : ∀ g x y, form.form (act g x) y = form.form x (act (star g) y)
  image : space →ₗ[ℂ] V
  inter : ∀ g x, image (act g x) = A g (image x)
  bound : ∀ x ∈ fixed act, image x ∈ W

attribute [instance] Source.add Source.module Source.fin

variable {A : G → V →ₗ[ℂ] V} {W : Submodule ℂ V}

namespace Source

def trivial (A : G → V →ₗ[ℂ] V) (W : Submodule ℂ V) : Source A W where
  space := Matrix Unit Unit ℂ
  form := matrixPairing Unit
  act _ := LinearMap.id
  adj _ _ _ := rfl
  image := 0
  inter _ _ := (map_zero _).symm
  bound _ _ := W.zero_mem

def plus (M N : Source A W) : Source A W where
  space := M.space × N.space
  form := M.form.prod N.form
  act g := (M.act g).prodMap (N.act g)
  adj g x y := congrArg₂ (· + ·) (M.adj g x.1 y.1) (N.adj g x.2 y.2)
  image := M.image.coprod N.image
  inter g x := by
    change M.image (M.act g x.1) + N.image (N.act g x.2) = A g (M.image x.1 + N.image x.2)
    rw [M.inter,N.inter,map_add]
  bound x hx := W.add_mem (M.bound _ fun g => congrArg Prod.fst (hx g))
    (N.bound _ fun g => congrArg Prod.snd (hx g))

def through (M : Source A W) {B : G → U →ₗ[ℂ] U} {S : Submodule ℂ U}
    (f : V →ₗ[ℂ] U) (hf : ∀ g x, f (A g x) = B g (f x)) (hs : ∀ x ∈ W, f x ∈ S) :
    Source B S where
  space := M.space
  form := M.form
  act := M.act
  adj := M.adj
  image := f.comp M.image
  inter g x := by simp only [LinearMap.comp_apply,M.inter,hf]
  bound x hx := hs _ (M.bound x hx)

lemma stable (M : Source A W) (g : G) (x : M.space) (hx : x ∈ LinearMap.ker M.image) :
    M.act g x ∈ LinearMap.ker M.image := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [M.inter,hx,map_zero]

lemma lift_fixed (M : Source A W) (x : M.space) (hx : M.image x ∈ fixed A) :
    ∃ y ∈ fixed M.act, x - y ∈ LinearMap.ker M.image ∧
      ∀ z ∈ LinearMap.ker M.image, M.form.form y z = 0 := by
  let K := LinearMap.ker M.image
  let P := M.form.residualLin K
  refine ⟨P x,?_,M.form.delta K _,M.form.orth K _⟩
  intro g
  have h : M.act g x - x ∈ K := by
    rw [LinearMap.mem_ker,map_sub,M.inter,hx g,sub_self]
  have h' : P (M.act g x - x) = 0 := M.form.residual_zero K h
  rw [map_sub,sub_eq_zero] at h'
  have hn : P (M.act g x) = M.act g (P x) :=
    M.form.residual_nat K _ _ (M.stable g) (M.stable (star g)) (M.adj g) x
  exact hn.symm.trans h'

lemma decompose (M : Source A W) (x : M.space) :
    ∃ y ∈ fixed M.act, x - y ∈ differences M.act := by
  let D := differences M.act
  let y := M.form.residual D x
  refine ⟨y,?_,M.form.delta D x⟩
  intro g
  apply sub_eq_zero.mp
  apply M.form.definite
  have h (z : M.space) : M.form.form (M.act g y - y) z = 0 := by
    rw [M.form.sub,M.adj,← M.form.right_sub]
    exact M.form.orth _ _ _ (diff_mem _ _ _)
  exact h _

end Source

/-- With `orth` true, we additionally require the chosen lift to be orthogonal
to all fixed vectors in the source. -/
def lifted (A : G → V →ₗ[ℂ] V) (W : Submodule ℂ V) (orth : Prop) : Submodule ℂ V where
  carrier := { x | ∃ M : Source A W, ∃ y : M.space, M.image y = x ∧
    (orth → ∀ z ∈ fixed M.act, M.form.form y z = 0) }
  zero_mem' := by
    let M := Source.trivial A W
    exact ⟨M,0,map_zero _,fun _ z _ => M.form.zero z⟩
  add_mem' := by
    rintro _ _ ⟨M,u,rfl,h⟩ ⟨N,v,rfl,k⟩
    refine ⟨M.plus N,(u,v),rfl,fun hp z hz => ?_⟩
    change M.form.form u z.1 + N.form.form v z.2 = 0
    rw [h hp z.1 (fun g => congrArg Prod.fst (hz g)),
      k hp z.2 (fun g => congrArg Prod.snd (hz g)),add_zero]
  smul_mem' := by
    rintro c _ ⟨M,u,rfl,h⟩
    refine ⟨M,c • u,map_smul _ _ _,fun hp z hz => ?_⟩
    rw [M.form.scale,h hp z hz,mul_zero]

abbrev cover (A : G → V →ₗ[ℂ] V) (W : Submodule ℂ V) := lifted A W False

lemma mem_cover {x : V} :
    x ∈ cover A W ↔ ∃ M : Source A W, ∃ u : M.space, M.image u = x := by
  constructor
  · rintro ⟨M,u,h,_⟩; exact ⟨M,u,h⟩
  · rintro ⟨M,u,h⟩; exact ⟨M,u,h,False.elim⟩

lemma cover_through {x : V} (hx : x ∈ cover A W) {B : G → U →ₗ[ℂ] U} {S : Submodule ℂ U}
    (f : V →ₗ[ℂ] U) (hf : ∀ g x, f (A g x) = B g (f x)) (hs : ∀ x ∈ W, f x ∈ S) :
    f x ∈ cover B S := by
  obtain ⟨M,u,rfl⟩ := mem_cover.mp hx
  exact mem_cover.mpr ⟨M.through f hf hs,u,rfl⟩

lemma cover_fixed {x : V} (h : x ∈ cover A W) (hx : x ∈ fixed A) : x ∈ W := by
  obtain ⟨M,u,rfl⟩ := mem_cover.mp h
  obtain ⟨v,hv,he,_⟩ := M.lift_fixed u hx
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at he
  rw [he]
  exact M.bound _ hv

omit [InvolutiveStar G] in
lemma differences_natural {B : G → U →ₗ[ℂ] U}
    (f : V →ₗ[ℂ] U) (hf : ∀ g x, f (A g x) = B g (f x)) {x : V}
    (h : x ∈ differences A) : f x ∈ differences B := by
  change x ∈ Submodule.span ℂ _ at h
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g,y,rfl⟩ := h
    rw [map_sub,hf]
    exact diff_mem _ _ _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

lemma diff_lift (hall : ∀ x, x ∈ cover A W) :
    differences A ≤ lifted A W True := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,x,rfl⟩
  obtain ⟨M,u,rfl⟩ := mem_cover.mp (hall x)
  refine ⟨M,M.act g u - u,by rw [map_sub,M.inter],?_⟩
  intro _ z hz
  rw [M.form.sub,M.adj,hz (star g),sub_self]

lemma disjoint (hall : ∀ x, x ∈ cover A W) :
    Disjoint (fixed A) (differences A) := by
  apply Submodule.disjoint_def.mpr
  intro x hx h'
  obtain ⟨M,u,rfl,hu⟩ := diff_lift hall h'
  obtain ⟨v,hv,he,ho⟩ := M.lift_fixed u hx
  have he' : M.form.form (u-v) v = 0 := by rw [M.form.symm,ho _ he,map_zero]
  rw [M.form.sub,hu trivial v hv,zero_sub,neg_eq_zero] at he'
  rw [M.form.definite he',sub_zero] at he
  exact he

lemma complementary (hall : ∀ x, x ∈ cover A W) :
    IsCompl (fixed A) (differences A) := by
  refine ⟨disjoint hall,?_⟩
  rw [codisjoint_iff,eq_top_iff]
  intro x _
  obtain ⟨M,u,rfl⟩ := mem_cover.mp (hall x)
  obtain ⟨v,hv,he⟩ := M.decompose u
  refine Submodule.mem_sup.mpr ⟨M.image v,?_,M.image (u-v),
    differences_natural M.image M.inter he,by rw [map_sub,add_sub_cancel]⟩
  intro g
  rw [← M.inter,hv g]

end IsoComm.V19.Reynolds
