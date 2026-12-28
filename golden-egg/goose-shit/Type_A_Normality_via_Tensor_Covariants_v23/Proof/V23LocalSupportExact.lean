import Proof.V23LocalSupportFunctor
import Proof.V19CxAffineShift

/-! # Left exactness of sections with support, and lifting on flasque sheaves -/

noncomputable section
namespace IsoComm.V23.Support
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open V19.Cech.Direct TopologicalSpace
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {X : Scheme.{0}} (V : X.Opens) {A B : X.Modules} {S : ShortComplex X.Modules}

lemma supported_apply (f : A ⟶ B) (W : X.Opens) (a : Γ((supported V).obj A, W)) :
    (incl V B).app W (((supported V).map f).app W a) =
      f.app W ((incl V A).app W a) :=
  congrArg (fun g : (supported V).obj A ⟶ B => g.app W a) (supported_natural V f)

lemma incl_zero (A : X.Modules) (W : X.Opens) (a : Γ((supported V).obj A, W)) :
    raw A (show W ⊓ V ≤ W from inf_le_left) ((incl V A).app W a) = 0 :=
  (supported_sections V A W _).mpr ⟨a,rfl⟩

private lemma mono_sections (f : A ⟶ B) (hf : ∀ W : X.Opens, Function.Injective (f.app W)) :
    Mono f where
  right_cancellation := by
    intro C g h e
    apply hom_ext
    intro W
    ext a
    exact hf W (congrArg (fun v : C ⟶ B => v.app W a) e)

private lemma epi_sections (f : A ⟶ B) (hf : ∀ W : X.Opens, Function.Surjective (f.app W)) :
    Epi f where
  left_cancellation := by
    intro C g h e
    apply hom_ext
    intro W
    ext a
    obtain ⟨b, rfl⟩ := hf W a
    exact congrArg (fun v : A ⟶ C => v.app W b) e

lemma supported_left (hs : S.ShortExact) :
    (S.map (supported V)).Exact ∧ Mono ((supported V).map S.f) := by
  have := hs.mono_f
  let T := S.map (supported V)
  let a := kernel.ι T.g ≫ incl V S.X₂
  have ha : a ≫ S.g = 0 := by
    rw [show a = _ from rfl, Category.assoc, ← supported_natural]
    exact (Category.assoc _ T.g _).symm.trans (by rw [kernel.condition, zero_comp])
  let b := hs.exact.lift a ha
  have he : b ≫ S.f = a := hs.exact.lift_f a ha
  have hb : b ≫ toOpen V S.X₁ = 0 := by
    let H := restrictFunctor V.ι ⋙ pushforward V.ι
    have : Mono (H.map S.f) := mono_sections _ fun W =>
      mono_app S.f (V.ι ''ᵁ (V.ι ⁻¹ᵁ W))
    rw [← cancel_mono (H.map S.f), Category.assoc, zero_comp]
    have e : toOpen V S.X₁ ≫ H.map S.f = S.f ≫ toOpen V S.X₂ :=
      ((restrictAdjunction V.ι).unit.naturality S.f).symm
    rw [e, ← Category.assoc, he]
    dsimp only [a,incl]
    rw [Category.assoc, kernel.condition, comp_zero]
  let c := kernel.lift (toOpen V S.X₁) b hb
  have hc : c ≫ T.f = kernel.ι T.g := by
    rw [← cancel_mono (incl V S.X₂), Category.assoc]
    change c ≫ (supported V).map S.f ≫ _ = a
    rw [supported_natural, ← Category.assoc]
    exact (congrArg (· ≫ S.f) (kernel.lift_ι _ _ _)).trans he
  constructor
  · rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero, ← hc, Category.assoc,
      cokernel.condition, comp_zero]
  · exact mono_of_mono_fac (supported_natural V S.f)

instance supported_limits : PreservesFiniteLimits (supported V) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr
    (fun _ h => supported_left V h)

variable [NoetherianSpace X]

/-- On a Noetherian space a flasque presentation lifts sections on *every*
open, including the complement of the support. -/
theorem flasque_lift (hs : S.ShortExact) (ha : Flasque S.X₁) (hb : Flasque S.X₂)
    (W : X.Opens) : Function.Surjective (S.g.app W) := by
  intro x
  have := hs.epi_g
  let g := (SheafOfModules.toSheaf X.ringCatSheaf).map S.g
  have hg := (TopCat.Sheaf.isLocallySurjective_iff_epi (X := X.toTopCat) g).mpr (forget_epi S.g)
  have h (p : W) : ∃ (U : X.Opens) (hU : U ≤ W), p.val ∈ U ∧
      ∃ y : Γ(S.X₂, U), S.g.app U y = raw S.X₃ hU x := by
    obtain ⟨U,hU,⟨y,hy⟩,hp⟩ := (TopCat.Presheaf.isLocallySurjective_iff g.hom).mp
      hg W x p.val p.property
    exact ⟨U,hU,hp,y,hy⟩
  choose U hu hp ht using h
  obtain ⟨s,hs'⟩ := (NoetherianSpace.isCompact (W : Set X)).elim_finite_subcover
    (fun i => (U i : Set X)) (fun i => (U i).isOpen)
    (fun p h => Set.mem_iUnion.mpr ⟨⟨p,h⟩,hp _⟩)
  let e := (Fintype.equivFin s).symm
  let T := fun i => U (e i)
  have hc : W ≤ iSup T := by
    intro p h
    obtain ⟨q,hq,hp'⟩ := Set.mem_iUnion₂.mp (hs' h)
    obtain ⟨k,hk⟩ := e.surjective ⟨q,hq⟩
    exact Opens.mem_iSup.mpr ⟨k,by unfold T; rw [hk]; exact hp'⟩
  exact global_lift (RingHom.id Γ(X, W)) T hs (flasque_exact _ _ ha) hb
    (fun i => hu _) hc x (fun i => ht _)

theorem flasque_quotient (hs : S.ShortExact) (ha : Flasque S.X₁) (hb : Flasque S.X₂) :
    Flasque S.X₃ := by
  intro W U e x
  obtain ⟨y, rfl⟩ := flasque_lift hs ha hb W x
  obtain ⟨z, rfl⟩ := hb e y
  exact ⟨S.g.app U z, raw_hom S.g (leOfHom e) z⟩

theorem supported_flasque_exact (hs : S.ShortExact) (ha : Flasque S.X₁) (hb : Flasque S.X₂) :
    (S.map (supported V)).ShortExact := by
  refine { exact := (supported_left V hs).1
           mono_f := (supported_left V hs).2
           epi_g := epi_sections ((supported V).map S.g) ?_ }
  intro W x
  let k : W ⊓ V ≤ W := inf_le_left
  obtain ⟨y,hy⟩ := flasque_lift hs ha hb W ((incl V S.X₃).app W x)
  have hz : S.g.app _ (raw S.X₂ k y) = 0 := by
    rw [← raw_hom, hy]
    exact incl_zero V S.X₃ W x
  obtain ⟨a,ha'⟩ := (exact_app hs _ _).mp hz
  obtain ⟨b,hb'⟩ := ha (homOfLE k) a
  have hu : raw S.X₂ k (y - S.f.app W b) = 0 := by
    rw [map_sub, raw_hom, show raw S.X₁ k b = a from hb', ha', sub_self]
  obtain ⟨u,hu'⟩ := (supported_sections V S.X₂ W _).mp hu
  refine ⟨u, mono_app (incl V S.X₃) _ ?_⟩
  rw [supported_apply, hu', map_sub, hy,
    (exact_app hs W _).mpr ⟨b,rfl⟩, sub_zero]

end IsoComm.V23.Support
