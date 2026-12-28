import Proof.V23GeometricLocalAffine
import Proof.V23GeometricDual
import Proof.V23AtlasCover

/-! # Acyclicity of the nonempty affine columns for a finite projective source -/

noncomputable section
namespace IsoComm.V19.Hilb.Geometric
open AlgebraicGeometry CategoryTheory
open Scheme.Modules Cech.Direct IsoComm.V19.Hilb.Affine Glued Smooth
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

lemma projective_exact {A E L M N : Type} [CommRing A]
    [AddCommGroup E] [Module A E] [Module.Projective A E]
    [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : L →ₗ[A] M) (g : M →ₗ[A] N) (h : Function.Exact f g)
    (x : E →ₗ[A] M) : g.comp x = 0 ↔ ∃ y : E →ₗ[A] L, f.comp y = x := by
  constructor
  · intro hx
    have he (z : E) : x z ∈ LinearMap.range f :=
      (h (x z)).mp (DFunLike.congr_fun hx z)
    obtain ⟨y,hy⟩ := Module.projective_lifting_property f.rangeRestrict
      (x.codRestrict (LinearMap.range f) he) (by
        rintro ⟨_,z,rfl⟩
        exact ⟨z,rfl⟩)
    exact ⟨y,LinearMap.ext fun z => congrArg Subtype.val (DFunLike.congr_fun hy z)⟩
  · rintro ⟨y,rfl⟩
    exact LinearMap.ext fun z => (h _).mpr ⟨y z,rfl⟩

namespace Local
variable {X : Scheme.{0}} {R : CommRingCat.{0}} {T L M N : X.Modules}
    [T.IsQuasicoherent] (a : Spec R ⟶ X) [IsOpenImmersion a]
    {U : X.Opens} (h : U = a ''ᵁ ⊤)

omit [T.IsQuasicoherent] in
lemma post_injective (f : L ⟶ M) [Mono f] :
    Function.Injective (post (T:=T) (U:=U) f) := by
  intro x y e
  apply ext
  intro V hV z
  exact mono_app f V (congrArg (fun k => app k hV z) e)

include h in
lemma post_exact [Module.Projective R (Sec a T)] (f : L ⟶ M) (g : M ⟶ N)
    (hex : Function.Exact (f.app (a ''ᵁ ⊤)) (g.app (a ''ᵁ ⊤))) :
    Function.Exact (post (T:=T) (U:=U) f) (post g) := by
  intro x
  change post g x = 0 ↔ ∃ y, post f y = x
  rw [← (read (T:=T) (M:=N) a h).injective.eq_iff,read_post,map_zero]
  rw [projective_exact (sectionsMap f a) (sectionsMap g a) hex]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (read (T:=T) (M:=L) a h).surjective y
    refine ⟨z,(read a h).injective ?_⟩
    rw [read_post,hy]
  · rintro ⟨y,rfl⟩
    exact ⟨_,(read_post a h f y).symm⟩

end Local

variable {n m : ℕ} {S : Finset (Fin (count n m))}

lemma dual_projective (hS : S.Nonempty) :
    Module.Projective (A S) (Sec (baseMap S hS) (dualBundle n m)) := by
  have := Procesi.finite hS
  have := Procesi.projective hS
  exact Module.Projective.of_equiv' (dualChart hS).symm

abbrev baseFace (S : Finset (Fin (count n m))) := face ⊤ (bAtlas n m).opens S

lemma baseFace_eq (hS : S.Nonempty) : baseFace S = baseMap S hS ''ᵁ ⊤ :=
  (bAtlas n m).face_chart S hS

variable {M : (Glued.base n m).Modules} (I : InjectiveResolution M)

theorem column_start (hS : S.Nonempty) :
    Function.Exact (Local.post (T:=dualBundle n m) (U:=baseFace S) (I.ι.f 0))
      (Local.post (I.cocomplex.d 0 1)) := by
  have := dual_projective hS
  exact Local.post_exact (baseMap S hS) (baseFace_eq hS) _ _ (exact_zero I _)

theorem column_higher [M.IsQuasicoherent] (hS : S.Nonempty) (d : ℕ) :
    Function.Exact (Local.post (T:=dualBundle n m) (U:=baseFace S) (I.cocomplex.d d (d+1)))
      (Local.post (I.cocomplex.d (d+1) (d+2))) := by
  have := dual_projective hS
  have h : IsAffineOpen (baseMap S hS ''ᵁ ⊤) :=
    (baseFace_eq hS) ▸ (bAtlas n m).affine_faces S hS
  exact Local.post_exact (baseMap S hS) (baseFace_eq hS) _ _ (exact_affine I _ h d)

end IsoComm.V19.Hilb.Geometric
