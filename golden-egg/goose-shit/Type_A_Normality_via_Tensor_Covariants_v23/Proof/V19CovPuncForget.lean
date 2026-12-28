import Proof.V19CovPuncScheme

/-!
# Test points of the ordered fibre are marked families
-/

noncomputable section
namespace IsoComm.V19.Hilb.Punctual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Hilb.Frame
open scoped Classical
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

variable {n m : ℕ} {k T B : Type} [Field k] [Algebra ℂ k]
    [CommRing T] [Algebra k T] [Algebra ℂ T] [IsScalarTower ℂ k T]
    (u : R n m →ₐ[ℂ] k)

abbrev prescribed (u : R n m →ₐ[ℂ] k) (T : Type) [CommRing T] [Algebra k T] :=
  structureK k T ≫ Global.contramap u

omit [IsScalarTower ℂ k T] in
lemma above_eq (F : Global.Points n m T) :
    above u F ↔ F.val ≫ Glued.hilbertChow n m = prescribed u T ≫ Glued.quotient n m := by
  rw [← cycle_eq,prescribed,structureK,Global.contramap,Glued.quotient,
    ← Spec.map_comp,← Spec.map_comp]
  constructor
  · exact fun h => congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext h))
  · intro h x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x

def forget (g : Test (reduced u) T) : Above u T :=
  ⟨⟨g.val ≫ forgetTest u ≫ Glued.pr₁ n m,by
      rw [Category.assoc,Category.assoc,pr₁_structure,← Category.assoc (forgetTest u),forgetTest_pr₂,Category.assoc,
        Global.contra_scal,← Category.assoc,g.property,structureK,Global.scal,Global.scal,
        ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext
        (RingHom.ext fun x => (IsScalarTower.algebraMap_apply ℂ k T x).symm))⟩, by
    rw [above_eq]
    dsimp only
    rw [Category.assoc,Category.assoc,Glued.pr₁_hilbertChow,← Category.assoc (forgetTest u),forgetTest_pr₂,Category.assoc,
      ← Category.assoc,g.property,prescribed,Category.assoc]⟩

lemma forget_injective : Function.Injective (forget u (T:=T)) := by
  intro g h e
  have ef : g.val ≫ forgetTest u ≫ Glued.pr₁ n m = h.val ≫ forgetTest u ≫ Glued.pr₁ n m :=
    congrArg (fun P => P.val.val) e
  apply Subtype.ext
  apply (cancel_mono (raw u).nilradical.subschemeι).mp
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc]
    exact g.property.trans h.property.symm
  · rw [Category.assoc,Category.assoc]
    change g.val ≫ forgetTest u = h.val ≫ forgetTest u
    apply (cancel_mono (Glued.joint n m)).mp
    apply pullback.hom_ext
    · simpa only [Category.assoc,Glued.joint_fst] using ef
    · rw [Category.assoc _ (Glued.joint n m),Category.assoc _ (Glued.joint n m),
        Glued.joint_snd,Category.assoc _ (forgetTest u),Category.assoc _ (forgetTest u),
        forgetTest_pr₂,← Category.assoc,g.property,← Category.assoc h.val,h.property]

variable [IsReduced T]

lemma forget_surjective : Function.Surjective (forget u (T:=T)) := by
  intro F
  let g := pullback.lift F.val.val (prescribed u T) ((above_eq u F.val).mp F.property)
  let y := IsClosedImmersion.lift (Glued.joint n m) g (by
    rw [Symmetric.ker_reduced]
    exact le_kernel g)
  have hy : y ≫ Glued.joint n m = g := IsClosedImmersion.lift_fac _ _ _
  have h₁ : y ≫ Glued.pr₁ n m = F.val.val := by
    rw [← Glued.joint_fst,← Category.assoc,hy]
    exact pullback.lift_fst _ _ _
  have h₂ : y ≫ Glued.pr₂ n m = prescribed u T := by
    rw [← Glued.joint_snd,← Category.assoc,hy]
    exact pullback.lift_snd _ _ _
  let z : Global.aff T ⟶ raw u := pullback.lift (structureK k T) y h₂.symm
  have hz : redLift z ≫ (reduced u).hom = structureK k T := by
    change redLift z ≫ (raw u).nilradical.subschemeι ≫ _ = _
    rw [redLift_fac_assoc]
    exact pullback.lift_fst _ _ _
  refine ⟨⟨redLift z,hz⟩,Subtype.ext (Subtype.ext ?_)⟩
  change redLift z ≫ forgetTest u ≫ Glued.pr₁ n m = F.val.val
  rw [forgetTest,Category.assoc,redLift_fac_assoc]
  dsimp only [z]
  rw [pullback.lift_snd_assoc,h₁]

def forgetEquiv (u : R n m →ₐ[ℂ] k) (T : Type) [CommRing T] [Algebra k T] [Algebra ℂ T]
    [IsScalarTower ℂ k T] [IsReduced T] : Test (reduced u) T ≃ Above u T :=
  Equiv.ofBijective (forget u) ⟨forget_injective u,forget_surjective u⟩

variable [CommRing B] [Algebra k B] [Algebra ℂ B] [IsScalarTower ℂ k B] [IsReduced B]

lemma forget_natural (F : Test (reduced u) T) (f : T →ₐ[k] B) :
    (forgetEquiv u B (restrict F f)).val =
      Global.pull (forgetEquiv u T F).val (f.restrictScalars ℂ) := by
  apply Subtype.ext
  exact Category.assoc (contra f) F.val (forgetTest u ≫ Glued.pr₁ n m)

end IsoComm.V19.Hilb.Punctual
