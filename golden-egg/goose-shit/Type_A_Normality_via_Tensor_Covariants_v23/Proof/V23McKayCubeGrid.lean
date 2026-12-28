import Proof.V23McKayCube

/-! # The double complex of a Čech presentation of Hom -/

noncomputable section
namespace IsoComm.V23.McKay.HomCube
open CategoryTheory IsoComm.V19 IsoComm.V19.Cx IsoComm.V19.Cech.Direct
set_option maxHeartbeats 570000

variable {C : Type 1} [Category.{0} C] [Abelian C] {T : C} {t : ℕ}
  (H : HomCube T t) {M N P : C} (I : InjectiveResolution M)

def evaluate (X : C) : (H.cube X).Term 0 ≃ₗ[ℤ] (H.cube X).obj ∅ :=
  LinearEquiv.ofBijective (LinearMap.proj (initial t)) (by
    constructor
    · intro x y hxy
      funext D
      rw [initial_unique D]
      exact hxy
    · intro z
      let x (D : Cell t 0) : (H.cube X).obj D.val := by rw [initial_unique D]; exact z
      exact ⟨x,rfl⟩)

def aug (X : C) : (T ⟶ X) ≃ₗ[ℤ] (H.cube X).Term 0 :=
  (H.empty X).trans (H.evaluate X).symm

lemma aug_map (f : M ⟶ N) (x : T ⟶ M) :
    (H.map f).degree 0 (H.aug M x) = H.aug N (x ≫ f) := by
  apply (H.evaluate N).injective
  change (H.map f).app ∅ (H.evaluate M (H.aug M x)) = H.evaluate N (H.aug N (x ≫ f))
  simp only [aug,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,H.empty_map]

lemma act_comp (f : M ⟶ N) (g : N ⟶ P) (i : ℕ) (x : (H.cube M).Term i) :
    (H.map g).degree i ((H.map f).degree i x) =
      (H.map (f ≫ g)).degree i x := funext fun _ => H.comp f g _ _

lemma act_zero (i : ℕ) (x : (H.cube M).Term i) :
    (H.map (0 : M ⟶ N)).degree i x = 0 := funext fun _ => H.zero M N _ _

def grid : Grid ℤ where
  X i j := ModuleCat.of ℤ ((H.cube (I.cocomplex.X j)).Term (i+1))
  h i j := (H.cube (I.cocomplex.X j)).d (i+1)
  v i j := (-1 : ℤ)^i • (H.map (I.cocomplex.d j (j+1))).degree (i+1)
  hh i j := (H.cube (I.cocomplex.X j)).d_d (i+1)
  vv i j x := by
    simp only [LinearMap.smul_apply,LinearMap.restrictScalars_apply,map_zsmul,H.act_comp,HomologicalComplex.d_comp_d,
      H.act_zero,smul_zero]
  hv i j x := by
    simp only [LinearMap.smul_apply,LinearMap.restrictScalars_apply,map_zsmul,Cube.Hom.comm,pow_succ,mul_neg,mul_one,
      neg_smul,LinearMap.neg_apply,add_neg_cancel]

lemma horizontal : (H.grid I).RowExact :=
  fun i j x hx => H.exact (I.cocomplex.X j) (i+1) x hx

lemma vertical (ha : H.Acyclic I) : (H.grid I).swap.RowExact := by
  intro j i (x : (H.cube (I.cocomplex.X (j+1))).Term (i+1)) hx
  let V := fun j => (H.cube (I.cocomplex.X j)).Term (i+1)
  let d := fun j => (H.map (I.cocomplex.d j (j+1))).degree (i+1)
  change (-1:ℤ)^i • d (j+1) x = 0 at hx
  have h : d (j+1) x = 0 := by
    rw [← sign_twice (R:=ℤ) i (d (j+1) x),hx,smul_zero]
  have hx' (D : Cell t (i+1)) : ∃ z : (H.cube (I.cocomplex.X j)).obj D.val,
      (H.map (I.cocomplex.d j (j+1))).app D.val z = x D :=
    (ha.higher D.val (Finset.card_pos.mp (by rw [D.property]; omega)) j (x D)).mp
      (congrFun h D)
  choose z hz using hx'
  have hz' : d j z = x := funext hz
  refine ⟨(-1:ℤ)^i • (z : V j),?_⟩
  change (-1:ℤ)^i • d j ((-1:ℤ)^i • z) = x
  rw [map_zsmul,hz',sign_twice]

def homComplex (T : C) : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ (T ⟶ I.cocomplex.X n))
    (fun n => ModuleCat.ofHom (Preadditive.rightComp T (I.cocomplex.d n (n+1))).toIntLinearMap)
    (fun n => by
      ext f
      change (f ≫ I.cocomplex.d n (n+1)) ≫ I.cocomplex.d (n+1) (n+2) = 0
      simp)

def cech (X : C) : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℤ ((H.cube X).Term (n+1)))
    (fun n => ModuleCat.ofHom ((H.cube X).d (n+1)))
    (fun n => ModuleCat.hom_ext (LinearMap.ext ((H.cube X).d_d (n+1))))

end IsoComm.V23.McKay.HomCube
