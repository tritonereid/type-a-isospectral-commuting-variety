import Proof.V23McKayCubeGrid
import Proof.V23McKayExactHom

/-! # Two augmentations for the Čech presentation and vanishing of Ext -/

noncomputable section
namespace IsoComm.V23.McKay.HomCube
open CategoryTheory IsoComm.V19 IsoComm.V19.Cx IsoComm.V19.Cech.Direct
set_option maxHeartbeats 590000

variable {C : Type 1} [Category.{0} C] [Abelian C] {T : C} {t : ℕ}
  (H : HomCube T t) {M : C} (I : InjectiveResolution M)

lemma hom_d (j : ℕ) (f : T ⟶ I.cocomplex.X j) :
    (homComplex I T).d j (j+1) f = f ≫ I.cocomplex.d j (j+1) := by
  dsimp only [homComplex,CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

lemma cech_d (j : ℕ) (x : (H.cube M).Term (j+1)) :
    (H.cech M).d j (j+1) x = (H.cube M).d (j+1) x := by
  dsimp only [cech,CochainComplex.of]
  rw [CochainComplex.of_d]
  rfl

def homEdge : Grid.Edge (homComplex I T) (H.grid I) where
  app j := (AddMonoidHom.mk' (fun x : T ⟶ I.cocomplex.X j =>
    (H.cube (I.cocomplex.X j)).d 0 (H.aug _ x)) (fun x y => by rw [map_add,map_add])).toIntLinearMap
  cycle j x := (H.cube (I.cocomplex.X j)).d_d 0 _
  comm j (x : T ⟶ I.cocomplex.X j) := by
    let f := I.cocomplex.d j (j+1)
    change (-1:ℤ)^0 • (H.map f).degree 1
        ((H.cube _).d 0 (H.aug _ x)) =
      (H.cube _).d 0 (H.aug _ ((homComplex I T).d j (j+1) x))
    rw [pow_zero,one_smul,← Cube.Hom.comm,H.aug_map,hom_d]

theorem hom_quasi : QuasiIso (H.homEdge I).inclusion := by
  apply Grid.Edge.quasi
  · intro j x hx
    obtain ⟨z,hz⟩ := H.exact (I.cocomplex.X j) 0 x hx
    obtain ⟨y,rfl⟩ := (H.aug _).surjective z
    exact ⟨y,hz⟩
  · intro j
    exact (H.inj _).comp (H.aug _).injective
  · exact H.horizontal I

def cechEdge : Grid.Edge (H.cech M) (H.grid I).swap where
  app i := (AddMonoidHom.mk' (fun x : (H.cube M).Term (i+1) =>
    (H.map (I.ι.f 0)).degree (i+1) x) (fun x y => map_add _ x y)).toIntLinearMap
  cycle i x := by
    change (-1:ℤ)^i • (H.map (I.cocomplex.d 0 1)).degree (i+1)
      ((H.map (I.ι.f 0)).degree (i+1) x) = 0
    erw [H.act_comp,I.ι_f_zero_comp_complex_d,H.act_zero,smul_zero]
  comm i (x : (H.cube M).Term (i+1)) := by
    exact ((H.map (I.ι.f 0)).comm (i+1) x).trans
      (congrArg ((H.map (I.ι.f 0)).degree (i+2)) (H.cech_d i x).symm)

abbrev fromCech : H.cech M ⟶ (H.grid I).total :=
  (H.cechEdge I).inclusion ≫ (H.grid I).swapIso.hom

theorem cech_quasi (ha : H.Acyclic I) : QuasiIso (H.fromCech I) := by
  have : QuasiIso (H.cechEdge I).inclusion := by
    apply Grid.Edge.quasi
    · intro i (x : (H.cube (I.cocomplex.X 0)).Term (i+1)) hx
      let d := (H.map (I.cocomplex.d 0 1)).degree (i+1)
      change (-1:ℤ)^i • d x = 0 at hx
      have h : d x = 0 := by rw [← sign_twice (R:=ℤ) i (d x),hx,smul_zero]
      have he (D : Cell t (i+1)) : ∃ z : (H.cube M).obj D.val,
          (H.map (I.ι.f 0)).app D.val z = x D :=
        (ha.start D.val (Finset.card_pos.mp (by rw [D.property]; omega)) (x D)).mp
          (congrFun h D)
      choose z hz using he
      exact ⟨z,funext hz⟩
    · intro i x y hxy
      funext D
      exact ha.mono D.val (Finset.card_pos.mp (by rw [D.property]; omega)) (congrFun hxy D)
    · exact H.vertical I ha
  unfold fromCech
  infer_instance

lemma positive (h : H.PositiveExact M) (i : ℕ) : (H.cech M).ExactAt (i+1) := by
  rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+2) (by simp) (by simp)]
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := h i x ((H.cech_d (i+1) x).symm.trans hx)
    exact ⟨y,(H.cech_d i y).trans hy⟩
  · rintro ⟨y,rfl⟩
    exact congrArg (fun g => g y) ((H.cech M).d_comp_d i (i+1) (i+2))

theorem vanishing [HasExt.{0} C] (ha : H.Acyclic I) (h : H.PositiveExact M)
    (n : ℕ) (hn : 0 < n) : Subsingleton (Abelian.Ext.{0} T M n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := H.cech_quasi I ha
  have := H.hom_quasi I
  have e := (exactAt_iff_of_quasiIsoAt (H.homEdge I).inclusion (i+1)).mpr
    ((exactAt_iff_of_quasiIsoAt (H.fromCech I) (i+1)).mp (H.positive h i))
  rw [HomologicalComplex.exactAt_iff' _ i (i+1) (i+2) (by simp) (by simp)] at e
  apply Chain.ext_vanish T I i
  intro f hf
  obtain ⟨g,hg⟩ := ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp e f).mp
    ((hom_d I (i+1) f).trans hf)
  exact ⟨g,(hom_d I i g).symm.trans hg⟩

end IsoComm.V23.McKay.HomCube
