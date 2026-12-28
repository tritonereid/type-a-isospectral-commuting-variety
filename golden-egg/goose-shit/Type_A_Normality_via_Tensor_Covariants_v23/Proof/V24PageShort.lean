import Proof.V24PageCut

/-! # The graded pieces of the filtration are the terms placed in their degrees -/

noncomputable section
namespace IsoComm.V23.Page.Cut
open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A] (K : CochainComplex A ℤ)

variable (p : ℤ)

abbrev term := (single A (.up ℤ) p).obj (K.X p)

def project : piece K p ⟶ term K p :=
  mkHomToSingle ((inc K p).f p) fun i hi => by
    change i+1 = p at hi
    exact (piece_zero K (a:=i) (p:=p) (by omega)).eq_of_src _ _

instance : IsIso ((project K p).f p) := by
  rw [project,mkHomToSingle_f]
  have := inc_iso K (p:=p) le_rfl
  infer_instance

abbrev step : piece K (p+1) ⟶ piece K p := inclusion K (by omega)

lemma next_project : step K p ≫ project K p = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases h : i = p
  · subst i
    exact (piece_zero K (p:=p+1) (a:=p) (by omega)).eq_of_src _ _
  · exact (isZero_single_obj_X (.up ℤ) p (K.X p) i h).eq_of_tgt _ _

abbrev sequence : ShortComplex (CochainComplex A ℤ) :=
  .mk (step K p) (project K p) (next_project K p)

lemma shortExact : (sequence K p).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  let S := (sequence K p).map (eval A (.up ℤ) i)
  have : Mono S.f := mono_of_mono_fac (toF_inc K (p:=p) (q:=p+1) (by omega) i)
  by_cases hi : i = p
  · subst i
    have : IsIso S.g := by change IsIso ((project K p).f p); infer_instance
    have hz : IsZero S.X₁ := piece_zero K (p:=p+1) (a:=p) (by omega)
    exact ShortComplex.ShortExact.mk ((S.exact_iff_mono (hz.eq_of_src _ _)).mpr inferInstance)
  · have hz : IsZero S.X₃ := isZero_single_obj_X (.up ℤ) p (K.X p) i hi
    have : Epi S.g := hz.epi _
    have : Epi S.f := by
      by_cases h : i < p
      · exact (piece_zero K h).epi _
      · have : IsIso S.f := iso_f K (p:=p) (q:=p+1) (by omega) (a:=i) (by omega)
        infer_instance
    exact ShortComplex.ShortExact.mk ((S.exact_iff_epi (hz.eq_of_tgt _ _)).mpr inferInstance)

variable {K} {L : CochainComplex A ℤ} (f : K ⟶ L)

abbrev termMap : term K p ⟶ term L p := (single A (.up ℤ) p).map (f.f p)

lemma project_nat : map f p ≫ project L p = project K p ≫ termMap p f := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases h : i = p
  · subst i
    simp only [comp_f,project,mkHomToSingle_f,termMap,single_map_f_self,Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← Category.assoc]
    have e : (map f p).f p ≫ (inc L p).f p = (inc K p).f p ≫ f.f p :=
      congrArg (fun g => g.f p) (inc_nat f p)
    rw [e,Category.assoc]
  · exact (isZero_single_obj_X (.up ℤ) p (L.X p) i h).eq_of_tgt _ _

def sequenceMap : sequence K p ⟶ sequence L p where
  τ₁ := map f (p+1)
  τ₂ := map f p
  τ₃ := termMap p f
  comm₁₂ := to_nat f (by omega)
  comm₂₃ := project_nat p f

end IsoComm.V23.Page.Cut
