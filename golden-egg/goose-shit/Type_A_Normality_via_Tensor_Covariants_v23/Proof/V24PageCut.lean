import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-! # The decreasing filtration by terms of an actual cochain complex -/

noncomputable section
namespace IsoComm.V23.Page.Cut
open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe v u
variable {A : Type u} [Category.{v} A] [Abelian A] (K : CochainComplex A ℤ)

abbrev piece (p : ℤ) : CochainComplex A ℤ := K.stupidTrunc (embeddingUpIntGE p)
abbrev inc (p : ℤ) : piece K p ⟶ K := K.ιStupidTrunc (embeddingUpIntGE p)

variable {p q t a : ℤ}

lemma inc_iso (ha : p ≤ a) : IsIso ((inc K p).f a) :=
  K.isIso_ιStupidTrunc_f _ (i:=(a-p).natAbs) (by
    dsimp
    rw [Int.natAbs_of_nonneg (by omega),add_sub_cancel])

lemma piece_zero (ha : a < p) : IsZero ((piece K p).X a) :=
  (piece K p).isZero_of_isStrictlyGE p a ha

def toF (p q a : ℤ) : (piece K q).X a ⟶ (piece K p).X a :=
  if h : p ≤ a then
    have := inc_iso K h
    (inc K q).f a ≫ inv ((inc K p).f a)
  else 0

lemma toF_inc (hpq : p ≤ q) (a : ℤ) : toF K p q a ≫ (inc K p).f a = (inc K q).f a := by
  by_cases ha : p ≤ a
  · have := inc_iso K ha
    simp only [toF,dite_eq_left ha,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  · exact (piece_zero K (p:=q) (a:=a) (by omega)).eq_of_src _ _

def inclusion (hpq : p ≤ q) : piece K q ⟶ piece K p where
  f := toF K p q
  comm' i j _ := by
    rw [← cancel_mono ((inc K p).f j),Category.assoc,Category.assoc,← (inc K p).comm,
      ← Category.assoc,toF_inc K hpq,toF_inc K hpq,(inc K q).comm]

@[reassoc]
lemma to_inc (hpq : p ≤ q) : inclusion K hpq ≫ inc K p = inc K q := by
  ext i
  exact toF_inc K hpq i

lemma to_self (p : ℤ) : inclusion K (p:=p) le_rfl = 𝟙 _ := by
  rw [← cancel_mono (inc K p),to_inc,Category.id_comp]

lemma to_comp (hpq : p ≤ q) (hqt : q ≤ t) :
    inclusion K hqt ≫ inclusion K hpq = inclusion K (hpq.trans hqt) := by
  rw [← cancel_mono (inc K p),Category.assoc,to_inc,to_inc,to_inc]

lemma iso_f (hpq : p ≤ q) (ha : q ≤ a) : IsIso ((inclusion K hpq).f a) := by
  have := inc_iso K ha
  have := inc_iso K (hpq.trans ha)
  exact IsIso.of_isIso_fac_right (toF_inc K hpq a)

lemma inc_full [K.IsStrictlyGE 0] (hp : p ≤ 0) : IsIso (inc K p) := by
  have : K.IsStrictlyGE p := K.isStrictlyGE_of_ge p 0 hp
  infer_instance

lemma iso_full [K.IsStrictlyGE 0] (hpq : p ≤ q) (hq : q ≤ 0) : IsIso (inclusion K hpq) := by
  have := inc_full K hq
  have := inc_full K (hpq.trans hq)
  exact IsIso.of_isIso_fac_right (to_inc K hpq)

lemma piece_empty {m : ℤ} [K.IsStrictlyLE m] (hm : m < p) : IsZero (piece K p) := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  by_cases hi : i < p
  · exact (piece_zero K hi).eq_of_src _ _
  · have := inc_iso K (p:=p) (a:=i) (by omega)
    exact ((K.isZero_of_isStrictlyLE m i (by omega)).of_iso
      (asIso ((inc K p).f i))).eq_of_src _ _

variable {K} {L : CochainComplex A ℤ} (f : K ⟶ L)
abbrev map (p : ℤ) : piece K p ⟶ piece L p := stupidTruncMap f (embeddingUpIntGE p)

lemma inc_nat (p : ℤ) : map f p ≫ inc L p = inc K p ≫ f :=
  ιStupidTrunc_naturality f _

lemma to_nat (hpq : p ≤ q) : map f q ≫ inclusion L hpq = inclusion K hpq ≫ map f p := by
  rw [← cancel_mono (inc L p),Category.assoc,Category.assoc,to_inc,inc_nat,inc_nat,to_inc_assoc]

end IsoComm.V23.Page.Cut
