import Proof.StairLift

/-!
# Triangular reduction inside one monotone initial level

For a maximal chronological word, take the minimal vanishing factor on
each diagonal. The determinant attaining these factors at the word has a
signed lift over the entire level, even after arbitrary multiplication
by a polynomial in the second coordinates.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial

variable {n m d : ℕ} {x : Fin n → ℕ}
  {c : Fin m → Fin n} {e : Fin d × Fin n ≃ Fin m}

def decorate (B : Fin m → Finset (Fin n)) : Both n m :=
  ∏ t, ∏ j ∈ B t, (X (.inr t) - X (.inl j))

lemma decorate_eval (B : Fin m → Finset (Fin n)) (g : Fin m → Fin n) :
    rename (Sum.elim id g) (decorate B) = factor B g := by
  simp [decorate,factor]

lemma lower_of_weight (hd : 0 < d) (hc : ∀ i, degree c i = d) (hx : Monotone x)
    (he : ∀ l i, c (e (l,i)) = i ∧ Ht x c (e (l,i)).val i % d = l.val)
    (σ : Assign n d) (hs : σ ≠ 1) (ha : allowed (blockers x c) (color e σ)) :
    Lower (height e (weight d x c) σ, color e σ) (x,c) := by
  have he' (l i) := (he l i).1
  have ht := weight_total x hd hc he'
  by_cases hh : ∀ l j, weight d x c (e (l,(σ l).symm j)) = weight d x c (e (l,j))
  · have hh' : height e (weight d x c) σ = x := by
      refine Eq.trans ?_ ht
      exact funext fun j => Finset.sum_congr rfl fun l _ => hh l j
    rw [hh']
    apply lower_of_levels he' σ hs ha
    intro l i
    have hu := hh l (σ l i)
    rw [Equiv.symm_apply_apply] at hu
    rw [← level_identity he,← level_identity he,← hu]
  · left
    have hb := before_of_monotone (e:=e) (weight d x c)
      (fun l _ _ h => weight_mono hc he l (hx h)) σ hh
    rwa [ht] at hb

theorem top_term {a : Idx n m} (hd : 0 < d)
    (hc : ∀ i, degree a.2 i = d) (hx : Monotone a.1) :
    ∃ (S : Finset (Idx n m)) (F : Idx n m → Y n), a ∈ S ∧
      (∀ z ∈ S, ∀ i, degree z.2 i = d) ∧ (∀ z ∈ S, z ≠ a → Lower z a) ∧
      F a = factor (blockers a.1 a.2) a.2 ∧ Generated d (poly S F) ∧
      ∀ p : Y n, Lift d a.1 (poly S F * rename yVar p) := by
  classical
  obtain ⟨x,c⟩ := a
  obtain ⟨e,he⟩ := layers x c hc
  have he' (l i) := (he l i).1
  have hc' := color_one he'
  let B := blockers x c
  let k := weight d x c
  let T := Finset.univ.filter (fun σ : Assign n d => allowed B (color e σ))
  let I : Assign n d → Idx n m := fun σ => (height e k σ, color e σ)
  let J (σ : Assign n d) := C (sign σ) * factor B (color e σ)
  have hi : Function.Injective I := fun _ _ h => color_injective e (congrArg Prod.snd h)
  let F := Function.extend I J 0
  have hF (σ) : F (I σ) = J σ := hi.extend_apply _ _ _
  have h1 : I 1 = (x,c) := Prod.ext (weight_total x hd hc he') hc'
  have hm : (1 : Assign n d) ∈ T := by simp [T,allowed,B,hc']
  refine ⟨T.image I,F,Finset.mem_image.mpr ⟨1,hm,h1⟩,?_,?_,?_,?_⟩
  · intro z hz i
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
    exact degree_color e σ i
  · intro z hz hz'
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hz
    exact lower_of_weight hd hc hx he σ (fun h => hz' ((congrArg I h).trans h1))
      (Finset.mem_filter.mp hσ).2
  · change F (x,c) = factor B c
    rw [← h1,hF]
    simp [J,hc']
  · have heq : poly (T.image I) F = pack e k (decorate B) := by
      rw [poly,Finset.sum_image hi.injOn,pack]
      simp only [hF,decorate_eval]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro σ hσ hn
      have hh : ¬ allowed B (color e σ) := fun h => hn (Finset.mem_filter.mpr ⟨hσ,h⟩)
      obtain ⟨t,ht⟩ := not_forall.mp hh
      simp [J,factor_eq_zero (not_not.mp ht)]
    rw [heq]
    refine ⟨pack_generated ..,fun p => ?_⟩
    rw [← pack_mul]
    exact lift_pack hd hc hx he _

end IsoComm.Chart.Stair
