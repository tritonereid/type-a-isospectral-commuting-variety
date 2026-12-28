import Proof.StairExpansion
import Proof.StairLayers
import Proof.StairOrder

/-!
# Support of the layered determinant product

Retain only the permutations avoiding the forbidden columns, then
reindex the sum by pairs of exponent vectors and colourings. Distinct
assignments within layers have distinct colourings.
-/
noncomputable section
namespace IsoComm.Chart.Stair
open MvPolynomial
variable {n d m : ℕ}

def allowed (B : Fin m → Finset (Fin n)) (g : Fin m → Fin n) : Prop :=
  ∀ t, g t ∉ B t

theorem realize_of_assignment {x : Fin n → ℕ} {c : Fin m → Fin n}
    (e : Fin d × Fin n ≃ Fin m) (k : Fin m → ℕ) (base : Fin n → ℕ)
    (he : color e 1 = c) (hx : height e k 1 + base = x)
    (hp : ∀ σ : Assign n d, σ ≠ 1 → allowed (blockers x c) (color e σ) →
      Lower (height e k σ + base, color e σ) (x,c)) :
    Realize d (x,c) := by
  classical
  let B := blockers x c
  let T := Finset.univ.filter (fun σ : Assign n d => allowed B (color e σ))
  let I : Assign n d → Idx n m := fun σ => (height e k σ + base, color e σ)
  let J (σ : Assign n d) := C (sign σ) * factor B (color e σ)
  have hi : Function.Injective I := fun _ _ h => color_injective e (congrArg Prod.snd h)
  let F := Function.extend I J 0
  have hF (σ) : F (I σ) = J σ := hi.extend_apply _ _ _
  have h1 : I 1 = (x,c) := Prod.ext hx he
  have hm : (1 : Assign n d) ∈ T := by simp [T,allowed,B,he]
  refine ⟨T.image I,F,Finset.mem_image.mpr ⟨1,hm,h1⟩,?_,?_,?_,?_⟩
  · intro z hz i
    obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hz
    exact degree_color e σ i
  · intro z hz hz'
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hz
    exact hp σ (fun h => hz' ((congrArg I h).trans h1)) (Finset.mem_filter.mp hσ).2
  · change F (x,c) = factor B c
    rw [← h1,hF]
    simp [J,he]
  · rw [poly,Finset.sum_image hi.injOn]
    simp only [hF]
    convert expansion e k B base using 1
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro σ hσ hn
    have hx : ¬ allowed B (color e σ) := fun h => hn (Finset.mem_filter.mpr ⟨hσ,h⟩)
    obtain ⟨t,ht⟩ := not_forall.mp hx
    simp [J,factor_eq_zero (not_not.mp ht)]

lemma height_zero (e : Fin d × Fin n ≃ Fin m) (σ : Assign n d) : height e 0 σ = 0 := by
  funext i; simp [height]

lemma Ht_mono_time (x : Fin n → ℕ) (c : Fin m → Fin n) (j : Fin n) :
    Monotone (fun t => Ht x c t j) := by
  intro s t h
  refine Nat.add_le_add_left (Finset.card_le_card ?_) _
  intro k hk
  obtain ⟨hu,hl,he⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hu,hl.trans_le h,he⟩

/-- At a first discrepancy the new label has not yet used this layer. -/
lemma later_step {e : Fin d × Fin n ≃ Fin m} {c : Fin m → Fin n}
    (he : ∀ l i, c (e (l,i)) = i) (σ : Assign n d) (l : Fin d) (i : Fin n)
    (hpre : ∀ u < e (l,i), color e σ u = c u) : e (l,i) ≤ e (l,σ l i) := by
  by_contra! hl
  have hj := hpre _ hl
  rw [color_apply,he] at hj
  exact hl.ne (by rw [(σ l).injective hj])

lemma first_changed {c g : Fin m → Fin n} (hne : g ≠ c) :
    ∃ t, (∀ u < t, g u = c u) ∧ g t ≠ c t := by
  let S := Finset.univ.filter fun t => g t ≠ c t
  have hs : S.Nonempty := by
    obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  refine ⟨S.min' hs,fun u hu => ?_,(Finset.mem_filter.mp (S.min'_mem hs)).2⟩
  by_contra hn
  exact hu.not_ge (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u,hn⟩))

end IsoComm.Chart.Stair
