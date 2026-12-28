import Proof.StairRatchet
import Proof.StairSmall

/-!
# The inverted three-column case

The construction of layered determinants applies directly to the
exceptional first-wall profile. At degree zero the family of layers is empty.
-/
noncomputable section
namespace IsoComm.Chart.Stair.ModulePath

open Three

theorem three_cases_of_ratchet
    (h : ∀ {m d : ℕ} {x : Fin 3 → ℕ} {c : Fin m → Fin 3},
      0 < d → x 0 = 0 → x 2 < x 1 → (∀ i, degree c i = d) →
      ∃ (e : Fin d × Fin 3 ≃ Fin m) (k : Fin d → Fin 3 → ℕ) (V : Finset (Fin d)), Ratchet x c e k V) : ThreeCases := by
  rintro m d ⟨x,c⟩ hc hx hb
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · obtain ⟨e,he⟩ := layers x c hc
    refine realize_of_assignment e 0 x (color_one (fun l i => (he l i).1))
      (by rw [height_zero,zero_add]) ?_
    intro σ hs _
    exact (hs (funext fun l => Fin.elim0 l)).elim
  obtain ⟨e,k,V,hr⟩ := h hd hx hb hc
  exact hr.realize hx

end IsoComm.Chart.Stair.ModulePath
