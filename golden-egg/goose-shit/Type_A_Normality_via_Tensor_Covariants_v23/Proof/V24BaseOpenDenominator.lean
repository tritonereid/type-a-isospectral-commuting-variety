import Proof.V24BaseOpenRow

/-!
# Simultaneous denominators in the evaluation cube

At every prime a product of coordinate differences removes all words
incompatible with the residue classes. It works simultaneously on
every positive-degree face and on all copies of the diagonal ideal.
-/

noncomputable section
namespace IsoComm.V23.BaseOpen
open CategoryTheory CategoryTheory.Limits DerivedCategory CategoryTheory.Pretriangulated
open scoped Classical
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 97000
open AlgebraicGeometry Scheme.Modules
open V19 V19.Cx V19.Hilb V19.Hilb.Incidence
open V19.Hilb.Compare Coloring
variable {n m : ℕ}
variable {x : Point n m} {b : R n m} {k : Fin m} {i : Fin n}

def Good (x : Point n m) (b : R n m) : Prop :=
  ∀ (c : Labels n m) (D), Valid D c → ¬Matches x.asIdeal c → ev c b = 0

theorem denominator (x : Point n m) : ∃ b ∈ x.asIdeal.primeCompl, Good x b :=
  V19.Cx.Symm.good_denominator x.asIdeal

theorem kill_face (hb : Good x b) (D : Finset (Fin m))
    (hd : ¬ D ⊆ (pattern x).hits) (a : Face n D) : b • a = 0 := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ a
  rw [← _root_.map_smul,pack_eq_zero]
  intro c hc t
  rw [entry_smul,hb c D hc (fun hm => hd (hm.subset_hits hc)),zero_mul]

theorem kill_term (hb : Good x b) {d : ℕ} (hd : (pattern x).hits.card < d)
    (a : term n m d) : b • a = 0 := by
  funext D
  exact kill_face hb D.val (fun hs => hd.not_ge (D.property ▸ Finset.card_le_card hs)) (a D)

lemma kill_other (hb : Good x b) (h : x ∈ isolated k i)
    {l : Fin m} (hl : l ≠ k) (a : Face n {l}) : b • a = 0 := by
  apply kill_face hb
  exact fun hs => hl (Finset.mem_singleton.mp ((hits_isolated h)
    (hs (Finset.mem_singleton_self _))))

theorem kill_active (hb : Good x b) (h : x ∈ isolated k i)
    (a : Face n {k}) (ha : active k i a = 0) : b • a = 0 := by
  obtain ⟨F,rfl⟩ := pack_surjective _ _ a
  rw [active_pack] at ha
  rw [← _root_.map_smul,pack_eq_zero,rel_single]
  intro σ j
  rw [Pi.smul_apply,smul_eq_mul,map_mul]
  by_cases hm : Matches x.asIdeal (label k j)
  · obtain ⟨_,rfl⟩ := (mem_isolated x k i).mp h k j ((matches_single k j x).mp hm)
    have hσ : F σ ∈ diag k j := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun ha σ)
    rw [(mem_diag _ _).mp hσ,mul_zero]
  · rw [hb _ _ (valid_label k j) hm,zero_mul]

theorem kill_kernel (hb : Good x b) (h : x ∈ isolated k i)
    (a : term n m 1) (ha : readOne k i a = 0) : b • a = 0 := by
  funext E
  obtain ⟨l,rfl⟩ := only_single E
  by_cases hl : l = k
  · subst l
    exact kill_active hb h (a (oneIndex k)) ha
  · exact kill_other hb h hl (a (oneIndex l))

theorem to_union (hb : Good x b) (h : x ∈ isolated k i) {a : R n m}
    (ha : a ∈ diag k i) : b * a ∈ unionIdeal n m := by
  apply mem_union.mpr
  intro l j
  rw [map_mul]
  by_cases hm : Matches x.asIdeal (label l j)
  · obtain ⟨rfl,rfl⟩ := (mem_isolated x k i).mp h l j ((matches_single l j x).mp hm)
    rw [(mem_diag _ _).mp ha,mul_zero]
  · rw [hb _ _ (valid_label l j) hm,zero_mul]

theorem in_union (hb : Good x b) (h : x ∈ clear n m) : b ∈ unionIdeal n m :=
  mem_union.mpr fun l j => hb _ _ (valid_label l j) fun hm =>
    (mem_clear x).mp h l j ((matches_single l j x).mp hm)


end IsoComm.V23.BaseOpen
