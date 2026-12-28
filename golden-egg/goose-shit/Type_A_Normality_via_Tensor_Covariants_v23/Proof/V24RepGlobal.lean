import Proof.V24RepFinite

/-! # Complete reducibility without a global dimension bound -/

noncomputable section
namespace IsoComm.V23.RationalGL
open Matrix Module Cov
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

variable {ρ : Rep n W} {U V : Submodule ℂ W}

lemma disjoint_maximal (ρ : Rep n W) (U : Submodule ℂ W) :
    ∃ V : Submodule ℂ W, Maximal (fun V => Stable ρ V ∧ Disjoint U V) V := by
  let S := {V : Submodule ℂ W | Stable ρ V ∧ Disjoint U V}
  have hb : ⊥ ∈ S := by
    refine ⟨?_,disjoint_bot_right⟩
    intro g x hx
    change x = 0 at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _
  suffices ∃ V, ⊥ ≤ V ∧ Maximal (fun V => V ∈ S) V by
    obtain ⟨V,-,hv⟩ := this
    exact ⟨V,hv⟩
  refine zorn_le_nonempty₀ S ?_ ⊥ hb
  intro c hc hd a ha
  have iff := fun {x : W} =>
    Submodule.mem_sSup_of_directed (z:=x) ⟨a,ha⟩ hd.directedOn
  refine ⟨sSup c,⟨?_,Submodule.disjoint_def.mpr ?_⟩,fun V hV => le_sSup hV⟩
  · intro g x hx
    obtain ⟨P,hP,hx⟩ := iff.mp hx
    exact le_sSup hP ((hc hP).1 _ _ hx)
  · intro x hx hy
    obtain ⟨P,hP,hx'⟩ := iff.mp hy
    exact Submodule.disjoint_def.mp (hc hP).2 x hx hx'

lemma supplement (h : IsRational ρ) (hU : Stable ρ U) (x : W) :
    ∃ P : Submodule ℂ W, Stable ρ P ∧ Disjoint U P ∧ x ∈ U ⊔ P := by
  let T := cyclic ρ x
  have hT : Stable ρ T := cyclic_stable ρ x
  have : FiniteDimensional ℂ T := locally_finite h x
  have hu : Stable (onSub hT) (U.comap T.subtype) :=
    fun g z hz => hU g z.val hz
  obtain ⟨P,hP,i⟩ := split _ (sub_rational h hT) hu
  refine ⟨P.map T.subtype,?_,Submodule.disjoint_def.mpr ?_,?_⟩
  · intro g z hz
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨_,hP g _ hu,rfl⟩
  · intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hz'
    exact congrArg T.subtype (Submodule.disjoint_def.mp i.disjoint u hz hu) |>.trans
      (map_zero _)
  · let y : T := ⟨x,cyclic_mem ρ x⟩
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp
      (show y ∈ U.comap T.subtype ⊔ P by rw [i.sup_eq_top]; trivial)
    exact Submodule.mem_sup.mpr ⟨u,hu,v,Submodule.mem_map.mpr ⟨v,hv,rfl⟩,
      congrArg T.subtype he⟩

lemma enlarge {P : Submodule ℂ W} (hUV : Disjoint U V) (hP : Disjoint (U ⊔ V) P) :
    Disjoint U (V ⊔ P) := by
  refine Submodule.disjoint_def.mpr (fun x hx hx' => ?_)
  obtain ⟨v,hv,p,hp,rfl⟩ := Submodule.mem_sup.mp hx'
  have hz : p = 0 := Submodule.disjoint_def.mp hP p
    (Submodule.mem_sup.mpr ⟨v+p,hx,-v,V.neg_mem hv,by abel⟩) hp
  rw [hz,add_zero] at hx ⊢
  exact Submodule.disjoint_def.mp hUV _ hx hv

theorem complete_reducibility (h : IsRational ρ) (hU : Stable ρ U) :
    ∃ V : Submodule ℂ W, Stable ρ V ∧ IsCompl U V := by
  obtain ⟨V,hv,hm⟩ := disjoint_maximal ρ U
  refine ⟨V,hv.1,⟨hv.2,?_⟩⟩
  rw [codisjoint_iff,eq_top_iff]
  intro x _
  obtain ⟨P,hP,hd,hx⟩ := supplement h (stable_sum hU hv.1) x
  have le := hm (y:=V ⊔ P) ⟨stable_sum hv.1 hP,enlarge hv.2 hd⟩ le_sup_left
  have hd' : (U ⊔ V) ⊔ P ≤ U ⊔ V := sup_le le_rfl ((le_sup_right (a:=V)).trans (le.trans le_sup_right))
  exact hd' hx

end IsoComm.V23.RationalGL
