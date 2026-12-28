import Proof.V19CxExchange
import Proof.V19CxTensorRes

/-!
# Simultaneous incidences on the isospectral charts

We work with n ordered Hilbert points and m auxiliary variables.
The global variables are in the order used by the polygraph cube.
Chart variables are exchanged, so that a substitution of the auxiliary
coordinates extends to a substitution on every ratio chart.
-/

noncomputable section
namespace IsoComm.V23.Taut
open V19 V19.Hilb V19.Hilb.Incidence V19.Hilb.External V19.Hilb.Interpolation
  V19.Cx Coloring
open scoped Classical


set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 130000
variable {n m : ℕ} {S T W : Finset (Fin (count m n))}
  {D E F : Finset (Fin m)} {i : Fin m}

lemma act_comp (φ ψ θ : ZEndo m n)
    (h : ∀ p, φ.hom (ψ.hom p) = θ.hom p) (x : U S) :
    φ.act S (ψ.act S x) = θ.act S x := by
  obtain ⟨q,hq,hq',p,h₀,h₁⟩ := ψ.corr x
  have e : inc S q * ψ.act S x = inc S (ψ.hom p) := Subtype.ext h₁
  have e' := congrArg (φ.act S) e
  rw [map_mul,inc_eq,inc_eq,ZEndo.act_onChart,ZEndo.act_onChart,hq φ,h] at e'
  exact Subtype.ext (ZEndo.Corresponds.unique
    (show θ.Corresponds x.val (φ.act S (ψ.act S x)).val from
      ⟨q,hq,hq',p,h₀,congrArg Subtype.val e'⟩) (θ.corr x))

lemma act_cancel (φ ψ : ZEndo m n) (h : ∀ p, φ.hom (ψ.hom p) = p) (x : U S) :
    φ.act S (ψ.act S x) = x := by
  obtain ⟨q,hq,hq',p,h₀,h₁⟩ := ψ.corr x
  have e : inc S q * ψ.act S x = inc S (ψ.hom p) := Subtype.ext h₁
  have e' := congrArg (φ.act S) e
  rw [map_mul,inc_eq,inc_eq,ZEndo.act_onChart,ZEndo.act_onChart,hq φ,h] at e'
  apply mul_left_cancel₀ (show inc S q ≠ 0 from mt (map_eq_zero_iff _ (inc_inj S)).mp hq')
  exact e'.trans (Subtype.ext h₀.symm)

lemma act_res (φ : ZEndo m n) (h : S ⊆ T) (x : U S) :
    φ.act T (incU h x) = incU h (φ.act S x) :=
  Subtype.ext ((φ.corr (incU h x)).unique (φ.corr x))

def place (c : Labels n m) : ZEndo m n where
  hom := (exchange n m).toAlgHom.comp ((ev c).comp (exchange m n).toAlgHom)
  fst j := by simp [exchange,ev,repl,px]
  snd j := by simp [exchange,ev,repl,py]

lemma place_hom (c : Labels n m) (p : R n m) :
    (place c).hom (exchange n m p) = exchange n m (ev c p) := by
  change exchange n m (ev c ((exchange n m).symm (exchange n m p))) = _
  rw [AlgEquiv.symm_apply_apply]

lemma place_comp (c b : Labels n m) (x : U S) :
    (place c).act S ((place b).act S x) = (place (merge c ∘ b)).act S x := by
  refine act_comp _ _ _ (fun p => ?_) x
  obtain ⟨p,rfl⟩ := (exchange n m).surjective p
  rw [place_hom,place_hom,place_hom,ev_ev]

lemma place_label (k : Fin m) (l : Fin n) :
    place (label k l) = put k (px m l) (py m l) := by
  suffices (place (label k l)).hom = (put k (px m l) (py m l)).hom by
    generalize place (label k l) = a at *
    generalize put k (px m l) (py m l) = b at *
    cases a
    cases b
    congr
  apply DFunLike.ext
  intro p
  obtain ⟨p,rfl⟩ := (exchange n m).surjective p
  rw [place_hom,exchange_ev,put_graph]

def incidence (S : Finset (Fin (count m n))) (D : Finset (Fin m)) : Ideal (U S) where
  carrier := {x | ∀ c : Labels n m, Valid D c → (place c).act S x = 0}
  zero_mem' := by intro c _; simp
  add_mem' := by
    intro x y hx hy c hc
    rw [map_add ((place c).act S) x y,hx c hc,hy c hc,add_zero]
  smul_mem' := by
    intro x y hy c hc
    change (place c).act S (x * y) = 0
    rw [map_mul ((place c).act S) x y,hy c hc,mul_zero]

lemma mem_incidence {x : U S} :
    x ∈ incidence S D ↔ ∀ c : Labels n m, Valid D c → (place c).act S x = 0 := Iff.rfl

lemma mono (S : Finset (Fin (count m n))) (h : D ⊆ E) :
    incidence S D ≤ incidence S E := by
  intro x hx c hc
  have h' := mem_incidence.mp hx _ (hc.truncate h)
  rw [← hc.merge_truncate h,← place_comp,h',map_zero]

lemma res (h : S ⊆ T) {x : U S} (hx : x ∈ incidence S D) :
    incU h x ∈ incidence T D := by
  intro c hc
  rw [act_res,mem_incidence.mp hx c hc,map_zero]

lemma comap_inc (S : Finset (Fin (count m n))) (p : R n m) :
    inc S (exchange n m p) ∈ incidence S D ↔ p ∈ graphIdeal n D := by
  rw [mem_incidence,mem_graphIdeal]
  simp only [inc_eq,ZEndo.act_onChart,place_hom]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    (map_eq_zero_iff _ (inc_inj S)).trans (map_eq_zero_iff _ (exchange n m).injective)

lemma single (S : Finset (Fin (count m n))) (i : Fin m) :
    incidence S {i} = universal S i := by
  ext x
  rw [mem_incidence,mem_universal]
  refine ⟨fun h k => ?_,fun h c hc => ?_⟩
  · have h' := h _ (valid_label i k)
    rw [place_label] at h'
    exact h'
  · obtain ⟨k,rfl⟩ := only_label hc
    rw [place_label]
    exact h k
lemma empty (S : Finset (Fin (count m n))) :
    incidence S ∅ = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  let c : Labels n m := Sum.inr
  have hc : Valid ∅ c := ⟨by simp,fun _ _ => rfl⟩
  have he : ev c = AlgHom.id ℂ (R n m) := by
    apply MvPolynomial.algHom_ext
    rintro (j|j|j) <;> simp [repl,c,varX,varY]
  have hh : ∀ p, (place c).hom p = p := by
    intro p
    obtain ⟨p,rfl⟩ := (exchange n m).surjective p
    rw [place_hom,he]
    rfl
  have hr := act_cancel (place c) (place c) (fun p => by rw [hh,hh]) x
  rw [mem_incidence.mp hx c hc,map_zero] at hr
  exact hr.symm

end IsoComm.V23.Taut
