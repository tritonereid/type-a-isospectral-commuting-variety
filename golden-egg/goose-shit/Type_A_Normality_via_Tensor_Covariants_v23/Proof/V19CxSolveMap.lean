import Proof.V19CxSolve

/-!
# Exactness for powers and quotients of Čech diagrams
-/

noncomputable section

namespace IsoComm.V19.Compress
open Cx

variable {t : ℕ} {K M : Type} [Field K] [AddCommGroup M] [Module K M]

open Cech

variable {R N : Type} [CommRing R] [Module R M] [AddCommGroup N] [Module R N]
  {X : Cover R M t} {Y : Cover R N t}
  {P : Ideal R} [P.IsPrime] {a : ℕ}

def copies (X : Cover R M t) (s : ℕ) : Cover R (Fin s → M) t where
  sec S := {
    carrier := {x | ∀ k, x k ∈ X.sec S}
    zero_mem' := fun _ => (X.sec S).zero_mem
    add_mem' := fun hx hy k => add_mem (hx k) (hy k)
    smul_mem' := fun r _ hx k => (X.sec S).smul_mem r (hx k)
  }
  mono := fun _ _ h _ hx k => X.mono h (hx k)

variable [Algebra R K] [IsScalarTower R K M] [Module K N] [IsScalarTower R K N]

def fiber (X : Cover R M t) (f : M →ₗ[K] N) : Cover R M t where
  sec S := X.sec S ⊓ LinearMap.ker (f.restrictScalars R)
  mono := fun _ _ h => inf_le_inf (X.mono h) le_rfl

lemma operate (f : M →ₗ[K] N) (F : Rows t M) (S : Finset (Fin t)) :
    f (boundary K F S) = boundary K (fun T => f (F T)) S := by
  simp only [boundary_formula,map_sum,map_smul]

theorem Solves.product (h : Solves X P K a) (s : ℕ) :
    Solves (copies X s) P K a := by
  intro F hF hd
  have hv (k : Fin s) : Valid X (a+1) (fun S => F S k) :=
    ⟨fun S => hF.1 S k,fun S hs => by dsimp only; rw [hF.2 S hs]; rfl⟩
  have hc (k : Fin s) : boundary K (fun S => F S k) = 0 := by
    funext S
    exact (operate (LinearMap.proj (R := K) k) F S).symm.trans
      (by rw [hd])
  choose b hb G hG hdG using fun k => h _ (hv k) (hc k)
  let d := ∏ k, b k
  choose c hbc using fun k => (Finset.dvd_prod_of_mem b (Finset.mem_univ k) : b k ∣ d)
  let W : Rows t (Fin s → M) := fun S k => c k • G k S
  refine ⟨d,P.primeCompl.prod_mem fun k _ => hb k,W,⟨?_,?_⟩,?_⟩
  · exact fun S k => (X.sec S).smul_mem _ ((hG k).1 S)
  · intro S hs
    funext k
    change c k • G k S = 0
    rw [(hG k).2 _ hs,smul_zero]
  · funext S k
    have h' : boundary K W S k = boundary K (c k • G k) S :=
      operate (LinearMap.proj (R := K) k) W S
    rw [h',boundary_smul K,hdG,← mul_smul,mul_comm,← hbc k]
    rfl

theorem Solves.quotient (h : Solves X P K a) (f : M →ₗ[K] N)
    (hf : Solves (fiber X f) P K (a+1))
    (hm : ∀ S, S.Nonempty → ∀ x ∈ X.sec S, f x ∈ Y.sec S)
    (hs : ∀ S, S.Nonempty → ∀ y ∈ Y.sec S, ∃ x ∈ X.sec S, f x = y)
    (ha : 0 < a) : Solves Y P K a := by
  intro F hF hd
  have he (S : Finset (Fin t)) : ∃ x ∈ X.sec S, f x = F S ∧ (S.card ≠ a+1 → x = 0) := by
    by_cases hc : S.card = a+1
    · obtain ⟨x,hx,hx'⟩ := hs S (Finset.card_pos.mp (by omega)) _ (hF.1 S)
      exact ⟨x,hx,hx',fun hne => (hne hc).elim⟩
    exact ⟨0,zero_mem _,by rw [hF.2 _ hc,map_zero],fun _ => rfl⟩
  choose L hL hL' hL'' using he
  have hl : Valid X (a+1) L := ⟨hL,hL''⟩
  obtain ⟨hv,hc⟩ := d_closed X K (Nat.succ_pos _) hl
  have hk : Valid (fiber X f) (a+1+1) (boundary K L) := by
    refine ⟨fun S => ⟨hv.1 S,?_⟩,hv.2⟩
    change f (boundary K L S) = 0
    rw [operate,funext hL',hd]
    rfl
  obtain ⟨b,hb,G,hG,hG'⟩ := hf _ hk hc
  have hw : Valid X (a+1) (b • L - G) := by
    refine ⟨fun S => sub_mem ((X.sec S).smul_mem b (hL S)) (hG.1 S).1,?_⟩
    intro S hS
    rw [Pi.sub_apply,Pi.smul_apply,hL'' _ hS,hG.2 _ hS,smul_zero,sub_zero]
  have hw' : boundary K (b • L - G) = 0 := by rw [map_sub,boundary_smul K,hG',sub_self]
  obtain ⟨c,hc,V,hV,hV'⟩ := h _ hw hw'
  refine ⟨c*b,P.primeCompl.mul_mem hc hb,fun S => f (V S),⟨?_,?_⟩,?_⟩
  · intro S
    by_cases hh : S.card = a
    · exact hm S (Finset.card_pos.mp (by omega)) _ (hV.1 S)
    dsimp only
    rw [hV.2 _ hh,map_zero]
    exact zero_mem _
  · intro S hh
    dsimp only
    rw [hV.2 _ hh,map_zero]
  · funext S
    have hzero : f (G S) = 0 := (hG.1 S).2
    rw [← operate,hV',Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,
      f.map_smul_of_tower c,map_sub,f.map_smul_of_tower b,hzero,sub_zero,hL',
      Pi.smul_apply,mul_smul]


end IsoComm.V19.Compress
