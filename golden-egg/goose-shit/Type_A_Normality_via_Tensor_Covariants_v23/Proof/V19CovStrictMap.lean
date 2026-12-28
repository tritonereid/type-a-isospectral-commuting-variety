import Proof.V19CovStrictCenter

/-!
# The strict dimension inequality for framed commuting pairs

The source of the tangent map consists of independent derivations,
the infinitesimal changes of basis commuting with the first coordinate,
and the independent directions identified by the trace tests.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Module LinearMap
open scoped Classical
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]
variable {X Y : End L V} {v : V} {cs : List k} {a : k}
variable {D : Derivation k L L} {u : V →+ V} {s : ℕ}

abbrev Input (X : End L V) (cs : List k) (s : ℕ) :=
  (Fin s → L) × central X × (↥cs.toFinset → L) × L

def motion (X : End L V) (cs : List k) (w : Fin s → V →+ V) :
    Input X cs s →ₗ[L] (V →+ V) where
  toFun p := combine w p.1 + p.2.1.val.toAddMonoidHom
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Submodule.coe_add]
    exact add_add_add_comm _ _ p.2.1.val.toAddMonoidHom q.2.1.val.toAddMonoidHom
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Submodule.coe_smul,smul_add,
      RingHom.id_apply]
    rfl

variable {ds : Fin s → Derivation k L L} {w : Fin s → V →+ V}

lemma motion_connection (hw : ∀ i, Connection (ds i) (w i)) (p : Input X cs s) :
    Connection (combine ds p.1) (motion X cs w p) :=
  (combine_connection hw p.1).add_linear _

omit [Field k] [Algebra k L] in
lemma motion_comm (hw : ∀ i z, w i (X z) = X (w i z)) (p : Input X cs s) (z : V) :
    motion X cs w p (X z) = X (motion X cs w p z) :=
  combine_comm hw _ _ _

lemma defect_mem (hu : Connection D u) (hx : ∀ z, u (X z) = X (u z))
    (hxy : ∀ z, Y (X z) = X (Y z)) : defect hu hu Y ∈ central X := by
  intro z
  change u (Y (X z)) - Y (u (X z)) = X (u (Y z) - Y (u z))
  rw [hxy,hx,hx,hxy,map_sub]

def tangent (h : annih X cs = 0) (hxy : ∀ z, Y (X z) = X (Y z)) (v : V) (B : central X)
    (hw : ∀ i, Connection (ds i) (w i)) (hx : ∀ i z, w i (X z) = X (w i z)) :
    Input X cs s →ₗ[L] central X × V where
  toFun p := (⟨_,defect_mem (motion_connection hw p) (motion_comm hx p) hxy⟩ -
    (combine (pick h) p.2.2.1 + p.2.2.2 • B),motion X cs w p v)
  map_add' p q := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro z
      let M := motion X cs w
      change M (p+q) (Y z) - Y (M (p+q) z) -
        ((combine (pick h) (p+q).2.2.1).val z + (p+q).2.2.2 • B.val z) =
        (M p (Y z) - Y (M p z) - ((combine (pick h) p.2.2.1).val z + p.2.2.2 • B.val z)) +
        (M q (Y z) - Y (M q z) - ((combine (pick h) q.2.2.1).val z + q.2.2.2 • B.val z))
      simp only [Prod.fst_add,Prod.snd_add,map_add,Submodule.coe_add,AddMonoidHom.add_apply,
        LinearMap.add_apply,add_smul]
      abel
    · exact DFunLike.congr_fun (map_add (motion X cs w) p q) _
  map_smul' c p := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro z
      let M := motion X cs w
      change M (c • p) (Y z) - Y (M (c • p) z) -
        ((combine (pick h) (c • p).2.2.1).val z + (c • p).2.2.2 • B.val z) =
        c • (M p (Y z) - Y (M p z) - ((combine (pick h) p.2.2.1).val z + p.2.2.2 • B.val z))
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Submodule.coe_smul,
        AddMonoidHom.smul_apply,LinearMap.smul_apply,smul_sub,smul_add,smul_eq_mul,smul_smul]
    · exact DFunLike.congr_fun (map_smul (motion X cs w) c p) _

lemma central_kill (cy : CyclicPair X Y v) (A : central X)
    (h : ∀ z, A.val (Y z) = Y (A.val z)) (hv : A.val v = 0) : A = 0 := by
  apply Subtype.ext
  apply ker_eq_top.mp
  refine cy _ ?_ ?_ hv
  · intro z hz
    rw [mem_ker,A.property,mem_ker.mp hz,map_zero]
  · intro z hz
    rw [mem_ker,h,mem_ker.mp hz,map_zero]

lemma tangent_bound [FiniteDimensional L V] [CharZero L]
    (h : annih X cs = 0) (hY : SplitsOver k Y) (hxy : ∀ z, Y (X z) = X (Y z))
    (hs : ∀ a ∈ cs, Nontrivial (eig X a)) (cy : CyclicPair X Y v) (hdef : Defective X v)
    (f : Fin s → L) (ds : Fin s → Derivation k L L)
    (hf : ∀ i j, ds i (f j) = if j = i then 1 else 0)
    (rigid : ∀ {D : Derivation k L L} {u : V →+ V}, Connection D u →
      (∀ z, u (X z) = X (u z)) → (∀ z, u (Y z) = Y (u z)) → u v = 0 →
      ∀ i, D (f i) = 0) :
    s + cs.toFinset.card + 1 ≤ finrank L V := by
  obtain ⟨B,hB⟩ := tangent_test h hY hxy hs cy hdef
  choose w hw hx using fun i => commuting_connection (ds i) X ⟨cs,h⟩
  let T := tangent h hxy v B hw hx
  have hinj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro p hp
    let M := motion X cs w p
    have hv : M v = 0 := congrArg Prod.snd hp
    have hR : ∀ z, M (Y z) - Y (M z) =
        (combine (pick h) p.2.2.1 + p.2.2.2 • B).val z := by
      intro z
      apply sub_eq_zero.mp
      exact LinearMap.congr_fun (congrArg Subtype.val (congrArg Prod.fst hp)) z
    have hm : Connection (combine ds p.1) M := motion_connection hw p
    have hmx : ∀ z, M (X z) = X (M z) := motion_comm hx p
    obtain ⟨ht,hd⟩ := hB hm hmx _ _ hR
    have hmy : ∀ z, M (Y z) = Y (M z) := by
      intro z
      rw [← sub_eq_zero,hR,ht,hd,map_zero,zero_smul,zero_add]
      rfl
    have h0 : p.1 = 0 := by
      funext j
      have he := rigid hm hmx hmy hv j
      change (∑ i, p.1 i • ds i) (f j) = 0 at he
      simpa [sum_apply,hf,smul_eq_mul] using he
    have e (z : V) : M z = p.2.1.val z := by
      change combine w p.1 z + p.2.1.val z = _
      rw [h0,map_zero,AddMonoidHom.zero_apply,zero_add]
    have hA := central_kill cy p.2.1 (fun z => by rw [← e,← e,hmy]) (by rw [← e,hv])
    exact Prod.ext h0 (Prod.ext hA (Prod.ext ht hd))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Input,finrank_prod,finrank_pi,Fintype.card_fin,Fintype.card_coe,finrank_self] at hle
  omega

end IsoComm.V19.Hilb.Strict
