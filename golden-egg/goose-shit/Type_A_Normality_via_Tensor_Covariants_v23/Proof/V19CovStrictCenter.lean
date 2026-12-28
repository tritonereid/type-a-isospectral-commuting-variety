import Proof.V19CovStrictExtra

/-!
# Coordinates for the tangent-space estimate

The extra directions are represented by one scalar operator per
eigenspace and by the additional centralizer test. They are independent
modulo all defects of connections commuting with X.
-/

noncomputable section
namespace IsoComm.V19.Hilb.Strict
open Module LinearMap
open scoped Classical
variable {k L V : Type*} [Field k] [Field L] [Algebra k L]
variable [AddCommGroup V] [Module L V]
variable {X Y : End L V} {v : V} {cs : List k} {a : k}
variable {D : Derivation k L L} {u : V →+ V} {s : ℕ}

def central (X : End L V) : Submodule L (End L V) where
  carrier := {A | ∀ z, A (X z) = X (A z)}
  zero_mem' z := (map_zero X).symm
  add_mem' := by
    intro A B hA hB z
    rw [LinearMap.add_apply,LinearMap.add_apply,hA,hB,map_add]
  smul_mem' := by
    intro c A hA z
    rw [LinearMap.smul_apply,LinearMap.smul_apply,hA,map_smul]

def combine {M ι : Type*} [AddCommGroup M] [Module L M] [Fintype ι]
    (f : ι → M) : (ι → L) →ₗ[L] M where
  toFun a := ∑ i, a i • f i
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by
    change (∑ i, (c • a) i • f i) = c • ∑ i, a i • f i
    simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

def pick (h : annih X cs = 0) (i : ↥cs.toFinset) : central X :=
  ⟨(proj h i.val).op,fun z => ((proj h i.val).respect (Connection.lin k X)
    (fun _ => rfl) z).symm⟩

lemma pick_apply (h : annih X cs = 0) (b : ↥cs.toFinset → L) (i : ↥cs.toFinset)
    {z : V} (hz : z ∈ eig X i.val) :
    (combine (pick h) b).val z = b i • z := by
  change (∑ j, b j • pick h j : central X).val z = _
  rw [Submodule.coe_sum,LinearMap.sum_apply,Finset.sum_eq_single i]
  · change b i • (proj h i.val).op z = _
    rw [(proj h i.val).on_self z hz]
  · intro j _ hji
    change b j • (proj h j.val).op z = _
    rw [(proj h j.val).on_other _ (List.mem_toFinset.mp i.property)
      (fun he => hji (Subtype.ext he.symm)) z hz,smul_zero]
  · exact fun he => (he (Finset.mem_univ i)).elim

lemma combine_connection {D : Fin s → Derivation k L L} {u : Fin s → V →+ V}
    (hu : ∀ i, Connection (D i) (u i)) (c : Fin s → L) :
    Connection (combine D c) (combine u c) := by
  intro a v
  change (∑ i, c i • u i) (a • v) =
    a • (∑ i, c i • u i) v + (∑ i, c i • D i) a • v
  rw [AddMonoidHom.coe_finsetSum,Finset.sum_apply,Finset.sum_apply,sum_apply,Finset.smul_sum,Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change c i • u i (a • v) = a • c i • u i v + (c i • D i a) • v
  rw [hu i,smul_add,smul_comm (c i) a,smul_eq_mul,smul_smul,smul_smul]

lemma combine_comm {u : Fin s → V →+ V} (hu : ∀ i z, u i (X z) = X (u i z))
    (c : Fin s → L) (A : central X) :
    ∀ z, (combine u c + A.val.toAddMonoidHom) (X z) =
      X ((combine u c + A.val.toAddMonoidHom) z) := by
  intro z
  change (∑ i, c i • u i) (X z) + A.val (X z) = X ((∑ i, c i • u i) z + A.val z)
  rw [AddMonoidHom.coe_finsetSum,Finset.sum_apply,Finset.sum_apply,A.property,map_add,map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidHom.smul_apply,hu,AddMonoidHom.smul_apply,map_smul]

lemma scalar_test [FiniteDimensional L V] [CharZero L] (hY : SplitsOver k Y)
    (hxy : ∀ z, Y (X z) = X (Y z)) (hu : Connection D u)
    (hux : ∀ z, u (X z) = X (u z)) (h : Nontrivial (eig X a)) (c : L)
    (e : ∀ z ∈ eig X a, u (Y z) - Y (u z) = c • z) : c = 0 := by
  have hT := (trace_on hu hY (hu.eigen hux a) (comm_eigen hxy a)
    (c • (1 : End L (eig X a))) (fun z => e z z.property)).1
  rw [map_smul,trace_one,smul_eq_mul] at hT
  exact (mul_eq_zero.mp hT).resolve_right (Nat.cast_ne_zero.mpr finrank_pos.ne')

lemma tangent_test [FiniteDimensional L V] [CharZero L]
    (h : annih X cs = 0) (hY : SplitsOver k Y) (hxy : ∀ z, Y (X z) = X (Y z))
    (hs : ∀ a ∈ cs, Nontrivial (eig X a)) (cy : CyclicPair X Y v) (hdef : Defective X v) :
    ∃ B : central X, ∀ {D : Derivation k L L} {u : V →+ V}, Connection D u →
      (∀ z, u (X z) = X (u z)) → ∀ (t : ↥cs.toFinset → L) (d : L),
      (∀ z, u (Y z) - Y (u z) = (combine (pick h) t + d • B).val z) → t = 0 ∧ d = 0 := by
  obtain ⟨a,ha,B,hB,ht⟩ := extra_test h hY hxy cy hdef
  refine ⟨⟨B,hB⟩,?_⟩
  intro D u hu hux t d he
  have he' (i : ↥cs.toFinset) (z : V) (hz : z ∈ eig X i.val) :
      u (Y z) - Y (u z) = t i • z + d • B z := by
    rw [he]
    change (combine (pick h) t).val z + d • B z = _
    rw [pick_apply h t i hz]
  let i : ↥cs.toFinset := ⟨a,List.mem_toFinset.mpr ha⟩
  have hd := ht hu hux _ _ (he' i)
  refine ⟨funext fun j => scalar_test hY hxy hu hux
    (hs j.val (List.mem_toFinset.mp j.property)) (t j) ?_,hd⟩
  intro z hz
  rw [he' j z hz,hd,zero_smul,add_zero]

end IsoComm.V19.Hilb.Strict
