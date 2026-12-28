import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Equivariant modules over the affine coordinate ring

The skew group ring records the semilinear action. Restriction to the
polynomial ring preserves freeness and detects finiteness. Neither
assertion uses centrality of the polynomial subring.
-/

noncomputable section
namespace IsoComm.V23.McKay.Skew
open CategoryTheory SkewMonoidAlgebra
variable {R G : Type} [CommRing R] [Group G] [MulSemiringAction G R]
set_option maxHeartbeats 440000

abbrev base (R G : Type) [CommRing R] [Group G] [MulSemiringAction G R] :
    R →+* SkewMonoidAlgebra R G := singleOneRingHom

abbrev restrict (R G : Type) [CommRing R] [Group G] [MulSemiringAction G R] :
    ModuleCat.{0} (SkewMonoidAlgebra R G) ⥤ ModuleCat.{0} R :=
  ModuleCat.restrictScalars (base R G)

variable (M : ModuleCat.{0} (SkewMonoidAlgebra R G))

lemma scalar (r : R) (a : SkewMonoidAlgebra R G) : base R G r * a = r • a := by
  ext g
  exact coeff_single_one_mul a r g

lemma tower : letI := Module.compHom M (base R G)
    IsScalarTower R (SkewMonoidAlgebra R G) M := by
  let := Module.compHom M (base R G)
  constructor
  intro r a x
  change (r • a) • x = base R G r • a • x
  rw [← scalar,mul_smul]

lemma restrict_free [Module.Free (SkewMonoidAlgebra R G) M] :
    Module.Free R ((restrict R G).obj M) := by
  let := Module.compHom M (base R G)
  let := tower M
  let e := (Module.Free.chooseBasis (SkewMonoidAlgebra R G) M).repr.restrictScalars R
  exact Module.Free.of_equiv e.symm

omit [Group G] [MulSemiringAction G R] in
theorem finite_ring [Finite G] : Module.Finite R (SkewMonoidAlgebra R G) :=
  Module.Finite.equiv (basisSingleOne (k:=R) (G:=G)).repr.symm

theorem noetherian [Finite G] [IsNoetherianRing R] : IsNoetherianRing (SkewMonoidAlgebra R G) := by
  have : Module.Finite R (SkewMonoidAlgebra R G) := finite_ring
  exact IsNoetherianRing.of_finite R _

theorem finite_iff [Finite G] : Module.Finite (SkewMonoidAlgebra R G) M ↔
    Module.Finite R ((restrict R G).obj M) := by
  let := Module.compHom M (base R G)
  let := tower M
  have : Module.Finite R (SkewMonoidAlgebra R G) := finite_ring
  change Module.Finite (SkewMonoidAlgebra R G) M ↔ Module.Finite R M
  constructor
  · intro h
    exact Module.Finite.trans (SkewMonoidAlgebra R G) M
  · intro h
    exact Module.Finite.of_restrictScalars_finite R _ _

/-- The group generators act on the underlying module. -/
def act (g : G) (x : (restrict R G).obj M) : (restrict R G).obj M :=
  SkewMonoidAlgebra.of R G g • (x : M)

lemma act_mul (g h : G) (x : (restrict R G).obj M) :
    act M (g*h) x = act M g (act M h x) := by
  unfold act
  rw [map_mul,mul_smul]

lemma act_one (x : (restrict R G).obj M) : act M 1 x = x := by
  unfold act
  rw [map_one,one_smul]

lemma act_add (g : G) (x y : (restrict R G).obj M) :
    act M g (x+y) = act M g x + act M g y := smul_add _ (x:M) (y:M)

lemma act_smul (g : G) (r : R) (x : (restrict R G).obj M) :
    act M g (r • x) = (g • r) • act M g x := by
  change single g (1:R) • single (1:G) r • (x:M) =
    single (1:G) (g • r) • single g (1:R) • (x:M)
  rw [← mul_smul,← mul_smul,single_mul_single,single_mul_single]
  simp

lemma act_sum {ι : Type} [Fintype ι] (g : G) (x : ι → (restrict R G).obj M) :
    act M g (∑ i, x i) = ∑ i, act M g (x i) :=
  by
    change SkewMonoidAlgebra.of R G g • (∑ i, (x i:M)) = ∑ i, SkewMonoidAlgebra.of R G g • (x i:M)
    rw [Finset.smul_sum]

end IsoComm.V23.McKay.Skew
