import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Wide subcategories of an abelian category

Coherent sheaves on a noetherian scheme form a wide subcategory of
all module sheaves. Only kernels and cokernels of maps *between* objects
of this subcategory are needed. This distinction matters for subobjects
which need not be quasi-coherent.
-/

noncomputable section
namespace IsoComm.V23.McKay
open CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 440000

variable {C : Type 1} [Category.{0} C] [Abelian C] (P : ObjectProperty C)

class Wide : Prop extends P.ContainsZero, P.IsClosedUnderIsomorphisms, P.IsClosedUnderExtensions where
  kernel : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (Limits.kernel f)
  cokernel : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (Limits.cokernel f)

instance (priority := 50) [P.IsSerreClass] : Wide P where
  kernel f := P.prop_kernel f
  cokernel f := P.prop_cokernel f

namespace Wide

variable [Wide P]

lemma of_retract {X Y : C} (r : Retract X Y) (h : P Y) : P X := by
  let f := 𝟙 Y - r.r ≫ r.i
  have hi : r.i ≫ f = 0 := by simp [f]
  have hk : Limits.kernel.ι f ≫ r.r ≫ r.i = Limits.kernel.ι f := by
    have := Limits.kernel.condition f
    change _ ≫ (𝟙 Y - r.r ≫ r.i) = 0 at this
    rw [Preadditive.comp_sub,Category.comp_id,sub_eq_zero] at this
    exact this.symm
  let e : X ≅ Limits.kernel f :=
    { hom := Limits.kernel.lift f r.i hi
      inv := Limits.kernel.ι f ≫ r.r
      hom_inv_id := by rw [← Category.assoc,Limits.kernel.lift_ι,r.retract]
      inv_hom_id := by
        rw [← cancel_mono (Limits.kernel.ι f),Category.assoc,Limits.kernel.lift_ι,
          Category.assoc,hk,Category.id_comp] }
  exact P.prop_of_iso e.symm (Wide.kernel f h h)

lemma middle {U V W X Y : C} {a : U ⟶ V} {b : V ⟶ W} {c : W ⟶ X} {d : X ⟶ Y}
    {hab : a ≫ b = 0} {hbc : b ≫ c = 0} {hcd : c ≫ d = 0}
    (h₁ : (ShortComplex.mk _ _ hab).Exact) (h₂ : (ShortComplex.mk _ _ hbc).Exact)
    (h₃ : (ShortComplex.mk _ _ hcd).Exact)
    (hU : P U) (hV : P V) (hX : P X) (hY : P Y) : P W := by
  let g := Limits.kernel.lift d c hcd
  let f := Limits.cokernel.desc a b hab
  have hb : b ≫ g = 0 := by
    rw [← cancel_mono (Limits.kernel.ι d),Category.assoc,Limits.kernel.lift_ι,hbc,zero_comp]
  have hz : f ≫ g = 0 := by
    rw [← cancel_epi (Limits.cokernel.π a),← Category.assoc,Limits.cokernel.π_desc,hb,comp_zero]
  let T := ShortComplex.mk _ _ hb
  let S := ShortComplex.mk _ _ hz
  let α : T ⟶ ShortComplex.mk _ _ hbc :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) (Limits.kernel.ι d) (by simp [T]) (by simp [T,g])
  let β : T ⟶ S :=
    ShortComplex.homMk (Limits.cokernel.π a) (𝟙 _) (𝟙 _) (by simp [S,T,f]) (by simp [S,T])
  have : Epi α.τ₁ := inferInstanceAs (Epi (𝟙 V))
  have : IsIso α.τ₂ := inferInstanceAs (IsIso (𝟙 W))
  have : Mono α.τ₃ := inferInstanceAs (Mono (Limits.kernel.ι d))
  have : Epi β.τ₁ := inferInstanceAs (Epi (Limits.cokernel.π a))
  have : IsIso β.τ₂ := inferInstanceAs (IsIso (𝟙 W))
  have : Mono β.τ₃ := inferInstanceAs (Mono (𝟙 (Limits.kernel d)))
  have ht := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mpr h₂
  have hs : S.ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono β).mp ht
      mono_f := h₁.mono_cokernelDesc
      epi_g := h₃.epi_kernelLift }
  exact P.prop_X₂_of_shortExact hs (Wide.cokernel a hU hV) (Wide.kernel d hX hY)

end Wide
end IsoComm.V23.McKay
