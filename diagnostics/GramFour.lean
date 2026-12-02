import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_232_aux
noncomputable section

abbrev Tangent := Fin 9 → ℂ

theorem maximalIsotropicGram
    (B : Tangent →ₗ[ℂ] Module.Dual ℂ Tangent) (hnd : Function.Injective B)
    (hs : ∀ a b, B a b = B b a)
    (L : Submodule ℂ Tangent) (hd : 4 ≤ Module.finrank ℂ L)
    (hiso : ∀ a ∈ L, ∀ b ∈ L, B a b = 0)
    (v w : Tangent) (hv : ∀ x ∈ L, B v x = 0) (hw : ∀ x ∈ L, B w x = 0) :
    B v v * B w w - B v w ^ 2 = 0 := by
  by_contra hn
  let T := L ⊔ Submodule.span ℂ {v}
  let U := T ⊔ Submodule.span ℂ {w}
  have hvn : v ∉ L := by
    intro hm
    apply hn
    rw [hv v hm,hs v w,hw v hm]
    ring
  have hwn : w ∉ T := by
    intro hm
    obtain ⟨z,hz,t,ht,hzt⟩ := Submodule.mem_sup.mp hm
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
    have e₁ : B v w = c * B v v := by rw [← hzt,map_add,map_smul,hv z hz]; simp
    have e₂ : B w w = c * B v w := by
      calc
        B w w = B w (z + c • v) := by rw [hzt]
        _ = c * B v w := by rw [map_add,map_smul,hw z hz,hs w v]; simp
    exact hn (by rw [e₂,e₁]; ring)
  have h₁ := Submodule.finrank_lt_finrank_of_lt (show L < T from Submodule.lt_sup_iff_notMem.mpr hvn)
  have h₂ := Submodule.finrank_lt_finrank_of_lt (show T < U from Submodule.lt_sup_iff_notMem.mpr hwn)
  have anc {a : Tangent} (ha : a ∈ T) (x : Tangent) (hx : x ∈ L) : B a x = 0 := by
    obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
    simp [map_add,map_smul,hiso z hz x hx,hv x hx]
  have aa (a : U) : B a ∈ L.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    obtain ⟨z,hz,t,ht,hh⟩ := Submodule.mem_sup.mp a.2
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
    rw [← hh]
    simp [map_add,map_smul,anc hz x hx,hw x hx]
  let g := (B.domRestrict U).codRestrict L.dualAnnihilator aa
  have hi : Function.Injective g := fun a b e => Subtype.ext (hnd (congrArg Subtype.val e))
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have h9 : Module.finrank ℂ Tangent = 9 := by rw [Module.finrank_fintype_fun_eq_card]; rfl
  omega

end
end PEqualNP.Outside.L_gct_232_aux
