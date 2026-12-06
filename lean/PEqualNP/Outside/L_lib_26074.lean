import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26074_aux

open Finset

def extLin (D : Finset ℕ) (u : ℕ) : (↥D → ℤ) →ₗ[ℤ] ℤ :=
  if h : u ∈ D then LinearMap.proj ⟨u,h⟩ else 0

lemma extLin_at (D : Finset ℕ) (u : ↥D) (f : ↥D → ℤ) : extLin D u.val f = f u := by
  simp [extLin,u.property]

lemma extLin_off (D : Finset ℕ) (u : ℕ) (hu : u ∉ D) (f : ↥D → ℤ) :
    extLin D u f = 0 := by simp [extLin,hu]

end PEqualNP.Outside.L_lib_26074_aux

open Finset PEqualNP.Outside.L_lib_26074_aux in
theorem PEqualNP.Outside.L_lib_26074 :
    ∀ (Cl : List (List ℕ)) (n : ℕ),
  let m : ℕ := Cl.length
  let len : ℕ → ℕ := fun c => (Cl.getD c []).length
  let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
  let vars : Finset ℕ → Finset ℕ := fun S => S.biUnion (fun c => (Finset.range (len c)).image (fun p => lit c p / 2))
  let row : (ℕ → ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := fun w y c =>
    ∑ p ∈ Finset.range (len c), w c p * (if lit c p % 2 = 0 then (1 : ℤ) else -1) * y (lit c p / 2)
  (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → lit c p / 2 < n) →
  (∀ (w : ℕ → ℕ → ℤ) (y : ℕ → ℤ), (∀ c : ℕ, c < m → ∀ p : ℕ, p < len c → 0 < w c p) →
     (∀ c : ℕ, c < m → row w y c = 0) → ∀ u : ℕ, u < n → y u = 0) →
  ∀ S : Finset ℕ, S ⊆ Finset.range m → S.card + n ≤ (vars S).card + m := by
  intro Cl n m len lit vars row hV hK S hS
  classical
  let D := range n \ vars S
  let R := range m \ S
  let sgn (c p : ℕ) : ℤ := if lit c p % 2 = 0 then 1 else -1
  let F : (↥D → ℤ) →ₗ[ℤ] (↥R → ℤ) :=
    LinearMap.pi fun c => ∑ p ∈ range (len c.val), sgn c.val p • extLin D (lit c.val p / 2)
  have eq (f : ↥D → ℤ) (c : ↥R) :
      F f c = row (fun _ _ => 1) (fun u => extLin D u f) c.val := by
    change ((∑ p ∈ range (len c.val), sgn c.val p • extLin D (lit c.val p / 2)) f) =
      ∑ p ∈ range (len c.val), 1 * sgn c.val p * extLin D (lit c.val p / 2) f
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,one_mul]
  have zero (f : ↥D → ℤ) (hf : F f = 0) : f = 0 := by
    have rows (c : ℕ) (hc : c < m) :
        row (fun _ _ => 1) (fun u => extLin D u f) c = 0 := by
      by_cases hcS : c∈S
      · change (∑ p ∈ range (len c), 1 * sgn c p * extLin D (lit c p / 2) f) = 0
        apply sum_eq_zero
        intro p hp
        have hv : lit c p / 2 ∈ vars S :=
          mem_biUnion.mpr ⟨c,hcS,mem_image.mpr ⟨p,hp,rfl⟩⟩
        have hn : lit c p / 2 ∉ D := fun h => (mem_sdiff.mp h).2 hv
        rw [extLin_off D _ hn, mul_zero]
      · let c' : ↥R := ⟨c,mem_sdiff.mpr ⟨mem_range.mpr hc,hcS⟩⟩
        have hz := eq f c'
        rw [hf] at hz
        exact hz.symm
    funext u
    have hu : u.val < n := mem_range.mp (mem_sdiff.mp u.property).1
    have hz := hK (fun _ _ => 1) (fun j => extLin D j f) (by intros; decide) rows u.val hu
    simpa only [extLin_at,Pi.zero_apply] using hz
  have inj : Function.Injective F := by
    intro f g h
    exact sub_eq_zero.mp (zero (f-g) (by rw [map_sub,h,sub_self]))
  have hdim := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at hdim
  have hsVars : vars S ⊆ range n := by
    intro u hu
    obtain ⟨c,hc,hu⟩ := mem_biUnion.mp hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (hV c (mem_range.mp (hS hc)) p (mem_range.mp hp))
  have h₁ : (vars S).card ≤ n := by simpa using card_le_card hsVars
  have h₂ : S.card ≤ m := by simpa using card_le_card hS
  change (range n \ vars S).card ≤ (range m \ S).card at hdim
  rw [card_sdiff_of_subset hsVars,card_sdiff_of_subset hS,card_range,card_range] at hdim
  omega
