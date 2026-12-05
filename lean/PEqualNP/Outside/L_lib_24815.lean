import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24815_aux

open PEqualNP.UniformTemplate

theorem col_proper (n m : ℕ) (h : threeCol n m = true) :
    ∃ col : ℕ → ZMod 3, ∀ u v : ℕ, u < n → v < n → adj m u v = true → col u ≠ col v := by
  unfold threeCol at h
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨c, _, hc⟩ := h
  refine ⟨fun u => ((dig 3 c (u + 1) : ℕ) : ZMod 3), ?_⟩
  intro u v hu hv huv heq
  have h1 := hc u hu v hv
  have h2 : dig 3 c (u + 1) = dig 3 c (v + 1) := by
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 3).1 heq
    unfold dig at h3 ⊢
    simpa [Nat.mod_mod] using h3
  rw [huv, h2] at h1
  simp at h1

theorem gadgetB : ∀ X Y Z A B D E : ZMod 3,
    (decide (Y ≠ A) && decide (Z ≠ A) && decide (X ≠ B) && decide (Z ≠ B) && decide (X ≠ D) &&
      decide (Y ≠ D) && decide (X ≠ E) && decide (Y ≠ E) && decide (A ≠ B) && decide (A ≠ E) &&
      decide (B ≠ D)) = true → X + Y + Z = 0 := by
  decide

theorem gadget (X Y Z A B D E : ZMod 3) (h1 : Y ≠ A) (h2 : Z ≠ A) (h3 : X ≠ B) (h4 : Z ≠ B)
    (h5 : X ≠ D) (h6 : Y ≠ D) (h7 : X ≠ E) (h8 : Y ≠ E) (h9 : A ≠ B) (h10 : A ≠ E) (h11 : B ≠ D) :
    X + Y + Z = 0 :=
  gadgetB X Y Z A B D E (by simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11])

theorem tri : ∀ a b c : ZMod 3, a ≠ b → b ≠ c → a ≠ c → a + b + c = 0 := by
  decide

theorem cancel : ∀ a s t : ZMod 3, a ≠ 0 → a * s = a * t → s = t := by
  decide

theorem norm3 : ∀ c0 c1 c2 : ZMod 3, c0 ≠ c1 → c1 ≠ c2 → c0 ≠ c2 →
    (c1 - c0) * (c1 - c0) = 1 ∧ (c1 - c0) * (c2 - c0) = 2 ∧ c1 - c0 ≠ 0 := by
  decide

end PEqualNP.Outside.L_lib_24815_aux

theorem PEqualNP.Outside.L_lib_24815 :
∀ (n m : ℕ), PEqualNP.UniformTemplate.threeCol n m = true →
  ∀ p0 p1 p2 : ℕ, p0 < n → p1 < n → p2 < n → PEqualNP.UniformTemplate.adj m p0 p1 = true → PEqualNP.UniformTemplate.adj m p1 p2 = true → PEqualNP.UniformTemplate.adj m p0 p2 = true →
  ∃ x : ℕ → ZMod 3, x p0 = 0 ∧ x p1 = 1 ∧ x p2 = 2 ∧
    (∀ u v w : ℕ, u < n → v < n → w < n → PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v w = true → PEqualNP.UniformTemplate.adj m u w = true → x u + x v + x w = 0) ∧
    (∀ x1 y z a b d e : ℕ, x1 < n → y < n → z < n → a < n → b < n → d < n → e < n →
      PEqualNP.UniformTemplate.adj m y a = true → PEqualNP.UniformTemplate.adj m z a = true → PEqualNP.UniformTemplate.adj m x1 b = true → PEqualNP.UniformTemplate.adj m z b = true → PEqualNP.UniformTemplate.adj m x1 d = true → PEqualNP.UniformTemplate.adj m y d = true → PEqualNP.UniformTemplate.adj m x1 e = true → PEqualNP.UniformTemplate.adj m y e = true → PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m a e = true → PEqualNP.UniformTemplate.adj m b d = true →
      x x1 + x y + x z = 0) := by
  intro n m h3 p0 p1 p2 h0 h1 h2 e01 e12 e02
  obtain ⟨col, hcol⟩ := PEqualNP.Outside.L_lib_24815_aux.col_proper n m h3
  obtain ⟨k1, k2, k3⟩ := PEqualNP.Outside.L_lib_24815_aux.norm3 (col p0) (col p1) (col p2)
    (hcol _ _ h0 h1 e01) (hcol _ _ h1 h2 e12) (hcol _ _ h0 h2 e02)
  have hx : ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true →
      (col p1 - col p0) * (col u - col p0) ≠ (col p1 - col p0) * (col v - col p0) := by
    intro u v hu hv huv heq
    exact hcol u v hu hv huv (sub_left_injective (PEqualNP.Outside.L_lib_24815_aux.cancel _ _ _ k3 heq))
  refine ⟨fun u => (col p1 - col p0) * (col u - col p0), ?_, k1, k2, ?_, ?_⟩
  · simp
  · intro u v w hu hv hw f1 f2 f3
    exact PEqualNP.Outside.L_lib_24815_aux.tri _ _ _ (hx u v hu hv f1) (hx v w hv hw f2) (hx u w hu hw f3)
  · intro x1 y z a b d e hx1 hy hz ha hb hd he f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
    exact PEqualNP.Outside.L_lib_24815_aux.gadget _ _ _ _ _ _ _ (hx _ _ hy ha f1) (hx _ _ hz ha f2)
      (hx _ _ hx1 hb f3) (hx _ _ hz hb f4) (hx _ _ hx1 hd f5) (hx _ _ hy hd f6) (hx _ _ hx1 he f7)
      (hx _ _ hy he f8) (hx _ _ ha hb f9) (hx _ _ ha he f10) (hx _ _ hb hd f11)
