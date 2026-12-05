import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24819 : (∀ (n m : ℕ) (c : ℕ → ZMod 3), (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
  ∀ x y z a b d e : ℕ, x < n → y < n → z < n → a < n → b < n → d < n → e < n →
    PEqualNP.UniformTemplate.adj m y a = true → PEqualNP.UniformTemplate.adj m z a = true → PEqualNP.UniformTemplate.adj m x b = true → PEqualNP.UniformTemplate.adj m z b = true → PEqualNP.UniformTemplate.adj m x d = true → PEqualNP.UniformTemplate.adj m y d = true → PEqualNP.UniformTemplate.adj m x e = true → PEqualNP.UniformTemplate.adj m y e = true → PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m a e = true → PEqualNP.UniformTemplate.adj m b d = true →
    c x + c y + c z = 0) := by
  intro n m c proper x y z a b d e hx hy hz ha hb hd he
    hya hza hxb hzb hxd hyd hxe hye hab hae hbd
  have gadget : ∀ X Y Z A B D E : ZMod 3,
      ((Y ≠ A ∧ Z ≠ A) ∧ (X ≠ B ∧ Z ≠ B) ∧ (X ≠ D ∧ Y ≠ D)) ∧
      ((X ≠ E ∧ Y ≠ E) ∧ A ≠ B ∧ A ≠ E ∧ B ≠ D) → X + Y + Z = 0 := by
    set_option synthInstance.maxSize 4096 in decide +kernel
  exact gadget _ _ _ _ _ _ _
    ⟨⟨⟨proper _ _ hy ha hya, proper _ _ hz ha hza⟩,
       ⟨proper _ _ hx hb hxb, proper _ _ hz hb hzb⟩,
       proper _ _ hx hd hxd, proper _ _ hy hd hyd⟩,
     ⟨proper _ _ hx he hxe, proper _ _ hy he hye⟩, proper _ _ ha hb hab,
     proper _ _ ha he hae, proper _ _ hb hd hbd⟩
