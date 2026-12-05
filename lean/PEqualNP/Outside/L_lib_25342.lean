import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25342 :
    ∀ (nv : ℕ) (cl : List (ℕ × ℕ × ℕ)) (m : ℕ),
      (∀ t ∈ cl, t.1 < 3 + nv ∧ t.2.1 < 3 + nv ∧ t.2.2 < 3 + nv ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) →
      let n : ℕ := 3 + nv + 4 * cl.length;
      let e : ℕ → ℕ → Prop := fun u v =>
        (u < v ∧ v < 3) ∨
        (∃ j : ℕ, ∃ t : ℕ × ℕ × ℕ, cl[j]? = some t ∧
          ((u = t.2.1 ∧ v = 3 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 3 + nv + 4 * j) ∨ (u = t.1 ∧ v = 4 + nv + 4 * j) ∨ (u = t.2.2 ∧ v = 4 + nv + 4 * j) ∨ (u = t.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 5 + nv + 4 * j) ∨ (u = t.1 ∧ v = 6 + nv + 4 * j) ∨ (u = t.2.1 ∧ v = 6 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 4 + nv + 4 * j) ∨ (u = 3 + nv + 4 * j ∧ v = 6 + nv + 4 * j) ∨ (u = 4 + nv + 4 * j ∧ v = 5 + nv + 4 * j)));
      (∀ u v : ℕ, u < n → v < n → (PEqualNP.UniformTemplate.adj m u v = true ↔ (e u v ∨ e v u))) →
      PEqualNP.UniformTemplate.threeCol n m = true →
        ∃ x : ℕ → ZMod 3, x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 2 ∧ ∀ t ∈ cl, x t.1 + x t.2.1 + x t.2.2 = 0 := by
  intro nv cl m hcl n e hadj h3
  unfold PEqualNP.UniformTemplate.threeCol at h3
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨c, _, hc⟩
  have hprop0 : ∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true →
      (PEqualNP.UniformTemplate.dig 3 c (u + 1) : ZMod 3) ≠
      (PEqualNP.UniformTemplate.dig 3 c (v + 1) : ZMod 3) := by
    intro u v hu hv huv heq
    rw [List.all_eq_true] at hc
    have h1 := hc u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    have hdu : PEqualNP.UniformTemplate.dig 3 c (u + 1) < 3 := by
      unfold PEqualNP.UniformTemplate.dig
      exact Nat.mod_lt _ (by decide)
    have hdv : PEqualNP.UniformTemplate.dig 3 c (v + 1) < 3 := by
      unfold PEqualNP.UniformTemplate.dig
      exact Nat.mod_lt _ (by decide)
    have hnat : PEqualNP.UniformTemplate.dig 3 c (u + 1) = PEqualNP.UniformTemplate.dig 3 c (v + 1) := by
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hdu, ZMod.val_natCast_of_lt hdv] at hval
      exact hval
    simp [huv, hnat] at h2
  let c0 : ℕ → ZMod 3 := fun u => (PEqualNP.UniformTemplate.dig 3 c (u + 1) : ZMod 3)
  have h01 : c0 0 ≠ c0 1 := hprop0 0 1 (by omega) (by omega) ((hadj 0 1 (by omega) (by omega)).mpr (Or.inl (Or.inl ⟨by omega, by omega⟩)))
  have h02 : c0 0 ≠ c0 2 := hprop0 0 2 (by omega) (by omega) ((hadj 0 2 (by omega) (by omega)).mpr (Or.inl (Or.inl ⟨by omega, by omega⟩)))
  have h12 : c0 1 ≠ c0 2 := hprop0 1 2 (by omega) (by omega) ((hadj 1 2 (by omega) (by omega)).mpr (Or.inl (Or.inl ⟨by omega, by omega⟩)))
  let π : ZMod 3 → ZMod 3 := fun z => if z = c0 0 then 0 else if z = c0 1 then 1 else 2
  have hπ_inj : ∀ a b : ZMod 3, π a = π b → a = b := by
    have haux : ∀ (z0 z1 z2 a b : Fin 3), z0 ≠ z1 → z0 ≠ z2 → z1 ≠ z2 →
        (if a = z0 then (0 : ZMod 3) else if a = z1 then 1 else 2) =
        (if b = z0 then (0 : ZMod 3) else if b = z1 then 1 else 2) → a = b := by decide
    intro a b hab
    exact haux (c0 0) (c0 1) (c0 2) a b h01 h02 h12 hab
  let x : ℕ → ZMod 3 := fun u => π (c0 u)
  have hprop : ∀ u v : ℕ, u < n → v < n → e u v → x u ≠ x v := by
    intro u v hu hv hev hxy
    exact hprop0 u v hu hv ((hadj u v hu hv).mpr (Or.inl hev)) (hπ_inj _ _ hxy)
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · simp [x, π]
  · simp [x, π, h01.symm]
  · simp [x, π, h02.symm, h12.symm]
  · intro t ht
    rcases List.mem_iff_getElem?.mp ht with ⟨j, hj⟩
    have hjlt : j < cl.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hj
      cases hj
    have htb := hcl t ht
    have hgad : ∀ (xa xb xd y0 y1 y2 y3 : ZMod 3),
        xb ≠ y0 → xd ≠ y0 → xa ≠ y1 → xd ≠ y1 → xa ≠ y2 → xb ≠ y2 →
        xa ≠ y3 → xb ≠ y3 → y0 ≠ y1 → y0 ≠ y3 → y1 ≠ y2 →
        xa + xb + xd = 0 := by
      have huniq : ∀ (a b c d : ZMod 3), a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c = d := by decide
      have hsum : ∀ (a b c : ZMod 3), a = b → b = c → a + b + c = 0 := by decide
      have hsum' : ∀ (a b c : ZMod 3), a ≠ b → a ≠ c → b ≠ c → a + b + c = 0 := by decide
      intro xa xb xd y0 y1 y2 y3 hby0 hdy0 hay1 hdy1 hay2 hby2 hay3 hby3 hy01 hy03 hy12
      by_cases hab : xa = xb
      · by_cases had : xa = xd
        · exact hsum xa xb xd hab (hab.symm.trans had)
        · exact absurd (huniq xa xd y0 y1 had (hab ▸ hby0) hdy0 hay1 hdy1) hy01
      · by_cases had : xa = xd
        · exact absurd (huniq xa xb y0 y3 hab (had ▸ hdy0) hby0 hay3 hby3) hy03
        · by_cases hbd : xb = xd
          · exact absurd (huniq xa xb y1 y2 hab hay1 (hbd ▸ hdy1) hay2 hby2) hy12
          · exact hsum' xa xb xd hab had hbd
    refine hgad (x t.1) (x t.2.1) (x t.2.2)
      (x (3 + nv + 4 * j)) (x (4 + nv + 4 * j)) (x (5 + nv + 4 * j)) (x (6 + nv + 4 * j))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
    · exact hprop _ _ (by omega) (by omega) (Or.inr ⟨j, t, hj, by simp⟩)
