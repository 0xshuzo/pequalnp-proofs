import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_25010 : (
  ∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (v : Fin n) (col : Fin n → Fin 3),
    (∀ u w, adj u w = adj w u) → (∀ u, adj u u = false) →
    (∀ u w, H u w = H w u) → (∀ u, H u u = false) → (∀ u w, adj u w = true → H u w = true) →
    (∀ x y, x ≠ y → H v x = true → H v y = true → H x y = true) →
    (∀ x, H v x = true → adj v x = true) →
    (¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) →
    (∀ u w, u ≠ v → w ≠ v → adj u w = true → col u ≠ col w) →
    (∀ u w, u ≠ v → w ≠ v → H u w = true → adj u w = false → col u = col w) →
    ∃ k : Fin 3,
      (∀ u w, adj u w = true → (if u = v then k else col u) ≠ (if w = v then k else col w)) ∧
      (∀ u w, H u w = true → adj u w = false → (if u = v then k else col u) = (if w = v then k else col w))
  ) := by
  intro n adj H v col hadj_sym hadj_irrefl hH_sym _ hadj_sub hH_clq hHv_adj hnoK4 hcol_prop hcol_eq
  have hfree : ∃ k : Fin 3, ∀ x : Fin n, adj v x = true → col x ≠ k := by
    apply Classical.byContradiction
    intro hno
    have hex : ∀ k : Fin 3, ∃ x : Fin n, adj v x = true ∧ col x = k := by
      intro k
      exact Classical.byContradiction fun h => hno ⟨k, fun x hx hc => h ⟨x, hx, hc⟩⟩
    obtain ⟨a0, ha0, hc0⟩ := hex 0
    obtain ⟨a1, ha1, hc1⟩ := hex 1
    obtain ⟨a2, ha2, hc2⟩ := hex 2
    have hnev : ∀ x : Fin n, adj v x = true → x ≠ v := by
      intro x hx hxv
      subst hxv
      rw [hadj_irrefl] at hx
      cases hx
    have hpair : ∀ x y : Fin n, adj v x = true → adj v y = true → col x ≠ col y → adj x y = true := by
      intro x y hx hy hxy
      have hne : x ≠ y := fun h => hxy (congrArg col h)
      have hHxy : H x y = true := hH_clq x y hne (hadj_sub v x hx) (hadj_sub v y hy)
      cases haxy : adj x y with
      | true => rfl
      | false =>
        exact False.elim (hxy (hcol_eq x y (hnev x hx) (hnev y hy) hHxy haxy))
    have h01 : adj a0 a1 = true := hpair a0 a1 ha0 ha1 (by rw [hc0, hc1]; decide)
    have h02 : adj a0 a2 = true := hpair a0 a2 ha0 ha2 (by rw [hc0, hc2]; decide)
    have h12 : adj a1 a2 = true := hpair a1 a2 ha1 ha2 (by rw [hc1, hc2]; decide)
    let f : Fin 4 → Fin n := fun i =>
      match i.val with
      | 0 => v
      | 1 => a0
      | 2 => a1
      | _ => a2
    apply hnoK4
    refine ⟨f, ?_⟩
    intro i j hij
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    rcases iv with _ | _ | _ | _ | _
    · rcases jv with _ | _ | _ | _ | _
      · exact False.elim (hij rfl)
      · exact ha0
      · exact ha1
      · exact ha2
      · omega
    · rcases jv with _ | _ | _ | _ | _
      · rw [hadj_sym]; exact ha0
      · exact False.elim (hij rfl)
      · exact h01
      · exact h02
      · omega
    · rcases jv with _ | _ | _ | _ | _
      · rw [hadj_sym]; exact ha1
      · rw [hadj_sym]; exact h01
      · exact False.elim (hij rfl)
      · exact h12
      · omega
    · rcases jv with _ | _ | _ | _ | _
      · rw [hadj_sym]; exact ha2
      · rw [hadj_sym]; exact h02
      · rw [hadj_sym]; exact h12
      · exact False.elim (hij rfl)
      · omega
    · omega
  obtain ⟨k, hk⟩ := hfree
  refine ⟨k, ?_, ?_⟩
  · intro u w huw
    by_cases huv : u = v <;> by_cases hwv : w = v
    · subst huv
      subst hwv
      rw [hadj_irrefl] at huw
      cases huw
    · subst huv
      simp only [ite_true, hwv, ite_false]
      exact (hk w huw).symm
    · subst hwv
      simp only [huv, ite_false, ite_true]
      exact hk u (by rwa [hadj_sym])
    · simp only [huv, hwv, ite_false]
      exact hcol_prop u w huv hwv huw
  · intro u w hHuw hadjuw
    by_cases huv : u = v
    · subst huv
      have h1 := hHv_adj w hHuw
      rw [h1] at hadjuw
      cases hadjuw
    · by_cases hwv : w = v
      · subst hwv
        have h1 := hHv_adj u (by rwa [hH_sym])
        rw [hadj_sym, h1] at hadjuw
        cases hadjuw
      · simp only [huv, hwv, ite_false]
        exact hcol_eq u w huv hwv hHuw hadjuw
