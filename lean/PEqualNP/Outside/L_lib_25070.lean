import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25070_aux

theorem sig_fix : ∀ j x : Fin 3, Equiv.swap (j + 1) (j + 2) x = x ↔ x = j := by decide
theorem sig_j : ∀ j x : Fin 3, Equiv.swap (j + 1) (j + 2) x = j ↔ x = j := by decide
theorem third : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → y = x := by decide
theorem succ_ne : ∀ x : Fin 3, x + 1 ≠ x := by decide

theorem main :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    (∀ k : Fin 3, ∃ v, c v = k) →
    ∀ (z : Fin s) (K : Finset (Fin s)), z ∉ K →
    (∀ x y, x ∈ K → Adj x y → y ≠ z → y ∈ K) →
    K = ∅ ∨ ∀ x, x ≠ z → x ∈ K := by
  intro s Adj hsym c hc huniq hall z K hzK hcl
  have iso : ∀ w, (∀ y, ¬ Adj w y) → False := by
    intro w hw
    have hprop : ∀ a b, Adj a b →
        Function.update c w (c w + 1) a ≠ Function.update c w (c w + 1) b := by
      intro a b hab
      by_cases ha : a = w
      · rw [ha] at hab; exact absurd hab (hw b)
      by_cases hb : b = w
      · rw [hb] at hab; exact absurd (hsym a w hab) (hw a)
      rw [Function.update_apply, Function.update_apply, if_neg ha, if_neg hb]
      exact hc a b hab
    obtain ⟨π, hπ⟩ := huniq _ hprop
    obtain ⟨u, hu⟩ := hall (c w + 1)
    have huw : u ≠ w := fun h => succ_ne (c w) (by rw [← hu, h])
    have e1 := hπ u
    rw [Function.update_apply, if_neg huw, hu] at e1
    have e2 := hπ w
    rw [Function.update_apply, if_pos rfl] at e2
    exact succ_ne (c w) (π.injective (e1.symm.trans e2))
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨k0, hk0⟩, x0, hx0z, hx0K⟩ := hcon
  have hA : ∃ w, w ∈ K ∧ c w ≠ c z := by
    by_contra hA
    push_neg at hA
    apply iso k0
    intro y hy
    by_cases hyz : y = z
    · rw [hyz] at hy; exact hc k0 z hy (hA k0 hk0)
    · exact hc k0 y hy ((hA k0 hk0).trans (hA y (hcl k0 y hk0 hy hyz)).symm)
  obtain ⟨w, hwK, hwz⟩ := hA
  set L : Finset (Fin s) := Finset.univ.filter (fun y => y ∉ K ∧ y ≠ z) with hL
  have hmemL : ∀ y, y ∈ L ↔ (y ∉ K ∧ y ≠ z) := fun y => by
    rw [hL, Finset.mem_filter]; simp
  have hclL : ∀ x y, x ∈ L → Adj x y → y ≠ z → y ∈ L := by
    intro x y hx hxy hyz
    rw [hmemL] at hx ⊢
    exact ⟨fun hyK => hx.1 (hcl y x hyK (hsym x y hxy) hx.2), hyz⟩
  have hprop : ∀ u v, Adj u v →
      (if u ∈ L then Equiv.swap (c z + 1) (c z + 2) (c u) else c u) ≠
        (if v ∈ L then Equiv.swap (c z + 1) (c z + 2) (c v) else c v) := by
    intro u v huv
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · rw [if_pos hu, if_pos hv]
      exact fun h => hc u v huv ((Equiv.swap _ _).injective h)
    · rw [if_pos hu, if_neg hv]
      have hvz : v = z := by
        by_contra hvz
        exact hv (hclL u v hu huv hvz)
      intro h
      have h' : Equiv.swap (c z + 1) (c z + 2) (c u) = c z := by rw [h, hvz]
      exact hc u v huv (by rw [(sig_j (c z) (c u)).1 h', hvz])
    · rw [if_neg hu, if_pos hv]
      have huz : u = z := by
        by_contra huz
        exact hu (hclL v u hv (hsym u v huv) huz)
      intro h
      have h' : Equiv.swap (c z + 1) (c z + 2) (c v) = c z := by rw [← h, huz]
      exact hc u v huv (by rw [(sig_j (c z) (c v)).1 h', huz])
    · rw [if_neg hu, if_neg hv]
      exact hc u v huv
  obtain ⟨π, hπ⟩ := huniq _ hprop
  have hzL : z ∉ L := fun h => ((hmemL z).1 h).2 rfl
  have hwL : w ∉ L := fun h => ((hmemL w).1 h).1 hwK
  have fz : π (c z) = c z := by
    have := hπ z
    rw [if_neg hzL] at this
    exact this.symm
  have fw : π (c w) = c w := by
    have := hπ w
    rw [if_neg hwL] at this
    exact this.symm
  have fid : ∀ x, π x = x := by
    intro x
    by_cases h1 : x = c z
    · rw [h1, fz]
    by_cases h2 : x = c w
    · rw [h2, fw]
    exact third (c z) (c w) x (π x) (Ne.symm hwz) h1 h2
      (fun h => h1 (π.injective (h.trans fz.symm))) (fun h => h2 (π.injective (h.trans fw.symm)))
  have hLj : ∀ y, y ∈ L → c y = c z := by
    intro y hy
    have := hπ y
    rw [if_pos hy, fid] at this
    exact (sig_fix (c z) (c y)).1 this
  have hx0L : x0 ∈ L := (hmemL x0).2 ⟨hx0K, hx0z⟩
  apply iso x0
  intro y hy
  by_cases hyz : y = z
  · rw [hyz] at hy; exact hc x0 z hy (hLj x0 hx0L)
  · exact hc x0 y hy ((hLj x0 hx0L).trans (hLj y (hclL x0 y hx0L hy hyz)).symm)

end PEqualNP.Outside.L_lib_25070_aux

theorem PEqualNP.Outside.L_lib_25070 :
  ∀ (s : ℕ) (Adj : Fin s → Fin s → Prop),
    (∀ x y, Adj x y → Adj y x) →
    ∀ c : Fin s → Fin 3, (∀ x y, Adj x y → c x ≠ c y) →
    (∀ c' : Fin s → Fin 3, (∀ x y, Adj x y → c' x ≠ c' y) →
      ∃ π : Equiv.Perm (Fin 3), ∀ v, c' v = π (c v)) →
    (∀ k : Fin 3, ∃ v, c v = k) →
    ∀ (z : Fin s) (K : Finset (Fin s)), z ∉ K →
    (∀ x y, x ∈ K → Adj x y → y ≠ z → y ∈ K) →
    K = ∅ ∨ ∀ x, x ≠ z → x ∈ K := by
  exact PEqualNP.Outside.L_lib_25070_aux.main
