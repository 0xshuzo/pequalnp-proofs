import PEqualNP.Defs
import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_25037

private theorem offColor {k : ℕ} {S : Finset (Fin k)} (hS : 2 ≤ S.card) (y : Fin k) :
    ∃ x, x ∈ S ∧ x ≠ y := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  by_cases hay : a = y
  · exact ⟨b, hb, fun h => hab (hay.trans h.symm)⟩
  · exact ⟨a, ha, hay⟩

private theorem aColor {k : ℕ} {S : Finset (Fin k)} (hS : 2 ≤ S.card) : ∃ x, x ∈ S := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  exact ⟨a, ha⟩

private def nxt {n : ℕ} (hn : 0 < n) (u : Fin n) : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ hn⟩

private theorem greedy {n k : ℕ} (L : Fin n → Finset (Fin k)) (hL : ∀ z, 2 ≤ (L z).card) (y : Fin k) :
    ∀ (m : ℕ) (w : Fin (m + 1) → Fin n), Function.Injective w →
      ∃ c : Fin n → Fin k, (∀ z, c z ∈ L z) ∧ c (w 0) ≠ y ∧
        ∀ p q : Fin (m + 1), p.val + 1 = q.val → c (w q) ≠ c (w p) := by
  have hall : ∀ z : Fin n, ∃ x : Fin k, x ∈ L z := fun z => aColor (hL z)
  intro m
  induction m with
  | zero =>
    intro w hw
    obtain ⟨x, hx, hxy⟩ := offColor (hL (w 0)) y
    refine ⟨fun z => if z = w 0 then x else Classical.choose (hall z), ?_, ?_, ?_⟩
    · intro z
      by_cases h : z = w 0
      · show (if z = w 0 then x else Classical.choose (hall z)) ∈ L z
        rw [if_pos h, h]
        exact hx
      · show (if z = w 0 then x else Classical.choose (hall z)) ∈ L z
        rw [if_neg h]
        exact Classical.choose_spec (hall z)
    · show (if w 0 = w 0 then x else Classical.choose (hall (w 0))) ≠ y
      rw [if_pos rfl]
      exact hxy
    · intro p q h
      have hq := q.isLt
      omega
  | succ m ih =>
    intro w hw
    obtain ⟨c, hc, hc0, hcs⟩ := ih (w ∘ Fin.castSucc) (fun a b h => Fin.castSucc_inj.mp (hw h))
    have hlast : ∀ i : Fin (m + 1), w (Fin.castSucc i) ≠ w (Fin.last (m + 1)) := by
      intro i h
      have h2 := congrArg Fin.val (hw h)
      simp only [Fin.val_castSucc, Fin.val_last] at h2
      have hi := i.isLt
      omega
    have hne0 : w 0 ≠ w (Fin.last (m + 1)) := hlast 0
    obtain ⟨x, hx, hxne⟩ :=
      offColor (hL (w (Fin.last (m + 1)))) (c (w (Fin.castSucc ⟨m, by omega⟩)))
    refine ⟨fun z => if z = w (Fin.last (m + 1)) then x else c z, ?_, ?_, ?_⟩
    · intro z
      by_cases h : z = w (Fin.last (m + 1))
      · show (if z = w (Fin.last (m + 1)) then x else c z) ∈ L z
        rw [if_pos h, h]
        exact hx
      · show (if z = w (Fin.last (m + 1)) then x else c z) ∈ L z
        rw [if_neg h]
        exact hc z
    · show (if w 0 = w (Fin.last (m + 1)) then x else c (w 0)) ≠ y
      rw [if_neg hne0]
      exact hc0
    · intro p q h
      rcases p with ⟨pv, hp⟩
      rcases q with ⟨qv, hq⟩
      have hval : pv + 1 = qv := h
      by_cases hq1 : qv = m + 1
      · subst hq1
        have hpv : pv = m := by omega
        subst pv
        have eqlast : w (⟨m + 1, hq⟩ : Fin (m + 1 + 1)) = w (Fin.last (m + 1)) := rfl
        show (if w ⟨m + 1, hq⟩ = w (Fin.last (m + 1)) then x else c (w ⟨m + 1, hq⟩)) ≠
          (if w ⟨m, hp⟩ = w (Fin.last (m + 1)) then x else c (w ⟨m, hp⟩))
        rw [eqlast, if_pos rfl, if_neg (fun hh => hlast ⟨m, by omega⟩ hh)]
        exact hxne
      · have e1 : (⟨qv, hq⟩ : Fin (m + 2)) = Fin.castSucc (⟨qv, by omega⟩ : Fin (m + 1)) := rfl
        have e2 : (⟨pv, hp⟩ : Fin (m + 2)) = Fin.castSucc (⟨pv, by omega⟩ : Fin (m + 1)) := rfl
        show (if w ⟨qv, hq⟩ = w (Fin.last (m + 1)) then x else c (w ⟨qv, hq⟩)) ≠
          (if w ⟨pv, hp⟩ = w (Fin.last (m + 1)) then x else c (w ⟨pv, hp⟩))
        rw [e1, e2, if_neg (hlast _), if_neg (hlast _)]
        exact hcs _ _ hval

private def walk (n : ℕ) (h : 3 ≤ n) (i : Fin (n - 3 + 1)) : Fin n :=
  ⟨n - 1 - i.val, by have hi := i.isLt; omega⟩

private theorem walk_val (n : ℕ) (h : 3 ≤ n) (i : Fin (n - 3 + 1)) :
    (walk n h i).val = n - 1 - i.val := rfl

private theorem main' (j k n : ℕ) (hn2 : n = 2 * j + 2) (L : Fin n → Finset (Fin k))
    (hL : ∀ v, 2 ≤ (L v).card) :
    ∃ c : Fin n → Fin k, (∀ v, c v ∈ L v) ∧
      ∀ u v : Fin n, (u.val + 1) % n = v.val → c u ≠ c v := by
  have hn : 0 < n := by omega
  have step : (∃ c : Fin n → Fin k, (∀ z, c z ∈ L z) ∧ ∀ z, c z ≠ c (nxt hn z)) →
      ∃ c : Fin n → Fin k, (∀ v, c v ∈ L v) ∧
        ∀ u v : Fin n, (u.val + 1) % n = v.val → c u ≠ c v := by
    rintro ⟨c, hm, hp⟩
    refine ⟨c, hm, fun u v h => ?_⟩
    have hv : v = nxt hn u := Fin.eq_of_val_eq h.symm
    rw [hv]
    exact hp u
  rcases Nat.eq_zero_or_pos j with hj0 | hj1
  · subst hj0
    have hn2' : n = 2 := by simp only [mul_zero, zero_add] at hn2; exact hn2
    subst hn2'
    obtain ⟨x, hx⟩ := aColor (hL ⟨0, by omega⟩)
    obtain ⟨y, hy, hne⟩ := offColor (hL ⟨1, by omega⟩) x
    refine ⟨fun v => if v.val = 0 then x else y, ?_, ?_⟩
    · intro v
      show (if v.val = 0 then x else y) ∈ L v
      by_cases h : v.val = 0
      · have hv0 : v = ⟨0, by omega⟩ := Fin.eq_of_val_eq h
        rw [if_pos h, hv0]
        exact hx
      · have hv1 : v = ⟨1, by omega⟩ := Fin.eq_of_val_eq (by show v.val = 1; have hv := v.isLt; omega)
        rw [if_neg h, hv1]
        exact hy
    · intro u v h
      show (if u.val = 0 then x else y) ≠ (if v.val = 0 then x else y)
      have hu : u.val = 0 ∧ v.val = 1 ∨ u.val = 1 ∧ v.val = 0 := by
        have hul := u.isLt
        have hvl := v.isLt
        omega
      rcases hu with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [if_pos h0, if_neg (by omega)]
        exact hne.symm
      · rw [if_neg (by omega), if_pos h1]
        exact hne
  · apply step
    by_cases hall : ∀ z : Fin n, L z ⊆ L (nxt hn z)
    · have htwo : 1 < (L ⟨0, by omega⟩).card := by
        have h0 := hL ⟨0, by omega⟩
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
      have hsub : ∀ (i : ℕ) (h : i < n), a ∈ L (⟨i, h⟩ : Fin n) ∧ b ∈ L (⟨i, h⟩ : Fin n) := by
        intro i
        induction i with
        | zero => intro _; exact ⟨ha, hb⟩
        | succ i ih =>
          intro h
          obtain ⟨ha1, hb1⟩ := ih (by omega)
          have e : nxt hn (⟨i, by omega⟩ : Fin n) = ⟨i + 1, h⟩ := by
            apply Fin.eq_of_val_eq
            show (i + 1) % n = i + 1
            exact Nat.mod_eq_of_lt h
          have hs : L (⟨i, by omega⟩ : Fin n) ⊆ L (⟨i + 1, h⟩) := by
            rw [← e]
            exact hall _
          exact ⟨hs ha1, hs hb1⟩
      refine ⟨fun v => if v.val % 2 = 0 then a else b, ?_, ?_⟩
      · intro v
        obtain ⟨h1, h2⟩ := hsub v.val v.isLt
        show (if v.val % 2 = 0 then a else b) ∈ L v
        by_cases h : v.val % 2 = 0
        · rw [if_pos h]; exact h1
        · rw [if_neg h]; exact h2
      · intro z
        show (if z.val % 2 = 0 then a else b) ≠ (if (nxt hn z).val % 2 = 0 then a else b)
        have hval : (nxt hn z).val = (z.val + 1) % n := rfl
        rw [hval]
        by_cases hu : z.val + 1 < n
        · rw [Nat.mod_eq_of_lt hu]
          by_cases p1 : z.val % 2 = 0
          · rw [if_pos p1, if_neg (by omega)]
            exact hab
          · rw [if_neg p1, if_pos (by omega)]
            exact fun h => hab h.symm
        · have hu2 : z.val + 1 = n := by
            have hzl := z.isLt
            omega
          have e : (z.val + 1) % n = 0 := by
            rw [hu2]
            exact Nat.mod_self n
          rw [e, if_neg (by omega), if_pos rfl]
          exact fun h => hab h.symm
    · obtain ⟨u, hu⟩ : ∃ u, ¬ L u ⊆ L (nxt hn u) :=
        Classical.byContradiction fun hcon =>
          hall (fun z => Classical.byContradiction fun hz => hcon ⟨z, hz⟩)
      obtain ⟨x, hxu, hxv⟩ : ∃ x, x ∈ L u ∧ x ∉ L (nxt hn u) :=
        Classical.byContradiction fun h =>
          hu (fun z hz => Classical.byContradiction fun hnv => h ⟨z, hz, hnv⟩)
      set t := n - u.val with htdef
      have hut : u.val < n := u.isLt
      let R : Fin n → Fin n := fun z => ⟨(z.val + t) % n, Nat.mod_lt _ hn⟩
      let R' : Fin n → Fin n := fun z => ⟨(z.val + (n - t)) % n, Nat.mod_lt _ hn⟩
      have hRR' : ∀ z, R' (R z) = z := by
        intro z
        apply Fin.eq_of_val_eq
        show ((z.val + t) % n + (n - t)) % n = z.val
        rw [Nat.mod_add_mod]
        have h2 : z.val + t + (n - t) = z.val + n := by
          have ht2 : t = n - u.val := htdef
          omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
      have hRu : R u = ⟨0, hn⟩ := by
        apply Fin.eq_of_val_eq
        show (u.val + t) % n = 0
        rw [htdef, Nat.add_sub_cancel' (by omega), Nat.mod_self]
      have hRnext : ∀ z, R (nxt hn z) = nxt hn (R z) := by
        intro z
        apply Fin.eq_of_val_eq
        show ((z.val + 1) % n + t) % n = ((z.val + t) % n + 1) % n
        rw [Nat.mod_add_mod, Nat.mod_add_mod]
        congr 1
        omega
      have hnext0 : nxt hn ⟨0, hn⟩ = ⟨1, by omega⟩ := by
        apply Fin.eq_of_val_eq
        show (0 + 1) % n = 1
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hR'u : R' ⟨0, hn⟩ = u := by
        rw [← hRu, hRR']
      have hR'v : R' ⟨1, by omega⟩ = nxt hn u := by
        rw [← hnext0, ← hRu, ← hRnext u, hRR']
      set L' : Fin n → Finset (Fin k) := L ∘ R' with hL'def
      have hL' : ∀ z, 2 ≤ (L' z).card := fun z => hL (R' z)
      have hx0 : x ∈ L' ⟨0, hn⟩ := by
        have e : L' ⟨0, hn⟩ = L u := by simp only [hL'def, Function.comp_apply, hR'u]
        rw [e]
        exact hxu
      have hxout : x ∉ L' ⟨1, by omega⟩ := by
        have e : L' ⟨1, by omega⟩ = L (nxt hn u) := by
          simp only [hL'def, Function.comp_apply, hR'v]
        rw [e]
        exact hxv
      suffices h : ∃ c' : Fin n → Fin k, (∀ z, c' z ∈ L' z) ∧ ∀ z, c' z ≠ c' (nxt hn z) by
        obtain ⟨c', hm, hp⟩ := h
        refine ⟨fun z => c' (R z), ?_, ?_⟩
        · intro z
          have h1 := hm (R z)
          simp only [hL'def, Function.comp_apply, hRR'] at h1
          exact h1
        · intro z
          have h2 := hp (R z)
          rw [← hRnext z] at h2
          exact h2
      have hn4 : 3 ≤ n := by omega
      have hw : Function.Injective (walk n hn4) := by
        intro a b h
        apply Fin.eq_of_val_eq
        have h2 := congrArg Fin.val h
        simp only [walk, Fin.val_mk] at h2
        have ha := a.isLt
        have hb := b.isLt
        omega
      obtain ⟨c₀, hc₀, hc₀0, hc₀s⟩ := greedy L' hL' x (n - 3) (walk n hn4) hw
      have hwl : walk n hn4 ⟨n - 3, by omega⟩ = ⟨2, by omega⟩ := by
        apply Fin.eq_of_val_eq
        show n - 1 - (n - 3) = 2
        omega
      obtain ⟨x1, hx1m, hx1n⟩ := offColor (hL' ⟨1, by omega⟩) (c₀ (walk n hn4 ⟨n - 3, by omega⟩))
      refine ⟨fun z => if z.val = 0 then x else if z.val = 1 then x1 else c₀ z, ?_, ?_⟩
      · intro z
        show (if z.val = 0 then x else if z.val = 1 then x1 else c₀ z) ∈ L' z
        by_cases h0 : z.val = 0
        · have hz0 : z = ⟨0, hn⟩ := Fin.eq_of_val_eq h0
          rw [if_pos h0, hz0]
          exact hx0
        · rw [if_neg h0]
          by_cases h1 : z.val = 1
          · have hz1 : z = ⟨1, by omega⟩ := Fin.eq_of_val_eq h1
            rw [if_pos h1, hz1]
            exact hx1m
          · rw [if_neg h1]
            exact hc₀ z
      · intro z
        show (if z.val = 0 then x else if z.val = 1 then x1 else c₀ z) ≠
          (if (nxt hn z).val = 0 then x else if (nxt hn z).val = 1 then x1 else c₀ (nxt hn z))
        have hval : (nxt hn z).val = (z.val + 1) % n := rfl
        rw [hval]
        rcases z with ⟨zv, hz⟩
        by_cases h0 : zv = 0
        · subst h0
          have e1 : (0 + 1) % n = 0 + 1 := Nat.mod_eq_of_lt (by omega)
          rw [if_pos rfl, e1, if_neg (by omega), if_pos rfl]
          intro hh
          exact hxout (by rw [hh]; exact hx1m)
        · by_cases h1 : zv = 1
          · subst h1
            have e2 : (1 + 1) % n = 1 + 1 := Nat.mod_eq_of_lt (by omega)
            have e3 : nxt hn (⟨1, hz⟩ : Fin n) = walk n hn4 ⟨n - 3, by omega⟩ := by
              apply Fin.eq_of_val_eq
              show (1 + 1) % n = (walk n hn4 ⟨n - 3, by omega⟩).val
              rw [walk_val, Nat.mod_eq_of_lt (by omega), Fin.val_mk]
              omega
            rw [if_neg (by omega), if_pos rfl, e2, if_neg (by omega), if_neg (by omega), e3]
            exact hx1n
          · by_cases hl : zv = n - 1
            · subst hl
              have e4 : (n - 1 + 1) % n = 0 := by
                rw [Nat.sub_add_cancel (by omega)]
                exact Nat.mod_self n
              rw [if_neg (by omega), if_neg (by omega), e4, if_pos rfl]
              have e5 : (⟨n - 1, hz⟩ : Fin n) = walk n hn4 ⟨0, by omega⟩ := by
                apply Fin.eq_of_val_eq
                show n - 1 = (walk n hn4 ⟨0, by omega⟩).val
                rw [walk_val, Fin.val_mk]
                omega
              rw [e5]
              exact hc₀0
            · have em : (zv + 1) % n = zv + 1 := Nat.mod_eq_of_lt (by omega)
              rw [if_neg h0, if_neg h1, em, if_neg (by omega), if_neg (by omega)]
              have e6 : (⟨zv, hz⟩ : Fin n) = walk n hn4 ⟨n - 1 - zv, by omega⟩ := by
                apply Fin.eq_of_val_eq
                show zv = (walk n hn4 ⟨n - 1 - zv, by omega⟩).val
                rw [walk_val, Fin.val_mk]
                omega
              have e7 : nxt hn (⟨zv, hz⟩ : Fin n) = walk n hn4 ⟨n - 1 - (zv + 1), by omega⟩ := by
                apply Fin.eq_of_val_eq
                show (zv + 1) % n = (walk n hn4 ⟨n - 1 - (zv + 1), by omega⟩).val
                rw [walk_val, Nat.mod_eq_of_lt (by omega), Fin.val_mk]
                omega
              rw [e7, e6]
              exact hc₀s _ _ (by show n - 1 - (zv + 1) + 1 = n - 1 - zv; omega)

end PEqualNP.Outside.L_lib_25037

theorem PEqualNP.Outside.L_lib_25037 : (
  ∀ (j k : ℕ) (L : Fin (2 * j + 2) → Finset (Fin k)), (∀ v, 2 ≤ (L v).card) →
    ∃ c : Fin (2 * j + 2) → Fin k, (∀ v, c v ∈ L v) ∧
      ∀ u v : Fin (2 * j + 2), (u.val + 1) % (2 * j + 2) = v.val → c u ≠ c v
  ) := by
  intro j k L hL
  exact PEqualNP.Outside.L_lib_25037.main' j k (2 * j + 2) rfl L hL
