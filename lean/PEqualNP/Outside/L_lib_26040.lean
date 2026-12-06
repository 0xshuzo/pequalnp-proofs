import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26040 : (∀ (Cl Cn : List (List ℕ)) (N c0 : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  (∀ d : ℕ, d < Cl.length → ∀ p : ℕ, p < (Cl.getD d []).length → (Cl.getD d []).getD p 0 / 2 < N) →
  Cn.length = Cl.length →
  (∀ d : ℕ, d < Cl.length → ∃ X : List ℕ, Cn.getD d [] = Cl.getD d [] ++ X ∧ ∀ l : ℕ, l ∈ X → N ≤ l / 2) →
  c0 < Cl.length →
  0 < (Cl.getD c0 []).length →
  (Cl.getD c0 []).length < (Cn.getD c0 []).length →
  (∃ A : ℕ → Bool, ∀ d : ℕ, d < Cl.length → d ≠ c0 → naeL Cl A d) →
  ∃ A : ℕ → Bool, ∀ d : ℕ, d < Cn.length → naeL Cn A d) := by
  intro Cl Cn N c0 naeL hbound hlen hext hc hpos hlong hgood
  obtain ⟨A, hA⟩ := hgood
  obtain ⟨X, hx, hfresh⟩ := hext c0 hc
  cases X with
  | nil => rw [hx, List.append_nil] at hlong; exact (Nat.lt_irrefl _ hlong).elim
  | cons l ls =>
    let old := (Cl.getD c0 []).getD 0 0
    let v := A (old / 2) != (old % 2 == 1)
    let sign := l % 2 == 1
    let B := fun i => if i < N then A i else (!v != sign)
    have hprefix (d p : ℕ) (hd : d < Cl.length) (hp : p < (Cl.getD d []).length) :
        (Cn.getD d []).getD p 0 = (Cl.getD d []).getD p 0 := by
      obtain ⟨Y, hy, _⟩ := hext d hd
      rw [hy]
      exact congrArg (fun o : Option ℕ => o.getD 0) (List.getElem?_append_left hp)
    have longer (d : ℕ) (hd : d < Cl.length) :
        (Cl.getD d []).length ≤ (Cn.getD d []).length := by
      obtain ⟨Y, hy, _⟩ := hext d hd
      rw [hy, List.length_append]
      omega
    refine ⟨B, ?_⟩
    intro d hd
    have hd' : d < Cl.length := hlen ▸ hd
    by_cases he : d = c0
    · subst d
      refine ⟨0, lt_trans hpos hlong, (Cl.getD c0 []).length, hlong, ?_⟩
      have hl : (Cn.getD c0 []).getD (Cl.getD c0 []).length 0 = l := by
        rw [hx]
        simp [List.getD]
      rw [hprefix c0 0 hc hpos, hl]
      have ho : old / 2 < N := hbound c0 hc 0 hpos
      have hn := hfresh l (List.mem_cons_self ..)
      change (B (old / 2) != (old % 2 == 1)) ≠ (B (l / 2) != sign)
      simp only [B, ite_eq_left ho, ite_eq_right (Nat.not_lt.mpr hn)]
      change v ≠ ((!v != sign) != sign)
      cases v <;> cases sign <;> decide
    · obtain ⟨p, hp, q, hq, hpq⟩ := hA d hd' he
      refine ⟨p, lt_of_lt_of_le hp (longer d hd'), q, lt_of_lt_of_le hq (longer d hd'), ?_⟩
      rw [hprefix d p hd' hp, hprefix d q hd' hq]
      simpa only [B, ite_eq_left (hbound d hd' p hp), ite_eq_left (hbound d hd' q hq)] using hpq
