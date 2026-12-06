import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28876

theorem walk_of_closed (N : List (List ℕ)) (S : ℕ → Prop)
    (hS : ∀ a, S a → ∃ u ∈ N.getD a [], S u) (s : ℕ) (hs : S s) :
    ∃ p : ℕ → ℕ, p 0 = s ∧ (∀ i, p (i + 1) ∈ N.getD (p i) []) ∧ ∀ i, S (p i) := by
  classical
  let f : {a // S a} → {a // S a} := fun a => ⟨Classical.choose (hS a.1 a.2), (Classical.choose_spec (hS a.1 a.2)).2⟩
  refine ⟨fun i => (f^[i] ⟨s, hs⟩).1, rfl, ?_, fun i => (f^[i] ⟨s, hs⟩).2⟩
  intro i
  simp only [Function.iterate_succ_apply']
  exact (Classical.choose_spec (hS _ (f^[i] ⟨s, hs⟩).2)).1

end PEqualNP.Outside.L_lib_28876

theorem PEqualNP.Outside.L_lib_28876 : (
  ∀ (N : List (List ℕ)) (x y s t : ℕ),
    let M : List (List ℕ) :=
      ((N.map (fun l => l.map (fun u => if u = x then y else u))).set y
        ((N.getD y []).filter (fun u => decide (u ≠ x)))).set x []
    let sM : ℕ := if s = x then y else s
    let tM : ℕ := if t = x then y else t
    (∀ w : ℕ, w < N.length → ∀ u : ℕ, u ∈ N.getD w [] → u < N.length) →
    x < N.length → y < N.length → s < N.length → t < N.length →
    x ≠ y → y ∈ N.getD x [] → ¬ (x = s ∧ y = t) → ¬ (x = t ∧ y = s) →
    (∃ p q : ℕ → ℕ, p 0 = sM ∧ q 0 = tM ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) →
    (∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N x y s t M sM tM _hb hx hy _hs _ht hxy hyx _hst _hts ⟨p, q, hp0, hq0, hstep, hdis⟩
  classical
  have hlen : ∀ l : List (List ℕ), (l.map (fun l => l.map (fun u => if u = x then y else u))).length = l.length := by
    intro l; simp

  have hMx : M.getD x [] = [] := by
    simp [M, List.getD_eq_getElem?_getD, List.getElem?_set, hx]
  have hMy : ∀ u, u ∈ M.getD y [] → u ∈ N.getD y [] ∧ u ≠ x := by
    intro u hu
    simp [M, List.getD_eq_getElem?_getD, hy, List.getElem_set, hxy] at hu
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy]
    exact hu
  have hMa : ∀ a, a ≠ x → a ≠ y → ∀ u, u ∈ M.getD a [] →
      ∃ u' ∈ N.getD a [], u = if u' = x then y else u' := by
    intro a hax hay u hu
    simp [M, List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hax, Ne.symm hay] at hu
    simp [List.getD_eq_getElem?_getD]
    rcases h : N[a]? with _ | l
    · simp [h] at hu
    · simp [h] at hu
      obtain ⟨u', hu', rfl⟩ := hu
      exact ⟨u', hu', rfl⟩

  have hnx : ∀ r : ℕ → ℕ, (∀ i, r (i + 1) ∈ M.getD (r i) []) → ∀ i, r i ≠ x := by
    intro r hr i h
    have := hr i
    rw [h, hMx] at this
    simp at this

  have hclosed : ∀ r : ℕ → ℕ, (∀ i, r (i + 1) ∈ M.getD (r i) []) →
      ∀ a, ((∃ i, r i = a) ∨ (a = x ∧ ∃ i, r i = y)) →
        ∃ u ∈ N.getD a [], ((∃ i, r i = u) ∨ (u = x ∧ ∃ i, r i = y)) := by
    intro r hr a ha
    rcases ha with ⟨i, rfl⟩ | ⟨rfl, hyr⟩
    · by_cases hry : r i = y
      · have h1 := hMy _ (hry ▸ hr i)
        exact ⟨r (i + 1), hry ▸ h1.1, Or.inl ⟨i + 1, rfl⟩⟩
      · obtain ⟨u', hu', he⟩ := hMa (r i) (hnx r hr i) hry _ (hr i)
        by_cases hux : u' = x
        · simp [hux] at he
          exact ⟨u', hu', Or.inr ⟨hux, i + 1, he⟩⟩
        · simp [hux] at he
          exact ⟨u', hu', Or.inl ⟨i + 1, he⟩⟩
    · exact ⟨y, hyx, Or.inl hyr⟩
  have hpM : ∀ i, p (i + 1) ∈ M.getD (p i) [] := fun i => (hstep i).1
  have hqM : ∀ i, q (i + 1) ∈ M.getD (q i) [] := fun i => (hstep i).2
  have hsA : (∃ i, p i = s) ∨ (s = x ∧ ∃ i, p i = y) := by
    by_cases h : s = x
    · right; refine ⟨h, 0, ?_⟩; rw [hp0]; simp [sM, h]
    · left; refine ⟨0, ?_⟩; rw [hp0]; simp [sM, h]
  have htB : (∃ j, q j = t) ∨ (t = x ∧ ∃ j, q j = y) := by
    by_cases h : t = x
    · right; refine ⟨h, 0, ?_⟩; rw [hq0]; simp [tM, h]
    · left; refine ⟨0, ?_⟩; rw [hq0]; simp [tM, h]
  obtain ⟨p', hp'0, hp's, hp'A⟩ := PEqualNP.Outside.L_lib_28876.walk_of_closed N _ (hclosed p hpM) s hsA
  obtain ⟨q', hq'0, hq's, hq'B⟩ := PEqualNP.Outside.L_lib_28876.walk_of_closed N _ (hclosed q hqM) t htB
  refine ⟨p', q', hp'0, hq'0, fun i => ⟨hp's i, hq's i⟩, ?_⟩
  intro i j heq
  have hA := hp'A i
  have hB := hq'B j
  rw [heq] at hA
  rcases hA with ⟨i1, h1⟩ | ⟨h1, i1, h1'⟩ <;> rcases hB with ⟨j1, h2⟩ | ⟨h2, j1, h2'⟩
  · exact hdis i1 j1 (h1.trans h2.symm)
  · exact hnx p hpM i1 (h1.trans h2)
  · exact hnx q hqM j1 (h2.trans h1)
  · exact hdis i1 j1 (h1'.trans h2'.symm)
