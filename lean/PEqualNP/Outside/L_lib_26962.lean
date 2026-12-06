import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26962

def lk : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (w, c) :: ρ, v => if w = v then some c else lk ρ v

def bad (N : List (List ℕ)) (ρ : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  e.2 != 0 && (N.getD e.1 []).all (fun u => (lk ρ u).any (fun d => d != e.2))

def chk (N : List (List ℕ)) : ℕ → List ℕ → List (ℕ × ℕ) → Option (List ℕ)
  | 0, _, _ => none
  | n + 1, t, ρ => if ρ.any (bad N ρ) = true then some t else
    match t with
    | [] => none
    | v :: t => (chk N n t ((v, 0) :: ρ)).bind (fun t1 =>
        (chk N n t1 ((v, 1) :: ρ)).bind (fun t2 => chk N n t2 ((v, 2) :: ρ)))

def Ag (A : ℕ → ℕ) (ρ : List (ℕ × ℕ)) : Prop := ∀ e ∈ ρ, A e.1 = e.2

def Su (N : List (List ℕ)) (A : ℕ → ℕ) : Prop := ∀ v, A v ≠ 0 → ∃ u ∈ N.getD v [], A u = A v

theorem lk_mem : ∀ (ρ : List (ℕ × ℕ)) (v c : ℕ), lk ρ v = some c → (v, c) ∈ ρ
  | [], _, _, h => by simp [lk] at h
  | (w, a) :: ρ, v, c, h => by
    unfold lk at h
    by_cases hw : w = v
    · rw [if_pos hw] at h
      cases h
      subst hw
      exact List.Mem.head _
    · rw [if_neg hw] at h
      exact List.Mem.tail _ (lk_mem ρ v c h)

theorem cls_ok (N : List (List ℕ)) (A : ℕ → ℕ) (ρ : List (ℕ × ℕ)) (hA : Ag A ρ) (hS : Su N A)
    (h : ρ.any (bad N ρ) = true) : False := by
  rw [List.any_eq_true] at h
  obtain ⟨e, he, h⟩ := h
  unfold bad at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h0, h⟩ := h
  have hw := hA e he
  obtain ⟨u, hu, hAu⟩ := hS e.1 (by rw [hw]; simpa using h0)
  have h2 := h u hu
  cases hl : lk ρ u with
  | none => rw [hl] at h2; cases h2
  | some d =>
    rw [hl] at h2
    have h4 : d ≠ e.2 := by simpa using h2
    have h5 : A u = d := hA _ (lk_mem ρ u d hl)
    exact h4 (by rw [← h5, hAu, hw])

theorem chk_sound (N : List (List ℕ)) (A : ℕ → ℕ) (h3 : ∀ v, A v < 3) (hS : Su N A) :
    ∀ (n : ℕ) (t : List ℕ) (ρ : List (ℕ × ℕ)) (r : List ℕ), chk N n t ρ = some r → Ag A ρ → False := by
  intro n
  induction n with
  | zero => intro t ρ r h; simp [chk] at h
  | succ n ih =>
    intro t ρ r h hA
    by_cases hc : ρ.any (bad N ρ) = true
    · exact cls_ok N A ρ hA hS hc
    unfold chk at h
    rw [if_neg hc] at h
    cases t with
    | nil => cases h
    | cons v t =>
      have ext : ∀ c, A v = c → Ag A ((v, c) :: ρ) := fun c hv e he => by
        rcases List.mem_cons.mp he with e1 | e1
        · subst e1; exact hv
        · exact hA e e1
      dsimp only at h
      cases h1 : chk N n t ((v, 0) :: ρ) with
      | none => rw [h1] at h; cases h
      | some t1 =>
        rw [h1] at h
        dsimp only [Option.bind] at h
        cases h2 : chk N n t1 ((v, 1) :: ρ) with
        | none => rw [h2] at h; cases h
        | some t2 =>
          rw [h2] at h
          dsimp only [Option.bind] at h
          have : A v = 0 ∨ A v = 1 ∨ A v = 2 := by have := h3 v; omega
          rcases this with e | e | e
          · exact ih _ _ _ h1 (ext 0 e)
          · exact ih _ _ _ h2 (ext 1 e)
          · exact ih _ _ _ h (ext 2 e)

theorem nw (N : List (List ℕ)) (a b n : ℕ) (t : List ℕ) (h : (chk N n t [(b, 2), (a, 1)]).isSome = true) :
    ¬ (∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, hp, hq, hs, hd⟩
  classical
  let A : ℕ → ℕ := fun v => if ∃ i, p i = v then 1 else if ∃ j, q j = v then 2 else 0
  have hP : ∀ i, A (p i) = 1 := fun i => if_pos ⟨i, rfl⟩
  have hQ : ∀ j, A (q j) = 2 := fun j => by
    have : ¬ ∃ i, p i = q j := fun ⟨i, e⟩ => hd i j e
    show (if ∃ i, p i = q j then 1 else if ∃ j', q j' = q j then 2 else 0) = 2
    rw [if_neg this, if_pos ⟨j, rfl⟩]
  have h3 : ∀ v, A v < 3 := fun v => by
    show (if ∃ i, p i = v then 1 else if ∃ j, q j = v then 2 else 0) < 3
    split_ifs <;> omega
  have hS : Su N A := by
    intro v hv
    by_cases h1 : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := h1
      exact ⟨p (i + 1), (hs i).1, by rw [hP, hP]⟩
    by_cases h2 : ∃ j, q j = v
    · obtain ⟨j, rfl⟩ := h2
      exact ⟨q (j + 1), (hs j).2, by rw [hQ, hQ]⟩
    exact absurd (show (if ∃ i, p i = v then 1 else if ∃ j, q j = v then 2 else 0) = 0 by
      rw [if_neg h1, if_neg h2]) hv
  cases e : chk N n t [(b, 2), (a, 1)] with
  | none => rw [e] at h; cases h
  | some r =>
    refine chk_sound N A h3 hS n t _ r e ?_
    intro x hx
    rcases List.mem_cons.mp hx with e1 | hx
    · subst e1; show A b = 2; rw [← hq]; exact hQ 0
    rcases List.mem_cons.mp hx with e1 | hx
    · subst e1; show A a = 1; rw [← hp]; exact hP 0
    · cases hx

set_option maxRecDepth 100000 in
def tk : List ℕ := [2, 3, 4, 7, 10, 9, 8, 5, 6, 5, 6, 8, 5, 6, 5, 6, 4, 7, 6, 10, 9, 4, 5, 8, 9, 10, 7, 6, 6, 6, 7, 10, 9, 8, 8, 7, 10, 9, 7, 8, 9, 10, 9, 10, 9, 10, 8, 9, 10, 9, 10, 9, 10, 10, 9, 8, 8, 8, 9, 6, 10, 7, 7, 6, 5, 8, 9, 10, 8, 9, 10, 9, 10, 9, 10, 8, 9, 10, 6, 10, 9, 8, 5, 5, 9, 8, 5, 5, 9, 8, 5, 5, 8, 5, 5, 10, 9, 6, 8, 5, 5, 8, 5, 5, 6, 8, 5, 5, 8, 5, 5, 7, 10, 9, 6, 8, 5, 5, 8, 5, 5, 6, 8, 5, 5, 8, 5, 5, 3, 4, 7, 10, 9, 6, 5, 8, 5, 8, 6, 5, 8, 5, 8, 4, 7, 6, 10, 9, 4, 5, 6, 7, 10, 9, 6, 7, 10, 9, 8, 8, 7, 10, 9, 7, 8, 9, 10, 9, 10, 9, 10, 8, 9, 10, 9, 10, 9, 10, 10, 9, 8, 8, 6, 7, 10, 9, 5, 6, 7, 10, 9, 6, 7, 10, 9, 8, 8, 7, 10, 9, 7, 8, 9, 10, 9, 10, 9, 10, 8, 9, 10, 9, 10, 9, 10, 10, 9, 8, 8, 6, 7, 10, 9, 7, 10, 9, 6, 5, 8, 5, 8, 6, 5, 8, 5, 8, 3, 5, 6, 8, 9, 10, 7, 6, 8, 9, 10, 7, 9, 10, 7, 9, 10, 7, 8, 9, 6, 10, 7, 4, 5, 6, 7, 8, 9, 10, 6, 7, 8, 9, 10, 9, 10, 9, 10, 8, 9, 6, 7, 10, 5, 6, 8, 9, 10, 7, 6, 7, 8, 9, 10, 9, 10, 9, 10, 8, 9, 10, 9, 10, 9, 10, 10, 9, 8, 8, 8, 9, 6, 10, 7, 7, 6, 5, 8, 9, 4, 5, 8, 9, 10, 7, 6, 6, 6, 7, 10, 9, 8, 8, 7, 10, 9, 7, 8, 9, 10, 9, 10, 9, 10, 8, 9, 10, 9, 10, 9, 10, 10, 9, 8, 8, 8, 9, 6, 10, 7, 5, 8, 9, 10, 7, 6, 6, 6, 7, 10, 9, 8, 8, 7, 10, 9, 7, 8, 9, 10, 9, 10, 9, 10, 8, 9, 10, 9, 10, 9, 10, 10, 9, 8, 8, 8, 9, 6, 10, 7, 7, 10, 9, 6, 8, 5, 5, 8, 5, 5, 6, 8, 5, 5, 8, 5, 5]

end PEqualNP.Outside.L_lib_26962

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_26962 :
    let N : List (List ℕ) := [[2, 5, 8], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [6, 8, 9], [7, 9, 10], [0, 10], [1, 9], [1, 10], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) :=
  PEqualNP.Outside.L_lib_26962.nw _ 0 1 11 PEqualNP.Outside.L_lib_26962.tk (by decide +kernel)
