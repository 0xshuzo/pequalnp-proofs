import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28218

def mm : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: t, v => Nat.beq x v || mm t v

theorem mm_mem : ∀ (l : List ℕ) (v : ℕ), mm l v = true → v ∈ l
  | [], _, h => by simp [mm] at h
  | x :: t, v, h => by
    simp only [mm, Bool.or_eq_true] at h
    rcases h with h | h
    · have e := Nat.eq_of_beq_eq_true h
      subst e
      simp
    · have := mm_mem t v h
      simp [this]

def stp (N : List (List ℕ)) (X : List ℕ) : List ℕ :=
  X ++ (List.range N.length).filter (fun v => !(mm X v) && (N.getD v []).all (fun w => mm X w))

def att (N : List (List ℕ)) : ℕ → List ℕ → List ℕ
  | 0, X => X
  | k + 1, X => att N k (stp N X)

def tr (N : List (List ℕ)) (b : ℕ) : ℕ → List ℕ → Bool
  | 0, P => mm (att N N.length P) b
  | _ + 1, [] => false
  | k + 1, h :: t => mm (att N N.length (h :: t)) b || (N.getD h []).all (fun w => tr N b k (w :: h :: t))

def Good (N : List (List ℕ)) (P X : List ℕ) : Prop :=
  ∀ v ∈ X, ∀ q : ℕ → ℕ, q 0 = v → (∀ i, q (i + 1) ∈ N.getD (q i) []) → ∃ j, q j ∈ P

theorem stp_good (N : List (List ℕ)) (P X : List ℕ) (hX : Good N P X) : Good N P (stp N X) := by
  intro v hv q h0 hq
  unfold stp at hv
  rcases List.mem_append.1 hv with hv | hv
  · exact hX v hv q h0 hq
  · have h2 := (List.mem_filter.1 hv).2
    simp only [Bool.and_eq_true] at h2
    have h3 := List.all_eq_true.1 h2.2
    have h1 : q 1 ∈ N.getD v [] := by subst h0; exact hq 0
    have h4 : q 1 ∈ X := mm_mem X _ (h3 _ h1)
    obtain ⟨j, hj⟩ := hX (q 1) h4 (fun i => q (i + 1)) rfl (fun i => hq (i + 1))
    exact ⟨j + 1, hj⟩

theorem att_good (N : List (List ℕ)) (P : List ℕ) : ∀ k X, Good N P X → Good N P (att N k X)
  | 0, X, h => h
  | k + 1, X, h => att_good N P k (stp N X) (stp_good N P X h)

theorem tr_sound (N : List (List ℕ)) (b : ℕ) (p q : ℕ → ℕ)
    (hp : ∀ i, p (i + 1) ∈ N.getD (p i) []) (hq : ∀ i, q (i + 1) ∈ N.getD (q i) []) (hb : q 0 = b) :
    ∀ k (P : List ℕ) (m : ℕ), tr N b k P = true → (∀ x ∈ P, ∃ i, p i = x) → P.head? = some (p m) →
      ∃ i j, p i = q j := by
  have base : ∀ P : List ℕ, mm (att N N.length P) b = true → (∀ x ∈ P, ∃ i, p i = x) → ∃ i j, p i = q j := by
    intro P h hP
    have hg := att_good N P N.length P (fun v hv q h0 _ => ⟨0, h0 ▸ hv⟩)
    obtain ⟨j, hj⟩ := hg b (mm_mem _ _ h) q hb hq
    obtain ⟨i, hi⟩ := hP _ hj
    exact ⟨i, j, hi⟩
  intro k
  induction k with
  | zero =>
    intro P m h hP _
    exact base P h hP
  | succ k ih =>
    intro P m h hP hh
    cases P with
    | nil => simp [tr] at h
    | cons x t =>
      simp only [tr, Bool.or_eq_true] at h
      rcases h with h | h
      · exact base _ h hP
      · have hx : x = p m := by simpa using hh
        have hm : p (m + 1) ∈ N.getD x [] := by rw [hx]; exact hp m
        refine ih (p (m + 1) :: x :: t) (m + 1) (List.all_eq_true.1 h _ hm) ?_ rfl
        intro y hy
        rcases List.mem_cons.1 hy with hy | hy
        · exact ⟨m + 1, hy.symm⟩
        · exact hP y hy

theorem nw2 (N : List (List ℕ)) (a b : ℕ) (h : tr N b N.length [a] = true) :
    ¬ (∃ p q : ℕ → ℕ, p 0 = a ∧ q 0 = b ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  rintro ⟨p, q, ha, hb, hw, hd⟩
  obtain ⟨i, j, e⟩ := tr_sound N b p q (fun i => (hw i).1) (fun i => (hw i).2) hb N.length [a] 0 h
    (by
      intro x hx
      have hx' : x = a := by simpa using hx
      exact ⟨0, by rw [ha, hx']⟩)
    (by simp [ha])
  exact hd i j e

end PEqualNP.Outside.L_lib_28218

theorem PEqualNP.Outside.L_lib_28218 : let N : List (List ℕ) := [[3, 4], [10, 11], [16, 17], [1, 4, 5, 9], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 8, 9], [1, 2, 9], [1, 2], [2, 11, 12, 13], [0, 12, 13], [2, 13, 14], [0, 14, 15], [0, 2, 15], [0, 2], [0, 1, 17, 18], [1, 18, 19], [0, 19, 20], [1, 20, 21], [0, 1, 21], [0, 1]]
¬ (∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 17 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) :=
  PEqualNP.Outside.L_lib_28218.nw2 _ 8 17 (by decide +kernel)
