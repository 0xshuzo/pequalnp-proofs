import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25638_aux

theorem tb_fold (l : List ℕ) (c : ℕ → Bool) (g : ℕ → ℕ) (acc k : ℕ) :
    Nat.testBit (l.foldl (fun a x => if c x = true then a ||| (1 <<< g x) else a) acc) k = true ↔
      (Nat.testBit acc k = true ∨ ∃ x ∈ l, c x = true ∧ g x = k) := by
  induction l generalizing acc with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hc : c y = true
    · rw [if_pos hc]
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨x, hx, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨y, List.mem_cons_self, hc, h⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, h1, h2⟩
      · rintro (h | ⟨x, hx, h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨x, hx, h1, h2⟩
    · rw [if_neg hc]
      constructor
      · rintro (h | ⟨x, hx, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, h1, h2⟩
      · rintro (h | ⟨x, hx, h1, h2⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd h1 hc
          · exact Or.inr ⟨x, hx, h1, h2⟩

theorem tb_outer (l : List ℕ) (c : ℕ → ℕ → Bool) (acc k : ℕ) :
    Nat.testBit (l.foldl (fun acc v => (List.range v).foldl (fun acc' u =>
        if c u v = true then acc' ||| (1 <<< PEqualNP.UniformTemplate.pairIdx u v) else acc') acc) acc) k = true ↔
      (Nat.testBit acc k = true ∨
        ∃ v ∈ l, ∃ u ∈ List.range v, c u v = true ∧ PEqualNP.UniformTemplate.pairIdx u v = k) := by
  induction l generalizing acc with
  | nil => simp
  | cons y l ih =>
    simp only [List.foldl_cons]
    rw [ih, tb_fold (List.range y) (fun u => c u y) (fun u => PEqualNP.UniformTemplate.pairIdx u y)]
    constructor
    · rintro ((h | ⟨x, hx, h1, h2⟩) | ⟨v, hv, u, hu, h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y, List.mem_cons_self, x, hx, h1, h2⟩
      · exact Or.inr ⟨v, List.mem_cons_of_mem y hv, u, hu, h1, h2⟩
    · rintro (h | ⟨v, hv, u, hu, h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl (Or.inr ⟨u, hu, h1, h2⟩)
        · exact Or.inr ⟨v, hv, u, hu, h1, h2⟩

theorem pidx (u v : ℕ) (h : u < v) : PEqualNP.UniformTemplate.pairIdx u v = v.choose 2 + u := by
  unfold PEqualNP.UniformTemplate.pairIdx
  simp only [Nat.min_eq_left h.le, Nat.max_eq_right h.le]
  rw [Nat.choose_two_right]

theorem tri (v : ℕ) : (v + 1).choose 2 = v + v.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]

theorem pinj (u v u' v' : ℕ) (h : u < v) (h' : u' < v')
    (he : PEqualNP.UniformTemplate.pairIdx u' v' = PEqualNP.UniformTemplate.pairIdx u v) : u' = u ∧ v' = v := by
  rw [pidx u v h, pidx u' v' h'] at he
  rcases lt_trichotomy v' v with hlt | heq | hgt
  · have h1 : (v' + 1).choose 2 ≤ v.choose 2 := Nat.choose_le_choose 2 hlt
    have h2 := tri v'
    omega
  · subst heq
    omega
  · have h1 : (v + 1).choose 2 ≤ v'.choose 2 := Nat.choose_le_choose 2 hgt
    have h2 := tri v
    omega

end PEqualNP.Outside.L_lib_25638_aux

theorem PEqualNP.Outside.L_lib_25638 : ∀ (n : ℕ) (w : List Bool) (u v : ℕ), u < v → v < n →
  (PEqualNP.UniformTemplate.adj ((List.range n).foldl (fun acc v => (List.range v).foldl (fun acc' u => if (w.getD (u * n + v) false || w.getD (v * n + u) false) = true then acc' ||| (1 <<< PEqualNP.UniformTemplate.pairIdx u v) else acc') acc) 0) u v = true ↔
    (w.getD (u * n + v) false = true ∨ w.getD (v * n + u) false = true)) := by
  intro n w u v huv hvn
  have hne : (u != v) = true := by
    simp only [bne_iff_ne, ne_eq]
    omega
  unfold PEqualNP.UniformTemplate.adj
  rw [hne, Bool.true_and]
  apply Iff.trans (PEqualNP.Outside.L_lib_25638_aux.tb_outer (List.range n)
    (fun u v => (w.getD (u * n + v) false || w.getD (v * n + u) false)) 0
    (PEqualNP.UniformTemplate.pairIdx u v))
  constructor
  · rintro (h | ⟨v', hv', u', hu', hc, hp⟩)
    · simp at h
    · rw [List.mem_range] at hv' hu'
      obtain ⟨rfl, rfl⟩ := PEqualNP.Outside.L_lib_25638_aux.pinj u v u' v' huv hu' hp
      rw [Bool.or_eq_true] at hc
      exact hc
  · intro h
    exact Or.inr ⟨v, List.mem_range.mpr hvn, u, List.mem_range.mpr huv,
      by rw [Bool.or_eq_true]; exact h, rfl⟩
