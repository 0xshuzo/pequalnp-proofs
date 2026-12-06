import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28746

abbrev V := Fin 10
def base : List (List ℕ) :=
  [[1, 5], [2, 7], [3, 8], [4, 9], [0, 1], [1, 6], [1, 2], [2, 3], [3, 4], [0, 4]]
def col (c : ℕ) (i : V) := c.testBit i.val
def initial (i j : V) := decide (i ≠ j ∧ j.val ∉ base.getD i.val [])

inductive Tree where
  | leaf (c : ℕ)
  | fork (v : V) (c : ℕ) (diff same : Tree)

def restrict (D : V → V → Bool) (v : V) (c : ℕ) (b : Bool) (i j : V) :=
  D i j && (i != v || ((col c v == col c j) == b))

def valid : Tree → (V → V → Bool) → Bool
  | .leaf c, D => decide (col c 2 ≠ col c 5 ∧ ∀ i : V,
      (∃ j : V, j.val ∈ base.getD i.val [] ∧ col c i = col c j) ∨
      ∀ j : V, D i j = true → col c i = col c j)
  | .fork v c l r, D =>
      valid l (restrict D v c false) && valid r (restrict D v c true)

theorem sound (t : Tree) (e : V → V) (D : V → V → Bool)
    (hd : ∀ i, D i (e i) = true) (ht : valid t D = true) :
    ∃ c, col c 2 ≠ col c 5 ∧ ∀ i : V, ∃ j : V,
      (j.val ∈ base.getD i.val [] ∨ j = e i) ∧ col c i = col c j := by
  induction t generalizing D with
  | leaf c =>
    obtain ⟨hs, h⟩ := of_decide_eq_true ht
    refine ⟨c, hs, fun i => ?_⟩
    rcases h i with ⟨j, hj, hc⟩ | he
    · exact ⟨j, Or.inl hj, hc⟩
    · exact ⟨e i, Or.inr rfl, he _ (hd i)⟩
  | fork v c l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ht
    by_cases h : col c v = col c (e v)
    · apply ir _ _ hr
      intro i
      by_cases hi : i = v <;> simp_all [restrict]
    · apply il _ _ hl
      intro i
      by_cases hi : i = v <;> simp_all [restrict]

def cert : Tree :=
  (.fork 6 278 (.fork 5 342 (.fork 9 654 (.fork 3 142 (.fork 4 340 (.fork 7 844 (.fork 6 30 (.fork 8 263 (.fork 0
  29 (.fork 0 837 (.fork 1 653 (.fork 8 452 (.fork 1 405 (.fork 4 924 (.leaf 655) (.leaf 924)) (.fork 9 405
  (.leaf 910) (.leaf 405))) (.leaf 452)) (.leaf 653)) (.fork 8 837 (.fork 8 390 (.fork 1 668 (.fork 5 222 (.fork
  1 460 (.fork 0 709 (.fork 9 277 (.leaf 910) (.leaf 277)) (.fork 2 709 (.fork 3 916 (.leaf 398) (.fork 4 916
  (.fork 4 28 (.leaf 655) (.leaf 28)) (.leaf 916))) (.leaf 709))) (.fork 3 460 (.fork 3 853 (.fork 4 15 (.leaf
  28) (.leaf 15)) (.leaf 853)) (.leaf 460))) (.leaf 222)) (.fork 4 668 (.leaf 655) (.leaf 668))) (.leaf 390))
  (.leaf 837))) (.leaf 29)) (.leaf 263)) (.fork 8 30 (.fork 2 151 (.fork 8 260 (.fork 0 29 (.fork 1 668 (.fork 0
  461 (.fork 7 525 (.fork 2 581 (.fork 3 332 (.fork 3 789 (.fork 4 15 (.leaf 28) (.leaf 15)) (.leaf 789)) (.leaf
  332)) (.leaf 581)) (.leaf 525)) (.fork 1 461 (.fork 0 405 (.fork 2 581 (.fork 7 93 (.fork 4 527 (.leaf 540)
  (.leaf 527)) (.fork 9 93 (.fork 5 718 (.fork 3 77 (.fork 7 588 (.fork 3 268 (.leaf 853) (.leaf 268)) (.leaf
  588)) (.leaf 77)) (.leaf 718)) (.leaf 93))) (.leaf 581)) (.fork 9 405 (.fork 3 917 (.fork 3 15 (.fork 7 268
  (.fork 4 527 (.leaf 540) (.leaf 527)) (.leaf 268)) (.fork 4 15 (.leaf 28) (.leaf 15))) (.leaf 917)) (.leaf
  405))) (.fork 3 461 (.fork 0 853 (.fork 1 157 (.leaf 653) (.leaf 157)) (.leaf 853)) (.leaf 461)))) (.fork 4 668
  (.leaf 655) (.leaf 668))) (.leaf 29)) (.leaf 260)) (.leaf 151)) (.leaf 30))) (.fork 9 844 (.fork 0 341 (.fork 1
  653 (.fork 3 332 (.fork 0 525 (.fork 1 405 (.fork 4 924 (.leaf 655) (.leaf 924)) (.leaf 405)) (.fork 7 525
  (.fork 4 796 (.fork 4 404 (.leaf 655) (.leaf 404)) (.leaf 796)) (.leaf 525))) (.leaf 332)) (.leaf 653)) (.leaf
  341)) (.leaf 844))) (.leaf 340)) (.leaf 142)) (.leaf 654)) (.leaf 342)) (.leaf 278))

set_option maxHeartbeats 2000000 in
theorem checked : valid cert initial = true := by decide +kernel

end PEqualNP.Outside.L_lib_28746

open PEqualNP.Outside.L_lib_28746 in
theorem PEqualNP.Outside.L_lib_28746 : (let N : List (List ℕ) := [[1, 5], [2, 7], [3, 8], [4, 9], [0, 1], [1, 6], [1, 2], [2, 3], [3, 4], [0, 4]]
∀ M : List (List ℕ), M.length = 10 →
  (∀ v : ℕ, v < 10 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 10 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  intro N M _ h
  classical
  have hb : ∀ i : V, (base.getD i.val []).toFinset.card ≤ 2 := by decide +kernel
  have extra (i : V) : ∃ j : V, j.val ∈ M.getD i.val [] ∧ initial i j = true := by
    obtain ⟨_, hn, hc⟩ := h i.val i.isLt
    have ns : ¬ (M.getD i.val []).toFinset ⊆ (base.getD i.val []).toFinset := by
      intro hs
      have := Finset.card_le_card hs
      have := hb i
      omega
    obtain ⟨w, hw, hx⟩ := Finset.not_subset.mp ns
    simp only [List.mem_toFinset] at hw hx
    obtain ⟨hlt, hne⟩ := hn w hw
    exact ⟨⟨w, hlt⟩, hw, decide_eq_true ⟨fun eq => hne (congrArg Fin.val eq.symm), hx⟩⟩
  choose e hem hei using extra
  obtain ⟨c, hs, hc⟩ := sound cert e initial hei checked
  choose f hf hcol using hc
  have edge (i : V) : (f i).val ∈ M.getD i.val [] := by
    rcases hf i with hb' | he
    · exact (h i.val i.isLt).1 _ hb'
    · exact he ▸ hem i
  let walk (s : V) (n : ℕ) := f^[n] s
  have step (s : V) (n : ℕ) : walk s (n+1) = f (walk s n) :=
    Function.iterate_succ_apply' f n s
  have inv (s : V) (n : ℕ) : col c (walk s n) = col c s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, ← hcol, ih]
  refine ⟨fun n => (walk 2 n).val, fun n => (walk 5 n).val, rfl, rfl, ?_, ?_⟩
  · intro n
    dsimp only
    rw [step, step]
    exact ⟨edge _, edge _⟩
  · intro n m he
    exact hs ((inv 2 n).symm.trans ((congrArg (col c) (Fin.ext he)).trans (inv 5 m)))
