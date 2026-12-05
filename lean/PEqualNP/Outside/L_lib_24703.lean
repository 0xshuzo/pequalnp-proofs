import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24703
open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem maskOf_lt (N : ℕ) (p : ℕ → Bool) : maskOf N p < 2 ^ N := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_maskOf]
  simp; omega

def Bdd (N : ℕ) (L : List ℕ) : Prop := ∀ x ∈ L, x < 2 ^ N

theorem getRel_lt {N : ℕ} {L : List ℕ} (h : Bdd N L) (i : ℕ) : getRel L i < 2 ^ N := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases hx : L[i - 1]? with
  | none => simp
  | some x => simp; exact h x (List.mem_of_getElem? hx)

theorem evalRule_lt (n r m : ℕ) (prv cur : List ℕ) (hp : Bdd (n ^ r) prv) (hc : Bdd (n ^ r) cur)
    (rl : Rule) : evalRule n r m prv cur rl < 2 ^ (n ^ r) := by
  cases rl with
  | E a b => exact maskOf_lt _ _
  | eq a b => exact maskOf_lt _ _
  | lt a b => exact maskOf_lt _ _
  | and i k => exact Nat.and_lt_two_pow _ (getRel_lt hc k)
  | or i k => exact Nat.or_lt_two_pow (getRel_lt hc i) (getRel_lt hc k)
  | ex a i => exact maskOf_lt _ _
  | not i => exact Nat.xor_lt_two_pow (by have := Nat.two_pow_pos (n ^ r); omega) (getRel_lt hc i)
  | prev i => exact getRel_lt hp i

theorem fold_bdd (n r m : ℕ) (prv : List ℕ) (hp : Bdd (n ^ r) prv) :
    ∀ (rules : List Rule) (cur : List ℕ), Bdd (n ^ r) cur →
      Bdd (n ^ r) (rules.foldl (fun cur rl => cur ++ [evalRule n r m prv cur rl]) cur)
  | [], cur, hc => hc
  | rl :: rest, cur, hc => by
    rw [List.foldl_cons]
    apply fold_bdd n r m prv hp rest
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hc x h
    · simp at h; subst h; exact evalRule_lt n r m prv cur hp hc rl

theorem round_bdd (n r m : ℕ) (T : List Rule) (prv : List ℕ) (hp : Bdd (n ^ r) prv) :
    Bdd (n ^ r) (PEqualNP.UniformTemplate.round n r m T prv) :=
  fold_bdd n r m prv hp T [] (by intro x hx; simp at hx)

end PEqualNP.Outside.L_lib_24703

theorem PEqualNP.Outside.L_lib_24703 : (
  ∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ),
    (∀ i : ℕ, PEqualNP.UniformTemplate.getRel prv i < 2 ^ (n ^ r)) →
    ∀ i : ℕ, PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv) i < 2 ^ (n ^ r)
  ) := by
  intro n r m rules prv h i
  have hb : PEqualNP.Outside.L_lib_24703.Bdd (n ^ r) prv := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have := h (j + 1)
    simpa [PEqualNP.UniformTemplate.getRel, hj] using this
  exact PEqualNP.Outside.L_lib_24703.getRel_lt (PEqualNP.Outside.L_lib_24703.round_bdd n r m rules prv hb) i
