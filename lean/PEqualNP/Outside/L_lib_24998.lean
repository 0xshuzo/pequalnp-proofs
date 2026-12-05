import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24998

open PEqualNP.UniformTemplate

theorem evalRule_noprev (n r m : ℕ) (prv prv' cur : List ℕ) (rl : Rule)
    (h : ∀ i : ℕ, rl ≠ Rule.prev i) :
    evalRule n r m prv cur rl = evalRule n r m prv' cur rl := by
  cases rl with
  | prev i => exact absurd rfl (h i)
  | _ => rfl

theorem round_const (n r m : ℕ) (rules : List Rule) (h : ∀ i : ℕ, Rule.prev i ∉ rules)
    (prv prv' cur : List ℕ) :
    rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur =
      rules.foldl (fun c rl => c ++ [evalRule n r m prv' c rl]) cur := by
  induction rules generalizing cur with
  | nil => rfl
  | cons rl rest ih =>
    simp only [List.foldl_cons]
    have hrl : ∀ i : ℕ, rl ≠ Rule.prev i := by
      intro i hcon
      exact h i (by simp [hcon])
    rw [evalRule_noprev n r m prv prv' cur rl hrl]
    apply ih
    intro i hi
    exact h i (List.mem_cons_of_mem rl hi)

theorem round_eq_foldl (n r m : ℕ) (rules : List Rule) (prv : List ℕ) :
    round n r m rules prv = rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) [] := rfl

theorem round_noprev (n r m : ℕ) (rules : List Rule) (h : ∀ i : ℕ, Rule.prev i ∉ rules)
    (prv prv' : List ℕ) :
    round n r m rules prv = round n r m rules prv' :=
  round_const n r m rules h prv prv' []

theorem iter_const (n r m : ℕ) (rules : List Rule) (h : ∀ i : ℕ, Rule.prev i ∉ rules) :
    ∀ k : ℕ, 1 ≤ k → ∀ s s' : List ℕ,
      iter n r m rules k s = iter n r m rules k s' := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk s s'
    rw [show iter n r m rules (k+1) s = iter n r m rules k (round n r m rules s) from rfl]
    rw [show iter n r m rules (k+1) s' = iter n r m rules k (round n r m rules s') from rfl]
    cases k with
    | zero =>
      show round n r m rules s = round n r m rules s'
      exact round_noprev n r m rules h s s'
    | succ k' =>
      exact ih (Nat.succ_pos k') (round n r m rules s) (round n r m rules s')

theorem iter_eq_round (n r m : ℕ) (rules : List Rule) (h : ∀ i : ℕ, Rule.prev i ∉ rules) :
    ∀ k : ℕ, 1 ≤ k → ∀ s z : List ℕ,
      iter n r m rules k s = round n r m rules z := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk s z
    rw [show iter n r m rules (k+1) s = iter n r m rules k (round n r m rules s) from rfl]
    cases k with
    | zero =>
      show round n r m rules s = round n r m rules z
      exact round_noprev n r m rules h s z
    | succ k' =>
      exact ih (Nat.succ_pos k') (round n r m rules s) z

theorem getRel_of_all_zero (l : List ℕ) (h : ∀ x ∈ l, x = 0) (i : ℕ) : getRel l i = 0 := by
  unfold getRel
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i - 1]? with
  | none => rfl
  | some v =>
    show v = 0
    exact h v (List.mem_of_getElem? e)

theorem evalRule_zero (n r m : ℕ) (hnr : n ^ r = 0) (prv cur : List ℕ) (rl : Rule)
    (hc : ∀ x ∈ cur, x = 0) (hnp : ∀ i : ℕ, rl ≠ Rule.prev i) :
    evalRule n r m prv cur rl = 0 := by
  cases rl with
  | E a b => simp [evalRule, hnr, maskOf]
  | eq a b => simp [evalRule, hnr, maskOf]
  | lt a b => simp [evalRule, hnr, maskOf]
  | and i k =>
    simp only [evalRule]
    rw [getRel_of_all_zero cur hc i, getRel_of_all_zero cur hc k]
    simp
  | or i k =>
    simp only [evalRule]
    rw [getRel_of_all_zero cur hc i, getRel_of_all_zero cur hc k]
    simp
  | not i =>
    simp only [evalRule]
    rw [getRel_of_all_zero cur hc i]
    simp [hnr]
  | ex a i =>
    simp [evalRule, hnr, maskOf]
  | prev i => exact absurd rfl (hnp i)

theorem round_zero (n r m : ℕ) (hnr : n ^ r = 0) (rules : List Rule)
    (hnp : ∀ i : ℕ, Rule.prev i ∉ rules) (prv cur : List ℕ)
    (hc : ∀ x ∈ cur, x = 0) :
    ∀ x ∈ rules.foldl (fun c rl => c ++ [evalRule n r m prv c rl]) cur, x = 0 := by
  induction rules generalizing cur with
  | nil => exact hc
  | cons rl rest ih =>
    intro x hx
    rw [List.foldl_cons] at hx
    have hc' : ∀ y ∈ cur ++ [evalRule n r m prv cur rl], y = 0 := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hc y hy
      · rw [List.mem_singleton.mp hy]
        exact evalRule_zero n r m hnr prv cur rl hc
          (fun i hcon => hnp i (by rw [← hcon]; exact List.mem_cons_self))
    exact ih (fun i hi => hnp i (List.mem_cons_of_mem rl hi))
      (cur ++ [evalRule n r m prv cur rl]) hc' x hx

end PEqualNP.Outside.L_lib_24998

open PEqualNP.UniformTemplate in
open PEqualNP.Outside.L_lib_24998 in
theorem PEqualNP.Outside.L_lib_24998 : (
  ∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ),
    (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∉ rules) →
    PEqualNP.UniformTemplate.answer n r m rules =
      (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv) rules.length == 2 ^ (n ^ r) - 1)
  ) := by
  intro n r m rules prv h
  show (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules (rules.length * n ^ r) (rules.map fun _ => 0)) rules.length == 2 ^ (n ^ r) - 1) = _
  by_cases hK : 1 ≤ rules.length * n ^ r
  · rw [iter_eq_round n r m rules h _ hK _ prv]
  · have hK0 : rules.length * n ^ r = 0 := by omega
    rw [hK0]
    rcases Nat.mul_eq_zero.mp hK0 with hlen | hnr
    ·
      have : rules = [] := List.length_eq_zero_iff.mp hlen
      subst this
      rfl
    ·
      have hzz : ∀ x ∈ rules.map fun _ => 0, x = 0 := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨a, ha, hax⟩
        exact hax.symm
      have e1 : PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n r m rules 0 (rules.map fun _ => 0)) rules.length = 0 := by
        show PEqualNP.UniformTemplate.getRel (rules.map fun _ => 0) rules.length = 0
        exact getRel_of_all_zero _ hzz _
      have e2 : PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m rules prv) rules.length = 0 :=
        getRel_of_all_zero _ (round_zero n r m hnr rules h prv [] (fun x hx => by simp at hx)) _
      rw [e1, e2]
