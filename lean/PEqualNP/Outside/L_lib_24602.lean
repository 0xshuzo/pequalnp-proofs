import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24602

open PEqualNP.UniformTemplate

theorem dig_lt (n t a : Nat) (hn : 1 ≤ n) : dig n t a < n := Nat.mod_lt _ (by omega)

theorem evalRule_congr (n r m m' : Nat) (hn : 1 ≤ n)
    (h : ∀ u v : Nat, u < n → v < n → adj m u v = adj m' u v) (prv cur : List Nat) (rl : Rule) :
    evalRule n r m prv cur rl = evalRule n r m' prv cur rl := by
  cases rl with
  | E a b =>
    simp only [evalRule]
    congr 1
    funext t
    exact h _ _ (dig_lt n t a hn) (dig_lt n t b hn)
  | _ => rfl

theorem round_congr (n r m m' : Nat) (hn : 1 ≤ n)
    (h : ∀ u v : Nat, u < n → v < n → adj m u v = adj m' u v) (rules : List Rule) (prv : List Nat) :
    round n r m rules prv = round n r m' rules prv := by
  unfold PEqualNP.UniformTemplate.round
  congr 1
  funext cur rl
  rw [evalRule_congr n r m m' hn h]

theorem iter_congr (n r m m' : Nat) (hn : 1 ≤ n)
    (h : ∀ u v : Nat, u < n → v < n → adj m u v = adj m' u v) (rules : List Rule) :
    ∀ k s, iter n r m rules k s = iter n r m' rules k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; simp only [PEqualNP.UniformTemplate.iter]; rw [round_congr n r m m' hn h, ih]

end PEqualNP.Outside.L_lib_24602

theorem PEqualNP.Outside.L_lib_24602 : (
  ∀ (n r m m' : ℕ) (rules : List PEqualNP.UniformTemplate.Rule), 1 ≤ n →
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = PEqualNP.UniformTemplate.adj m' u v) →
    PEqualNP.UniformTemplate.answer n r m rules = PEqualNP.UniformTemplate.answer n r m' rules ∧ PEqualNP.UniformTemplate.threeCol n m = PEqualNP.UniformTemplate.threeCol n m'
  ) := by
  intro n r m m' rules hn h
  refine ⟨?_, ?_⟩
  · unfold PEqualNP.UniformTemplate.answer
    rw [PEqualNP.Outside.L_lib_24602.iter_congr n r m m' hn h]
  · unfold PEqualNP.UniformTemplate.threeCol
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨c, hc, hall⟩
      refine ⟨c, hc, fun u hu v hv => ?_⟩
      have := hall u hu v hv
      rwa [h u v hu hv] at this
    · rintro ⟨c, hc, hall⟩
      refine ⟨c, hc, fun u hu v hv => ?_⟩
      have := hall u hu v hv
      rwa [← h u v hu hv] at this

