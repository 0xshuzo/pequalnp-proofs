import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24701 :
  ∀ (n r m k : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ),
    (PEqualNP.UniformTemplate.round n r m rules prv).length = rules.length ∧
    (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)).length = rules.length := by
  intro n r m k rules prv
  have hround : ∀ prv : List ℕ, (PEqualNP.UniformTemplate.round n r m rules prv).length = rules.length := by
    intro prv
    unfold PEqualNP.UniformTemplate.round
    have hfold' : ∀ (l : List PEqualNP.UniformTemplate.Rule) (cur : List ℕ),
        (l.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) cur).length =
          cur.length + l.length := by
      intro l
      induction l with
      | nil => intro cur; simp
      | cons x xs ih =>
        intro cur
        rw [List.foldl_cons, ih]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    rw [hfold']
    simp
  refine ⟨hround prv, ?_⟩
  have hiter : ∀ k (s : List ℕ), s.length = rules.length →
      (PEqualNP.UniformTemplate.iter n r m rules k s).length = rules.length := by
    intro k
    induction k with
    | zero => intro s hs; exact hs
    | succ k ih => intro s hs; exact ih _ (hround s)
  exact hiter k _ (by simp)
