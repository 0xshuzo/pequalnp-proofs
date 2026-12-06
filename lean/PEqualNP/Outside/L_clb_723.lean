import Mathlib.Data.Fintype.Fin

theorem PEqualNP.Outside.L_clb_723 :
    ∀ (n : ℕ) (x : Fin n → Bool), (Finset.univ.filter (fun i : Fin n => x i = true)).card = (List.ofFn x).count true := by
  intro n x
  exact (List.count_ofFn x true).symm
