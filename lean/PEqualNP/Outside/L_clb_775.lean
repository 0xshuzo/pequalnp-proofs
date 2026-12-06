import Mathlib

namespace PEqualNP.Outside.L_clb_775

private lemma count_ofFn_eq_card {m : ℕ} (f : Fin m → Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun j : Fin m => f j = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_succ]
      cases f 0 <;> simp [add_comm]

end PEqualNP.Outside.L_clb_775

theorem PEqualNP.Outside.L_clb_775 :
∀ (n m : ℕ) (φ : (Fin n → Bool) → (Fin m → Bool)) (x z : Fin n → Bool),
  (∀ a b : Fin n → Bool, (∀ i : Fin n, a i = true → b i = true) →
    ∀ j : Fin m, φ a j = true → φ b j = true) →
  (∀ i : Fin n, x i = true → z i = true) → x ≠ z →
  (List.ofFn (φ x)).count true = (List.ofFn (φ z)).count true →
  φ x = φ z := by
  intro n m φ x z hmono hxz _ hcnt
  have hle : ∀ j : Fin m, φ x j = true → φ z j = true := hmono x z hxz
  have hsub : Finset.univ.filter (fun j : Fin m => φ x j = true) ⊆
      Finset.univ.filter (fun j : Fin m => φ z j = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hle j hj
  have hcard : (Finset.univ.filter (fun j : Fin m => φ x j = true)).card =
      (Finset.univ.filter (fun j : Fin m => φ z j = true)).card := by
    simpa only [PEqualNP.Outside.L_clb_775.count_ofFn_eq_card] using hcnt
  have heq : Finset.univ.filter (fun j : Fin m => φ x j = true) =
      Finset.univ.filter (fun j : Fin m => φ z j = true) :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  funext j
  have hiff : φ x j = true ↔ φ z j = true := by
    have hmem := Finset.ext_iff.mp heq j
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  cases hx : φ x j <;> cases hz : φ z j <;> simp_all
