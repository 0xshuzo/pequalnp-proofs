import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_549_aux

private lemma main_proof (n g c : ℕ) (y : Finset (Fin n)) (X : Finset (Finset (Fin n)))
    (T : Finset (Fin n) → Fin (2 ^ c)) (out : Fin (2 ^ c) → Finset (Fin n))
    (hX : ∀ x ∈ X, (x \ y).card = 1 ∧ (y \ x).card = g + 1 ∧
      out (T x) ⊆ y \ x ∧ (out (T x)).card = g) :
    (X.image (fun x => y \ x)).card ≤ n * 2 ^ c := by
  let U : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n × Fin (2 ^ c))).image (fun p => insert p.1 (out p.2))
  have hsub : X.image (fun x => y \ x) ⊆ U := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    rcases hX x hx with ⟨_, hcard, hout_sub, hout_card⟩
    have hdiff_card : ((y \ x) \ out (T x)).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hout_sub
      omega
    rcases Finset.card_eq_one.mp hdiff_card with ⟨a, ha⟩
    have hA_eq : insert a (out (T x)) = y \ x := by
      have h2 := Finset.sdiff_union_of_subset hout_sub
      rw [ha, Finset.singleton_union] at h2
      exact h2
    exact Finset.mem_image.mpr ⟨(a, T x), Finset.mem_univ _, hA_eq⟩
  calc (X.image (fun x => y \ x)).card
      ≤ U.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n × Fin (2 ^ c))).card := Finset.card_image_le
    _ = n * 2 ^ c := by simp

end PEqualNP.Outside.L_clb_549_aux

theorem PEqualNP.Outside.L_clb_549 : ∀ (n g c : ℕ) (y : Finset (Fin n)) (X : Finset (Finset (Fin n)))
  (T : Finset (Fin n) → Fin (2 ^ c)) (out : Fin (2 ^ c) → Finset (Fin n)),
  (∀ x ∈ X, (x \ y).card = 1 ∧ (y \ x).card = g + 1 ∧
    out (T x) ⊆ y \ x ∧ (out (T x)).card = g) →
  (X.image (fun x => y \ x)).card ≤ n * 2 ^ c := by
  exact PEqualNP.Outside.L_clb_549_aux.main_proof
