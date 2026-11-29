import PEqualNP.Outside.L_meta_971

namespace CofactorRefund9743
open PEqualNP.Outside.L_meta_971_aux

theorem paid {n m : Nat} {D : Dag} (live : StrictLive n D)
    (ρ : Fin n → Option Bool) (ι : Fin m → Fin n) (ok : cof_Ok ρ ι) (hm : 2 ≤ m)
    (ess : ∀ i : Fin m, ∃ y z : Fin m → Bool, (∀ j, j ≠ i → y j = z j) ∧
      val D (cof_ext ρ ι y) (outW n D) ≠ val D (cof_ext ρ ι z) (outW n D)) :
    ∃ E : Dag, StrictLive m E ∧ E.length + n ≤ D.length + m ∧
      ∀ y, val E y (outW m E) = val D (cof_ext ρ ι y) (outW n D) := by
  obtain ⟨E,hE,beh,budget,_,_⟩ := cof_restrict live.1 ok hm ess
  have h := cof_sur_add_lost (D := D) (ρ := ρ) (ι := ι) (∅ : Finset (Σ _ : Nat, Nat))
    (Finset.empty_subset _) (by simp)
  simp only [Finset.card_empty, Nat.add_zero] at h
  have totalD := surplus_identity live
  have toE := surplus_identity hE
  exact ⟨E,hE,by omega,beh⟩
end CofactorRefund9743
