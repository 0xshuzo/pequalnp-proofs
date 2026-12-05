import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24467 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a : Fin n),
    (¬ ∃ b : Fin n → Bool, ∀ u v, adj a u = true → adj a v = true → adj u v = true → b u ≠ b v) →
    ¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
  intro n adj a hnb ⟨c, hc⟩
  apply hnb
  refine ⟨fun u => decide ((c u).val = ((c a).val + 1) % 3), ?_⟩
  intro u v hau hav huv heq
  have h1 : (c a).val ≠ (c u).val := fun h => hc a u hau (Fin.ext h)
  have h2 : (c a).val ≠ (c v).val := fun h => hc a v hav (Fin.ext h)
  have h3 : (c u).val ≠ (c v).val := fun h => hc u v huv (Fin.ext h)
  have ha := (c a).isLt
  have hu := (c u).isLt
  have hv := (c v).isLt
  have hiff : (c u).val = ((c a).val + 1) % 3 ↔ (c v).val = ((c a).val + 1) % 3 := by
    simpa [decide_eq_decide] using heq
  omega
