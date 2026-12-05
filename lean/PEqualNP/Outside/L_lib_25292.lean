import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_25292_aux

def P (n j : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin j) : Prop :=
  (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin j, ∃ u, c u = x

abbrev S (n j : ℕ) (adj : Fin n → Fin n → Bool) := {c : Fin n → Fin j // P n j adj c}

instance act (n j : ℕ) (adj : Fin n → Fin n → Bool) : MulAction (Equiv.Perm (Fin j)) (S n j adj) where
  smul σ c := ⟨fun u => σ (c.1 u), by
    obtain ⟨h1, h2⟩ := c.2
    refine ⟨fun u v h e => h1 u v h (σ.injective e), fun x => ?_⟩
    obtain ⟨u, hu⟩ := h2 (σ.symm x)
    exact ⟨u, by simp [hu]⟩⟩
  one_smul c := Subtype.ext rfl
  mul_smul σ τ c := Subtype.ext rfl

theorem stab (n j : ℕ) (adj : Fin n → Fin n → Bool) (c : S n j adj) :
    MulAction.stabilizer (Equiv.Perm (Fin j)) c = ⊥ := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · intro h
    ext x
    obtain ⟨u, hu⟩ := c.2.2 x
    have e := congrArg (fun d : S n j adj => d.1 u) h
    change σ (c.1 u) = c.1 u at e
    rw [hu] at e
    exact congrArg Fin.val e
  · rintro rfl
    exact one_smul _ _

theorem card_orbit (n j : ℕ) (adj : Fin n → Fin n → Bool) (c : S n j adj) :
    Nat.card (MulAction.orbit (Equiv.Perm (Fin j)) c) = Nat.factorial j := by
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, stab, Subgroup.index_bot, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem main (n j : ℕ) (adj : Fin n → Fin n → Bool) : Nat.factorial j ∣ Nat.card (S n j adj) := by
  classical
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits (Equiv.Perm (Fin j)) (S n j adj)), Nat.card_sigma]
  exact Finset.dvd_sum fun ω _ => by rw [card_orbit]

end PEqualNP.Outside.L_lib_25292_aux

theorem PEqualNP.Outside.L_lib_25292 :
∀ (n j : ℕ) (adj : Fin n → Fin n → Bool),
  Nat.factorial j ∣ (Finset.univ.filter fun c : Fin n → Fin j => (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin j, ∃ u, c u = x).card := by
  intro n j adj
  classical
  have h := PEqualNP.Outside.L_lib_25292_aux.main n j adj
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  convert h using 3
  exact Iff.rfl
