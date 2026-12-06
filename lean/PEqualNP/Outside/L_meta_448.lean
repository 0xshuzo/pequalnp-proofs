import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_448

theorem mk_subdiv :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → ∃ S : SimpleGraph (Fin (m + 2 * k * (m * m))), (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) := by
  intro m k H Q hk hQ
  let rel : Fin (m + 2 * k * (m * m)) → Fin (m + 2 * k * (m * m)) → Prop :=
    fun x y => ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧
      ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))
  have symm : Std.Symm rel :=
    ⟨fun x y ⟨u, v, huv, hadj, p, hp, h⟩ => ⟨u, v, huv, hadj, p, hp, h.symm⟩⟩
  have loopless : Std.Irrefl rel := by
    constructor
    intro x ⟨u, v, huv, _, p, hp, h⟩
    have huv' : u.val < v.val := huv
    have hu := u.isLt
    have hv := v.isLt
    have hmul : u.val * m + v.val + 1 ≤ m * m := by
      have h1 : (u.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m u.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hlo : m ≤ m + 2 * k * (u.val * m + v.val) := Nat.le_add_right _ _
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases (hQ u v p x).1 h1 with ⟨ha0, hax⟩ | ⟨ha1, hax⟩ | ⟨ha1, ha2, hax⟩ <;>
      rcases (hQ u v (p + 1) x).1 h2 with ⟨hb0, hbx⟩ | ⟨hb1, hbx⟩ | ⟨hb1, hb2, hbx⟩ <;>
      omega
  exact ⟨⟨rel, symm, loopless⟩, fun _ _ => Iff.rfl⟩

end PEqualNP.Outside.L_meta_448

theorem PEqualNP.Outside.L_meta_448 :
    ∀ (m k : ℕ) (H : SimpleGraph (Fin m)) (Q : Fin m → Fin m → ℕ → Fin (m + 2 * k * (m * m)) → Prop), 1 ≤ k → (∀ (u v : Fin m) (p : ℕ) (x : Fin (m + 2 * k * (m * m))), Q u v p x ↔ (p = 0 ∧ x.val = u.val) ∨ (p = 2 * k + 1 ∧ x.val = v.val) ∨ (1 ≤ p ∧ p ≤ 2 * k ∧ x.val + 1 = m + 2 * k * (u.val * m + v.val) + p)) → ∃ S : SimpleGraph (Fin (m + 2 * k * (m * m))), (∀ x y : Fin (m + 2 * k * (m * m)), S.Adj x y ↔ ∃ u v : Fin m, u < v ∧ H.Adj u v ∧ ∃ p : ℕ, p ≤ 2 * k ∧ ((Q u v p x ∧ Q u v (p + 1) y) ∨ (Q u v p y ∧ Q u v (p + 1) x))) :=
  PEqualNP.Outside.L_meta_448.mk_subdiv
