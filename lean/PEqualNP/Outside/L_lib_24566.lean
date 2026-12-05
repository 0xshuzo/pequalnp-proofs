import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24566 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u v : Fin n) (x : Bool),
    Relation.ReflTransGen
      (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (u, false) (v, x) →
    ∃ (k : ℕ) (p : Fin (k + 1) → Fin n), p 0 = u ∧ p (Fin.last k) = v ∧
      (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) ∧ (x = true ↔ Odd k)
  ) := by
  intro n adj u v x h
  suffices H : ∀ q : Fin n × Bool, Relation.ReflTransGen
      (fun (p q : Fin n × Bool) => adj p.1 q.1 = true ∧ q.2 = !p.2) (u, false) q →
      ∃ (k : ℕ) (p : Fin (k + 1) → Fin n), p 0 = u ∧ p (Fin.last k) = q.1 ∧
        (∀ i : Fin k, adj (p i.castSucc) (p i.succ) = true) ∧ (q.2 = true ↔ Odd k) by
    exact H (v, x) h
  intro q hq
  induction hq with
  | refl =>
    refine ⟨0, fun _ => u, rfl, rfl, fun i => i.elim0, ?_⟩
    simp
  | tail _ hbc ih =>
    obtain ⟨k, p, h0, hl, hadj, hodd⟩ := ih
    rename_i b c _
    obtain ⟨hab, hx⟩ := hbc
    refine ⟨k + 1, Fin.snoc p c.1, ?_, ?_, ?_, ?_⟩
    · have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]; exact h0
    · simp [Fin.snoc_last]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, Fin.snoc_last]
        rw [show ((Fin.last k).castSucc : Fin (k + 2)) = Fin.castSucc (Fin.last k) from rfl,
          Fin.snoc_castSucc, hl]
        exact hab
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hadj j
    · rw [hx, Nat.odd_add_one, ← hodd]
      cases b.2 <;> simp
