import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25046_aux

variable {n : ℕ} {R : Fin n × Bool → Fin n × Bool → Prop}

def neg (p : Fin n × Bool) : Fin n × Bool := (p.1, !p.2)

theorem neg_reach (hsym : ∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2)) {p q : Fin n × Bool}
    (h : Relation.ReflTransGen R p q) : Relation.ReflTransGen R (neg q) (neg p) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hsym _ _ hbc) ih

structure Good (R : Fin n × Bool → Fin n × Bool → Prop) (S : Fin n × Bool → Prop) : Prop where
  closed : ∀ p q, S p → R p q → S q
  cons : ∀ v b, S (v, b) → ¬ S (v, !b)

theorem Good.reach {S : Fin n × Bool → Prop} (hS : Good R S) {p q : Fin n × Bool}
    (hp : S p) (h : Relation.ReflTransGen R p q) : S q := by
  induction h with
  | refl => exact hp
  | tail _ hbc ih => exact hS.closed _ _ ih hbc

theorem extend (hsym : ∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2)) {S : Fin n × Bool → Prop}
    (hS : Good R S) (l : Fin n × Bool) (hl : ¬ Relation.TransGen R l (neg l)) (hn : ¬ S (neg l)) :
    Good R (fun q => S q ∨ Relation.ReflTransGen R l q) := by
  constructor
  · rintro p q (hp | hp) hpq
    · exact Or.inl (hS.closed _ _ hp hpq)
    · exact Or.inr (hp.tail hpq)
  · rintro v b (h1 | h1) (h2 | h2)
    · exact hS.cons v b h1 h2
    · have h3 := neg_reach hsym h2
      simp only [neg, Bool.not_not] at h3
      exact hn (hS.reach h1 h3)
    · have h3 := neg_reach hsym h1
      exact hn (hS.reach h2 h3)
    · have h3 := neg_reach hsym h2
      simp only [neg, Bool.not_not] at h3
      have h4 := h1.trans h3
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp h4 with he | ht
      · have := congrArg Prod.snd he
        simp only at this
        cases hl2 : l.2 <;> simp [hl2] at this
      · exact hl ht

theorem step (hsym : ∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2))
    (hno : ¬ ∃ v : Fin n, Relation.TransGen R (v, true) (v, false) ∧ Relation.TransGen R (v, false) (v, true))
    {S : Fin n × Bool → Prop} (hS : Good R S) (v : Fin n) :
    ∃ S' : Fin n × Bool → Prop, Good R S' ∧ (∀ p, S p → S' p) ∧ (S' (v, true) ∨ S' (v, false)) := by
  by_cases hv : S (v, true) ∨ S (v, false)
  · exact ⟨S, hS, fun _ h => h, hv⟩
  push Not at hv
  by_cases ht : Relation.TransGen R (v, true) (v, false)
  · have hf : ¬ Relation.TransGen R (v, false) (v, true) := fun hf => hno ⟨v, ht, hf⟩
    refine ⟨_, extend hsym hS (v, false) hf hv.1, fun _ h => Or.inl h,
      Or.inr (Or.inr Relation.ReflTransGen.refl)⟩
  · refine ⟨_, extend hsym hS (v, true) ht hv.2, fun _ h => Or.inl h,
      Or.inl (Or.inr Relation.ReflTransGen.refl)⟩

theorem build (hsym : ∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2))
    (hno : ¬ ∃ v : Fin n, Relation.TransGen R (v, true) (v, false) ∧ Relation.TransGen R (v, false) (v, true)) :
    ∀ k, k ≤ n → ∃ S : Fin n × Bool → Prop, Good R S ∧
      ∀ v : Fin n, v.val < k → S (v, true) ∨ S (v, false) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => False, ⟨fun _ _ h _ => h, fun _ _ h _ => h⟩, fun v hv => absurd hv (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, hS, hdec⟩ := ih (by omega)
    obtain ⟨S', hS', hsub, hv⟩ := step hsym hno hS ⟨k, by omega⟩
    refine ⟨S', hS', fun v hvk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hvk with hlt | heq
    · rcases hdec v hlt with h | h
      · exact Or.inl (hsub _ h)
      · exact Or.inr (hsub _ h)
    · have : v = ⟨k, by omega⟩ := Fin.ext heq
      rw [this]
      exact hv

theorem main (hsym : ∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2))
    (hno : ¬ ∃ v : Fin n, Relation.TransGen R (v, true) (v, false) ∧ Relation.TransGen R (v, false) (v, true)) :
    ∃ σ : Fin n → Bool, ∀ p q : Fin n × Bool, R p q → σ p.1 = p.2 → σ q.1 = q.2 := by
  classical
  obtain ⟨S, hS, hdec⟩ := build hsym hno n le_rfl
  have hall : ∀ v : Fin n, S (v, true) ∨ S (v, false) := fun v => hdec v v.isLt
  refine ⟨fun v => decide (S (v, true)), ?_⟩
  have hin : ∀ p : Fin n × Bool, decide (S (p.1, true)) = p.2 → S p := by
    rintro ⟨v, b⟩ h
    cases b with
    | true => simpa using h
    | false =>
      have hnt : ¬ S (v, true) := by simpa using h
      exact (hall v).resolve_left hnt
  have hout : ∀ p : Fin n × Bool, S p → decide (S (p.1, true)) = p.2 := by
    rintro ⟨v, b⟩ h
    cases b with
    | true => simpa using h
    | false =>
      have hnt : ¬ S (v, true) := hS.cons v false h
      simpa using hnt
  intro p q hpq hp
  exact hout q (hS.closed p q (hin p hp) hpq)

end PEqualNP.Outside.L_lib_25046_aux

theorem PEqualNP.Outside.L_lib_25046 :
    ∀ (n : ℕ) (R : Fin n × Bool → Fin n × Bool → Prop),
      (∀ p q, R p q → R (q.1, !q.2) (p.1, !p.2)) →
      (¬ ∃ v : Fin n, Relation.TransGen R (v, true) (v, false) ∧ Relation.TransGen R (v, false) (v, true)) →
      ∃ σ : Fin n → Bool, ∀ p q : Fin n × Bool, R p q → σ p.1 = p.2 → σ q.1 = q.2 := by
  intro n R hsym hno
  exact PEqualNP.Outside.L_lib_25046_aux.main hsym hno
