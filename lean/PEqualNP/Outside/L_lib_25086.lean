import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25086_aux

theorem tg_pres {α : Type} (r : α → α → Prop) (T : α → Prop) (h : ∀ x y, r x y → T x → T y) :
    ∀ x y, Relation.TransGen r x y → T x → T y := by
  intro x y hxy
  induction hxy with
  | single h' => exact h _ _ h'
  | tail _ h' ih => exact fun hx => h _ _ h' (ih hx)

theorem main :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) → adj a b = true →
    (∀ v, v ≠ a → v ≠ b → (adj a v = true ∨ adj b v = true)) →
    let rest : Fin n → Prop := fun v => v ≠ a ∧ v ≠ b
    let same : Fin n → Fin n → Prop := fun u v =>
      adj a u = adj a v ∧ adj b u = adj b v ∧ ¬ (adj a u = true ∧ adj b u = true)
    let step : Fin n × Bool → Fin n × Bool → Prop := fun p q =>
      rest p.1 ∧ rest q.1 ∧
      ((p.2 = true ∧ q.2 = false ∧ adj p.1 q.1 = true) ∨
       (p.2 = false ∧ q.2 = true ∧
         ((adj p.1 q.1 = true ∧ same p.1 q.1) ∨ (p.1 = q.1 ∧ adj a q.1 = true ∧ adj b q.1 = true))))
    (∃ p : Fin n → Bool,
        (∀ v, v ≠ a → v ≠ b → adj a v = true → adj b v = true → p v = true) ∧
        (∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → adj u v = true → ¬ (p u = true ∧ p v = true)) ∧
        (∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → adj u v = true → adj a u = adj a v → adj b u = adj b v →
          ¬ (adj a u = true ∧ adj b u = true) → (p u = true ∨ p v = true))) →
    ¬ ∃ v : Fin n, Relation.TransGen step (v, true) (v, false) ∧ Relation.TransGen step (v, false) (v, true) := by
  intro n adj a b _ _ _ _ rest same step hp
  obtain ⟨p, h1, h2, h3⟩ := hp
  have hs : ∀ x y, step x y → p x.1 = x.2 → p y.1 = y.2 := by
    rintro ⟨x, xs⟩ ⟨y, ys⟩ hxy hx
    simp only [step, rest, same] at hxy
    obtain ⟨⟨hxa, hxb⟩, ⟨hya, hyb⟩, h⟩ := hxy
    change p x = xs at hx
    show p y = ys
    rcases h with ⟨rfl, rfl, hxy⟩ | ⟨rfl, rfl, ⟨hxy, hs1, hs2, hs3⟩ | ⟨rfl, ha, hb⟩⟩
    · cases hy : p y
      · rfl
      · exact absurd ⟨hx, hy⟩ (h2 x y hxa hxb hya hyb hxy)
    · rcases h3 x y hxa hxb hya hyb hxy hs1 hs2 hs3 with h | h
      · rw [hx] at h
        exact absurd h (by decide)
      · exact h
    · exact h1 _ hya hyb ha hb
  rintro ⟨v, hv1, hv2⟩
  cases hpv : p v
  · have h' : p v = true := tg_pres step (fun q : Fin n × Bool => p q.1 = q.2) hs _ _ hv2 hpv
    rw [hpv] at h'
    exact absurd h' (by decide)
  · have h' : p v = false := tg_pres step (fun q : Fin n × Bool => p q.1 = q.2) hs _ _ hv1 hpv
    rw [hpv] at h'
    exact absurd h' (by decide)

end PEqualNP.Outside.L_lib_25086_aux

theorem PEqualNP.Outside.L_lib_25086 :
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) → adj a b = true →
    (∀ v, v ≠ a → v ≠ b → (adj a v = true ∨ adj b v = true)) →
    let rest : Fin n → Prop := fun v => v ≠ a ∧ v ≠ b
    let same : Fin n → Fin n → Prop := fun u v =>
      adj a u = adj a v ∧ adj b u = adj b v ∧ ¬ (adj a u = true ∧ adj b u = true)
    let step : Fin n × Bool → Fin n × Bool → Prop := fun p q =>
      rest p.1 ∧ rest q.1 ∧
      ((p.2 = true ∧ q.2 = false ∧ adj p.1 q.1 = true) ∨
       (p.2 = false ∧ q.2 = true ∧
         ((adj p.1 q.1 = true ∧ same p.1 q.1) ∨ (p.1 = q.1 ∧ adj a q.1 = true ∧ adj b q.1 = true))))
    (∃ p : Fin n → Bool,
        (∀ v, v ≠ a → v ≠ b → adj a v = true → adj b v = true → p v = true) ∧
        (∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → adj u v = true → ¬ (p u = true ∧ p v = true)) ∧
        (∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → adj u v = true → adj a u = adj a v → adj b u = adj b v →
          ¬ (adj a u = true ∧ adj b u = true) → (p u = true ∨ p v = true))) →
    ¬ ∃ v : Fin n, Relation.TransGen step (v, true) (v, false) ∧ Relation.TransGen step (v, false) (v, true) := by
  exact PEqualNP.Outside.L_lib_25086_aux.main
