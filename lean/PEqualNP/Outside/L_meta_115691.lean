import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_115691 : (
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
  letI : ∀ R : Prop, Decidable R := Classical.propDecidable
  let feasible := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    x2 = (20 : ℕ) ∧
    (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) ∧
    (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) ∧
    (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) ∧
    (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) ∧
    (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13)
  let pts := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    Finset.univ.filter (fun v : Fin (42 : ℕ) => (v : ℕ) < 21 ∧ ∀ i : Fin x2, x3 i ≠ {v} ∧ x4 i ≠ {v})
  let lns := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    Finset.univ.filter (fun v : Fin (42 : ℕ) => 21 ≤ (v : ℕ) ∧ ∀ i : Fin x2, x3 i ≠ {v} ∧ x4 i ≠ {v})
  let inc := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    ((pts x2 x3 x4 ×ˢ lns x2 x3 x4).filter (fun e : Fin (42 : ℕ) × Fin (42 : ℕ) => x1.Adj e.1 e.2)).card
  (∃ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), feasible x2 x3 x4) →
  ∃ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), feasible x2 x3 x4 ∧
    let p := (pts x2 x3 x4).card
    let q := (lns x2 x3 x4).card
    let a := min p q
    let b := max p q
    let E := inc x2 x3 x4
    9 ≤ a ∧ (a = 9 → b ≤ 11 → 17 ≤ E) ∧ (a = 10 → b = 10 → 16 ≤ E)) →
(
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
  letI : ∀ R : Prop, Decidable R := Classical.propDecidable
  let feasible := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    x2 = (20 : ℕ) ∧
    (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) ∧
    (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) ∧
    (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) ∧
    (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) ∧
    (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13)
  let pts := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    Finset.univ.filter (fun v : Fin (42 : ℕ) => (v : ℕ) < 21 ∧ ∀ i : Fin x2, x3 i ≠ {v} ∧ x4 i ≠ {v})
  let lns := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    Finset.univ.filter (fun v : Fin (42 : ℕ) => 21 ≤ (v : ℕ) ∧ ∀ i : Fin x2, x3 i ≠ {v} ∧ x4 i ≠ {v})
  let inc := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    ((pts x2 x3 x4 ×ˢ lns x2 x3 x4).filter (fun e : Fin (42 : ℕ) × Fin (42 : ℕ) => x1.Adj e.1 e.2)).card
  ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), feasible x2 x3 x4 →
    let p := (pts x2 x3 x4).card
    let q := (lns x2 x3 x4).card
    let a := min p q
    let b := max p q
    let E := inc x2 x3 x4
    E = 16 → a = 10 → b = 10 → False) →
(
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
  letI : ∀ R : Prop, Decidable R := Classical.propDecidable
  let feasible := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    x2 = (20 : ℕ) ∧
    (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) ∧
    (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) ∧
    (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) ∧
    (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) ∧
    (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13)
  let pts := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    Finset.univ.filter (fun v : Fin (42 : ℕ) => (v : ℕ) < 21 ∧ ∀ i : Fin x2, x3 i ≠ {v} ∧ x4 i ≠ {v})
  let lns := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    Finset.univ.filter (fun v : Fin (42 : ℕ) => 21 ≤ (v : ℕ) ∧ ∀ i : Fin x2, x3 i ≠ {v} ∧ x4 i ≠ {v})
  let inc := fun (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))) =>
    ((pts x2 x3 x4 ×ˢ lns x2 x3 x4).filter (fun e : Fin (42 : ℕ) × Fin (42 : ℕ) => x1.Adj e.1 e.2)).card
  ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), feasible x2 x3 x4 →
    let p := (pts x2 x3 x4).card
    let q := (lns x2 x3 x4).card
    let a := min p q
    let b := max p q
    let E := inc x2 x3 x4
    17 ≤ E → 9 ≤ a → (E = 17 → (a = 9 ∧ b ≤ 12) ∨ (a = 10 ∧ b ≤ 11)) → False) →
(
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
  letI : ∀ R : Prop, Decidable R := Classical.propDecidable
  ∀ (P Q : Finset (Fin (42 : ℕ))), (∀ v ∈ P, (v : ℕ) < 21) → (∀ v ∈ Q, 21 ≤ (v : ℕ)) →
    let p := P.card
    let q := Q.card
    let E := ((P ×ˢ Q).filter (fun e : Fin (42 : ℕ) × Fin (42 : ℕ) => x1.Adj e.1 e.2)).card
    5 * (p + q) ≤ E + 105 ∧ 15 * p ≤ 2 * E + p * (p - 1) / 2 + 6 * (21 - q) + q) →
(
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False) := by
  intro H1 H2 H3 H4
  have arith : ∀ p q E : ℕ,
      (9 ≤ min p q ∧ (min p q = 9 → max p q ≤ 11 → 17 ≤ E) ∧ (min p q = 10 → max p q = 10 → 16 ≤ E)) →
      (E = 16 → min p q = 10 → max p q = 10 → False) →
      (17 ≤ E → 9 ≤ min p q → (E = 17 → (min p q = 9 ∧ max p q ≤ 12) ∨ (min p q = 10 ∧ max p q ≤ 11)) → False) →
      (5 * (p + q) ≤ E + 105 ∧ 15 * p ≤ 2 * E + p * (p - 1) / 2 + 6 * (21 - q) + q) → False := by
      intro p q E hn h2 h3 h4
      obtain ⟨hn1, hn2, hn3⟩ := hn
      obtain ⟨h4a, h4b⟩ := h4
      have hE : E ≤ 17 := by
        by_contra hc
        exact h3 (by omega) hn1 (fun h => absurd h (by omega))
      have h3' : ¬ (E = 17 ∧ ((min p q = 9 ∧ max p q ≤ 12) ∨ (min p q = 10 ∧ max p q ≤ 11))) :=
        fun ⟨_, b⟩ => h3 (by omega) hn1 (fun _ => b)
      have h2' : ¬ (E = 16 ∧ min p q = 10 ∧ max p q = 10) := fun ⟨a, b, c⟩ => h2 a b c
      have hn2' : ¬ (min p q = 9 ∧ max p q ≤ 11 ∧ E < 17) := fun ⟨a, b, c⟩ => absurd (hn2 a b) (by omega)
      have hn3' : ¬ (min p q = 10 ∧ max p q = 10 ∧ E < 16) := fun ⟨a, b, c⟩ => absurd (hn3 a b) (by omega)
      have hp : p ≤ 24 := by omega
      have hp9 : 9 ≤ p := by omega
      clear h2 h3 hn2 hn3
      rcases le_total p q with h | h
      · rw [min_eq_left h, max_eq_right h] at *
        interval_cases p <;> omega
      · rw [min_eq_right h, max_eq_left h] at *
        interval_cases p <;> omega
  intro x1 x2 x3 x4 h1 h2 h3 h4 h5 h6
  obtain ⟨y2, y3, y4, hf, hn⟩ := H1 ⟨x2, x3, x4, h1, h2, h3, h4,
    fun x9 ha hb => by
      obtain ⟨u, w, hd, he⟩ := h5 x9 ha hb
      exact ⟨u, w, hd, by convert he⟩, h6⟩
  refine arith _ _ _ hn (H2 y2 y3 y4 hf) (H3 y2 y3 y4 hf) (H4 _ _ ?_ ?_)
  · intro v hv
    simp only [Finset.mem_filter] at hv
    exact hv.2.1
  · intro v hv
    simp only [Finset.mem_filter] at hv
    exact hv.2.1
