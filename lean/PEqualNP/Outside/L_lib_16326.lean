import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16326_aux

private def u₁ (a : ZMod 3) : ℤ := if a = 0 then 2 else -1
private def u₂ (a : ZMod 3) : ℤ := if a = 0 then 0 else if a = 1 then 1 else -1

private def neigh {n : ℕ} (adj : Fin n → Fin n → Bool) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => adj v w = true

private def plus {n : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (v : Fin n) :
    Finset (Fin n) := Finset.univ.filter fun w => adj v w = true ∧ c w = c v + 1

private def minus {n : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (v : Fin n) :
    Finset (Fin n) := Finset.univ.filter fun w => adj v w = true ∧ c w = c v + 2

private def rho {n : ℕ} (u : ZMod 3 → ℤ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (v : Fin n) : ℤ :=
  2 * (neigh adj v).sum (fun w => u (c w)) + ((neigh adj v).card : ℤ) * u (c v)

private theorem other_color : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ b = a + 2 := by
  decide +kernel

private theorem increments_ne : ∀ a : ZMod 3, a + 1 ≠ a + 2 := by
  decide +kernel

private theorem split_neighbors {n : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (proper : ∀ v w, adj v w = true → c v ≠ c w) (v : Fin n) :
    plus adj c v ∪ minus adj c v = neigh adj v := by
  ext w
  simp only [plus, minus, neigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases other_color (c v) (c w) (proper v w h) with h₁ | h₂
    · exact Or.inl ⟨h, h₁⟩
    · exact Or.inr ⟨h, h₂⟩

private theorem disjoint_neighbors {n : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (v : Fin n) : Disjoint (plus adj c v) (minus adj c v) := by
  rw [Finset.disjoint_left]
  intro w h₁ h₂
  have e₁ : c w = c v + 1 := (Finset.mem_filter.mp h₁).2.2
  have e₂ : c w = c v + 2 := (Finset.mem_filter.mp h₂).2.2
  exact increments_ne (c v) (e₁.symm.trans e₂)

private theorem degree_split {n : ℕ} (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (proper : ∀ v w, adj v w = true → c v ≠ c w) (v : Fin n) :
    (neigh adj v).card = (plus adj c v).card + (minus adj c v).card := by
  rw [← split_neighbors adj c proper v, Finset.card_union_of_disjoint (disjoint_neighbors adj c v)]

private theorem rho_split {n : ℕ} (u : ZMod 3 → ℤ) (adj : Fin n → Fin n → Bool)
    (c : Fin n → ZMod 3) (proper : ∀ v w, adj v w = true → c v ≠ c w) (v : Fin n) :
    rho u adj c v =
      2 * (((plus adj c v).card : ℤ) * u (c v + 1) +
           ((minus adj c v).card : ℤ) * u (c v + 2)) +
        (((plus adj c v).card : ℤ) + ((minus adj c v).card : ℤ)) * u (c v) := by
  have hp : (plus adj c v).sum (fun w => u (c w)) =
      (plus adj c v).sum (fun _ => u (c v + 1)) :=
    Finset.sum_congr rfl (fun _ hw => congrArg u (Finset.mem_filter.mp hw).2.2)
  have hm : (minus adj c v).sum (fun w => u (c w)) =
      (minus adj c v).sum (fun _ => u (c v + 2)) :=
    Finset.sum_congr rfl (fun _ hw => congrArg u (Finset.mem_filter.mp hw).2.2)
  have hsum : (neigh adj v).sum (fun w => u (c w)) =
      ((plus adj c v).card : ℤ) * u (c v + 1) + ((minus adj c v).card : ℤ) * u (c v + 2) := by
    rw [← split_neighbors adj c proper v, Finset.sum_union (disjoint_neighbors adj c v), hp, hm]
    simp
  rw [rho, hsum, degree_split adj c proper v, Nat.cast_add]

private theorem all_colors : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by
  decide +kernel

private theorem norm_by_color (a : ZMod 3) (p m : ℤ) :
    let f := fun u : ZMod 3 → ℤ => 2 * (p * u (a + 1) + m * u (a + 2)) + (p + m) * u a
    f u₁ * f u₁ + 3 * f u₂ * f u₂ = 12 * ((p - m) * (p - m)) := by
  have h₁ : (0 : ZMod 3) + 1 = 1 := by decide
  have h₂ : (0 : ZMod 3) + 2 = 2 := by decide
  have h₃ : (1 : ZMod 3) + 1 = 2 := by decide
  have h₄ : (1 : ZMod 3) + 2 = 0 := by decide
  have h₅ : (2 : ZMod 3) + 1 = 0 := by decide
  have h₆ : (2 : ZMod 3) + 2 = 1 := by decide
  have h₇ : (1 : ZMod 3) ≠ 0 := by decide
  have h₈ : (2 : ZMod 3) ≠ 0 := by decide
  have h₉ : (2 : ZMod 3) ≠ 1 := by decide
  rcases all_colors a with h | h | h <;> rw [h] <;>
    simp [h₁, h₂, h₃, h₄, h₅, h₆, u₁, u₂, h₇, h₈, h₉] <;> ring

end PEqualNP.Outside.L_lib_16326_aux

open PEqualNP.Outside.L_lib_16326_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_16326 :
let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  let deg : Fin n → ℕ := fun v => (Finset.univ.filter (fun w : Fin n => adj v w = true)).card;
  let dP : Fin n → ℕ := fun v => (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = c v + 1)).card;
  let dM : Fin n → ℕ := fun v => (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = c v + 2)).card;
  let r1 : Fin n → ℤ := fun v =>
    2 * (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w => u1 (c w)) + (deg v : ℤ) * u1 (c v);
  let r2 : Fin n → ℤ := fun v =>
    2 * (Finset.univ.filter (fun w : Fin n => adj v w = true)).sum (fun w => u2 (c w)) + (deg v : ℤ) * u2 (c v);
  (∀ v : Fin n, deg v = dP v + dM v) ∧
  (∀ v : Fin n, r1 v * r1 v + 3 * r2 v * r2 v = 12 * ((dP v : ℤ) - (dM v : ℤ)) * ((dP v : ℤ) - (dM v : ℤ))) ∧
  (∀ v : Fin n, (r1 v = 0 ∧ r2 v = 0) ↔ dP v = dM v) ∧
  (∀ v : Fin n, deg v % 2 = 1 → 12 ≤ r1 v * r1 v + 3 * r2 v * r2 v) ∧
  ((Finset.univ : Finset (Fin n)).sum (fun v => r1 v * r1 v + 3 * r2 v * r2 v) =
    12 * (Finset.univ : Finset (Fin n)).sum (fun v => ((dP v : ℤ) - (dM v : ℤ)) * ((dP v : ℤ) - (dM v : ℤ)))) := by
  dsimp only
  intro n adj c proper
  let p := fun v => (plus adj c v).card
  let m := fun v => (minus adj c v).card
  let d := fun v => (neigh adj v).card
  let s := fun v => (p v : ℤ) - (m v : ℤ)
  let x := rho u₁ adj c
  let y := rho u₂ adj c
  change (∀ v, d v = p v + m v) ∧
    (∀ v, x v * x v + 3 * y v * y v = 12 * s v * s v) ∧
    (∀ v, (x v = 0 ∧ y v = 0) ↔ p v = m v) ∧
    (∀ v, d v % 2 = 1 → 12 ≤ x v * x v + 3 * y v * y v) ∧
    (Finset.univ.sum (fun v => x v * x v + 3 * y v * y v) =
      12 * Finset.univ.sum (fun v => s v * s v))
  have hdegree (v : Fin n) : d v = p v + m v := degree_split adj c proper v
  have hnorm (v : Fin n) : x v * x v + 3 * y v * y v = 12 * s v * s v := by
    change rho u₁ adj c v * rho u₁ adj c v + 3 * rho u₂ adj c v * rho u₂ adj c v =
      12 * s v * s v
    rw [rho_split u₁ adj c proper v, rho_split u₂ adj c proper v]
    simpa only [mul_assoc] using norm_by_color (c v) (p v) (m v)
  refine ⟨hdegree, hnorm, ?_, ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨hx, hy⟩
      have zero : 12 * (s v * s v) = 0 := by simpa [hx, hy, mul_assoc] using (hnorm v).symm
      have nz : (12 : ℤ) ≠ 0 := by decide
      have hs : s v = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)).elim id id
      have he : (p v : ℤ) = (m v : ℤ) := sub_eq_zero.mp hs
      exact_mod_cast he
    · intro h
      have hs : s v = 0 := by simp [s, h]
      have zero : x v * x v + 3 * y v * y v = 0 := by simpa [hs] using hnorm v
      have hz₁ : x v * x v = 0 := by nlinarith only [zero, mul_self_nonneg (x v), mul_self_nonneg (y v)]
      have hz₂ : y v * y v = 0 := by nlinarith only [zero, mul_self_nonneg (x v), mul_self_nonneg (y v)]
      exact ⟨(mul_eq_zero.mp hz₁).elim id id, (mul_eq_zero.mp hz₂).elim id id⟩
  · intro v hodd
    have he : p v ≠ m v := by
      intro h
      have hd := hdegree v
      omega
    have hcast : (p v : ℤ) ≠ (m v : ℤ) := by exact_mod_cast he
    have hs : s v ≠ 0 := sub_ne_zero.mpr hcast
    have positive : 1 ≤ s v * s v := by
      have nonnegative := mul_self_nonneg (s v)
      have nonzero := mul_ne_zero hs hs
      omega
    rw [hnorm v, mul_assoc]
    omega
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by simpa only [mul_assoc] using hnorm v)
