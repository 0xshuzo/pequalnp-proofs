import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9815.Rectangle

abbrev V := Fin 7
abbrev X := V → Bool
def edge (i j : V) : Bool := (([10,69,66,49,88,44,22] : List ℕ).getD i.val 0).testBit j.val
def one (j : V) : X := fun v => decide (v = j)
def zeros (i : V) : X := fun j => !edge i j
def hit (i : V) (y : X) : Prop := ∃ j, y j = true ∧ edge i j = true
def rows (A : X → X) (k i : V) : Prop := A (zeros i) k = false
def cols (A : X → X) (k j : V) : Prop := A (one j) k = true

private theorem topbit (x : Bool) (h : true ≤ x) : x = true := by
  cases x
  · exact False.elim ((by decide : ¬ (true ≤ false)) h)
  · rfl

theorem bicliques (A : X → X) (read : V → X → Bool) (supply : Monotone A)
    (receiver : ∀ i, Monotone (read i)) (fits : ∀ i y, read i (A y) = true ↔ hit i y)
    (i j : V) : edge i j = true ↔ ∃ k, rows A k i ∧ cols A k j := by
  constructor
  · intro h
    by_contra bad
    have le : A (one j) ≤ A (zeros i) := by
      intro k
      change A (one j) k ≤ A (zeros i) k
      cases ha : A (one j) k <;> cases hb : A (zeros i) k
      · decide
      · decide
      · exact False.elim (bad ⟨k,hb,ha⟩)
      · decide
    have hy := (fits i (one j)).mpr ⟨j, by simp [one], h⟩
    have hz := receiver i le
    rw [hy] at hz
    have ex := (fits i (zeros i)).mp (topbit _ hz)
    obtain ⟨v,hv,he⟩ := ex
    simp [zeros,he] at hv
  · rintro ⟨k,hk,hj⟩
    by_contra bad
    have h0 : edge i j = false := by cases h : edge i j <;> simp_all
    have le : one j ≤ zeros i := by
      intro v
      by_cases he : v = j
      · subst v; simp [one,zeros,h0]
      · simp [one,he]
    have hle := supply le k
    change A (zeros i) k = false at hk
    change A (one j) k = true at hj
    rw [hk,hj] at hle
    exact (by decide : ¬ (true ≤ false)) hle

theorem exact_row_feature (A : X → X) (supply : Monotone A) (i k : V)
    (hzero : rows A k i) (hs : ∀ j, edge i j = true → cols A k j) :
    ∀ y, A y k = true ↔ hit i y := by
  intro y
  constructor
  · intro yes
    by_contra bad
    have le : y ≤ zeros i := by
      intro j
      cases hx : y j with
      | false => simp
      | true =>
        cases h : edge i j with
        | false => simp [zeros,h]
        | true => exact False.elim (bad ⟨j,hx,h⟩)
    have hle := supply le k
    change A (zeros i) k = false at hzero
    rw [hzero,yes] at hle
    exact (by decide : ¬ (true ≤ false)) hle
  · rintro ⟨j,hj,he⟩
    have le : one j ≤ y := by
      intro v
      by_cases eq : v = j
      · subst v; simp [one,hj]
      · simp [one,eq]
    have hle := supply le k
    have yes : A (one j) k = true := hs j he
    rw [yes] at hle
    exact topbit _ hle

end PEqualNP.Outside.L_meta_9815.Rectangle
