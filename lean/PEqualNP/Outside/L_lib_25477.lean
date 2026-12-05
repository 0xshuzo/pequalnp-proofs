import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25477

abbrev V := Fin 16
abbrev Graph := V → V → Bool

-- Vertices 0,1,2,3 form the central bag. Four diamonds force them to
-- have the colours of 4,5,10,11 respectively.
def G (x y : V) : Bool := (![ 204, 780, 12291, 49155, 224, 784, 145, 81, 546, 290, 14336, 50176, 9220, 5124, 34824, 18440 ] x : ℕ).testBit y.val
def H (x y : V) : Bool := (![ 254, 829, 15371, 52231, 227, 787, 145, 81, 546, 290, 14348, 50188, 9220, 5124, 34824, 18440 ] x : ℕ).testBit y.val
def rank (x : V) : ℕ := 15 - x.val

def Cl (L : Graph) : Prop :=
  L 0 4 = true ∨ L 1 5 = true ∨ L 2 10 = true ∨ L 3 11 = true ∨
  (L 0 1 = true ∧ L 2 3 = true)

def same (u v a b : V) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

def danger (t₀ t₁ : Bool) (a b : V) : Prop :=
  same 0 4 a b ∨ same 1 5 a b ∨ same 2 10 a b ∨ same 3 11 a b ∨
  (same 0 1 a b ∧ t₁ = true) ∨ (same 2 3 a b ∧ t₀ = true)

instance (u v a b : V) : Decidable (same u v a b) := by unfold same; infer_instance
instance (t₀ t₁ : Bool) (a b : V) : Decidable (danger t₀ t₁ a b) := by unfold danger; infer_instance

def compatible (u v x y : V) : Prop :=
  (u = x ∨ H u x = true) ∧ (u = y ∨ H u y = true) ∧
  (v = x ∨ H v x = true) ∧ (v = y ∨ H v y = true)

instance (u v x y : V) : Decidable (compatible u v x y) := by unfold compatible; infer_instance

theorem necessaryAdd (L T : Graph) (a b : V) (hn : ¬ Cl L) (ht : Cl T)
    (sub : ∀ u v, T u v = true → L u v = true ∨ same u v a b) :
    danger (L 0 1) (L 2 3) a b := by
  unfold Cl at hn ht
  unfold danger
  rcases ht with h | h | h | h | ⟨h,k⟩
  · rcases sub _ _ h with hold | hnew <;> tauto
  · rcases sub _ _ h with hold | hnew <;> tauto
  · rcases sub _ _ h with hold | hnew <;> tauto
  · rcases sub _ _ h with hold | hnew <;> tauto
  · rcases sub _ _ h with hold | hnew <;> rcases sub _ _ k with kold | knew
    · tauto
    · tauto
    · tauto
    · have no : ∀ a b : V, ¬ (same 0 1 a b ∧ same 2 3 a b) := by decide
      exact False.elim (no a b ⟨hnew,knew⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem blockedTriangle : ∀ t₀ t₁ : Bool, ¬ (t₀ = true ∧ t₁ = true) →
    ∀ a b : V, danger t₀ t₁ a b → ∀ c : V, danger t₀ t₁ b c →
    H a c = true →
    (G a c = false → t₀ = true → compatible a c 0 1) →
    (G a c = false → t₁ = true → compatible a c 2 3) → False := by decide +kernel

-- Each of the two possible covers omits the four copy pairs and one
-- central edge. Neither cover contains a four-clique.
def cover (t : Bool) (a b : V) : Bool :=
  H a b && !decide (same 0 4 a b ∨ same 1 5 a b ∨ same 2 10 a b ∨ same 3 11 a b ∨
    (if t then same 0 1 a b else same 2 3 a b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem noFour : ∀ t, ∀ a b : V, cover t a b = true → ∀ c : V,
    cover t a c = true → cover t b c = true → ∀ d : V,
    cover t a d = true → cover t b d = true → cover t c d = true → False := by decide +kernel

theorem normalize (L : Graph) (sym : ∀ x y, L x y = L y x)
    (u v a b : V) (e : L a b = true) (eq : same u v a b) : L u v = true := by
  rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  · exact (sym _ _).trans e

theorem leaf (L : Graph) (sym : ∀ x y, L x y = L y x)
    (sub : ∀ x y, L x y = true → H x y = true)
    (f : Fin 4 → V) (hf : ∀ i j, i ≠ j → L (f i) (f j) = true) : Cl L := by
  classical
  by_contra hn
  let t := !(L 0 1)
  have covered (a b : V) (e : L a b = true) : cover t a b = true := by
    simp only [cover,sub a b e,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
    intro h
    have tr := fun u v => normalize L sym u v a b e
    apply hn
    rcases h with h | h | h | h | h
    · exact Or.inl (tr _ _ h)
    · exact Or.inr (Or.inl (tr _ _ h))
    · exact Or.inr (Or.inr (Or.inl (tr _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (tr _ _ h))))
    · cases e0 : L 0 1 with
      | false =>
        have h' : same 0 1 a b := by simpa [t,e0] using h
        have := tr _ _ h'
        simp [e0] at this
      | true =>
        have h' : same 2 3 a b := by simpa [t,e0] using h
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e0,tr _ _ h'⟩)))
  exact noFour t _ _ (covered _ _ (hf 0 1 (by decide))) _ (covered _ _ (hf 0 2 (by decide)))
    (covered _ _ (hf 1 2 (by decide))) _ (covered _ _ (hf 0 3 (by decide)))
    (covered _ _ (hf 1 3 (by decide))) (covered _ _ (hf 2 3 (by decide)))

theorem noColor : ¬ ∃ col : V → Fin 3, ∀ u v, G u v = true → col u ≠ col v := by
  rintro ⟨col,h⟩
  have diamond : ∀ x y d e : Fin 3, x ≠ d → x ≠ e → y ≠ d → y ≠ e → d ≠ e → x = y := by decide
  have eq0 := diamond (col 0) (col 4) (col 6) (col 7) (h 0 6 (by decide)) (h 0 7 (by decide)) (h 4 6 (by decide)) (h 4 7 (by decide)) (h 6 7 (by decide))
  have eq1 := diamond (col 1) (col 5) (col 8) (col 9) (h 1 8 (by decide)) (h 1 9 (by decide)) (h 5 8 (by decide)) (h 5 9 (by decide)) (h 8 9 (by decide))
  have eq2 := diamond (col 2) (col 10) (col 12) (col 13) (h 2 12 (by decide)) (h 2 13 (by decide)) (h 10 12 (by decide)) (h 10 13 (by decide)) (h 12 13 (by decide))
  have eq3 := diamond (col 3) (col 11) (col 14) (col 15) (h 3 14 (by decide)) (h 3 15 (by decide)) (h 11 14 (by decide)) (h 11 15 (by decide)) (h 14 15 (by decide))
  have n01 : col 0 ≠ col 1 := by rw [eq0,eq1]; exact h 4 5 (by decide)
  have n23 : col 2 ≠ col 3 := by rw [eq2,eq3]; exact h 10 11 (by decide)
  have coincidence : ∀ a b c d : Fin 3, a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by decide
  have r := coincidence (col 0) (col 1) (col 2) (col 3)
  rcases r with e | e | e | e | e | e
  · exact n01 e
  · exact h 0 2 (by decide) e
  · exact h 0 3 (by decide) e
  · exact h 1 2 (by decide) e
  · exact h 1 3 (by decide) e
  · exact n23 e

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2400000 in
theorem peo : ∀ v x y : V, x ≠ y → H v x = true → H v y = true →
    rank v < rank x → rank v < rank y → H x y = true := by decide +kernel

end PEqualNP.Outside.L_lib_25477

open PEqualNP.Outside.L_lib_25477

theorem PEqualNP.Outside.L_lib_25477 : ¬ (∀ (n : ℕ) (adj H : Fin n → Fin n → Bool) (p : Fin n → ℕ) (Cl : (Fin n → Fin n → Bool) → Prop),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ u v, H u v = H v u) → (∀ u, H u u = false) → (∀ u v, adj u v = true → H u v = true) →
  (∀ u v, u ≠ v → p u ≠ p v) →
  (∀ v x y, x ≠ y → H v x = true → H v y = true → p v < p x → p v < p y → H x y = true) →
  let line : (Fin n → Fin n → Bool) → Prop := fun L =>
      (∀ u v, L u v = L v u) ∧ (∀ u v, adj u v = true → L u v = true) ∧ (∀ u v, L u v = true → H u v = true) ∧
      (∀ u v x y, L u v = true → adj u v = false → L x y = true → adj x y = false →
         (u = x ∨ H u x = true) ∧ (u = y ∨ H u y = true) ∧ (v = x ∨ H v x = true) ∧ (v = y ∨ H v y = true))
  (∀ L, line L → (∃ f : Fin 4 → Fin n, Function.Injective f ∧ ∀ i j, i ≠ j → L (f i) (f j) = true) → Cl L) →
  (∀ (L L1 L2 : Fin n → Fin n → Bool) (a b c : Fin n), line L → line L1 → line L2 → Cl L1 → Cl L2 →
     L a c = true → H a b = true → H b c = true →
     (∀ u v, L1 u v = true → L u v = true ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
     (∀ u v, L2 u v = true → L u v = true ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b)) → Cl L) →
  (¬ ∃ col : Fin n → Fin 3, ∀ u v, adj u v = true → col u ≠ col v) →
  Cl adj) := by
  intro purported
  have yes := purported 16 G H rank Cl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) peo
  dsimp only at yes
  have impossible : ¬ Cl G := by unfold Cl; decide
  apply impossible
  apply yes
  · rintro L line ⟨f,_,hf⟩
    exact leaf L line.1 line.2.2.1 f hf
  · intro L L1 L2 a b c line _ _ h1 h2 ac _ _ s1 s2
    by_contra hn
    have d1 := necessaryAdd L L1 a b hn h1 s1
    have d2 := necessaryAdd L L2 b c hn h2 s2
    apply blockedTriangle (L 0 1) (L 2 3) (fun h => hn (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      a b d1 c d2 (line.2.2.1 _ _ ac)
    · intro h0 hc
      exact line.2.2.2 _ _ _ _ ac h0 hc (by decide)
    · intro h0 hc
      exact line.2.2.2 _ _ _ _ ac h0 hc (by decide)
  · exact noColor
