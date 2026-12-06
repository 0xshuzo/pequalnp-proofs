import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30705

def cl30705 : List (List ℕ) :=
  [[1, 2, 5], [1, 2, 7], [1, 2, 8], [1, 5, 7], [1, 5, 8], [1, 7, 12],
   [0, 9, 12], [3, 5, 11], [3, 6, 13], [3, 8, 11], [3, 11, 13],
   [4, 6, 10], [4, 6, 13], [5, 8, 11], [4, 9, 12], [9, 10, 12]]

def len30705 (c : ℕ) : ℕ := (cl30705.getD c []).length

def lit30705 (c p : ℕ) : ℕ := (cl30705.getD c []).getD p 0

def assignOf (b : Fin 7 → Bool) : ℕ → Bool :=
  fun n => if h : n < 7 then b ⟨n, h⟩ else false

def witBits : List (List Bool) :=
  [[false, true, false, true, false, false, false],
   [false, true, true, false, false, false, false],
   [true, false, false, false, false, true, false],
   [false, false, false, false, false, true, false],
   [true, true, true, false, false, false, false],
   [true, true, false, true, false, false, false],
   [false, false, true, false, true, true, false],
   [true, true, true, false, true, true, false],
   [false, false, false, true, false, true, false],
   [true, true, false, false, false, true, false],
   [false, false, true, false, false, false, false],
   [true, true, false, false, false, false, false],
   [false, true, true, true, false, false, false],
   [false, false, true, false, false, true, false],
   [true, false, false, false, true, true, false],
   [true, true, true, false, true, false, false]]

def witA (c : ℕ) : ℕ → Bool := fun n => (witBits.getD c []).getD n false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma key30705 : ∀ b : Fin 7 → Bool, ∃ c : ℕ, c < 16 ∧ ¬
    (∃ p : ℕ, p < len30705 c ∧ ∃ q : ℕ, q < len30705 c ∧
      (assignOf b (lit30705 c p / 2) != (lit30705 c p % 2 == 1)) ≠
      (assignOf b (lit30705 c q / 2) != (lit30705 c q % 2 == 1))) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma wit_ok : ∀ c : ℕ, c < 16 → ∀ d : ℕ, d < 16 → d ≠ c →
    (∃ p : ℕ, p < len30705 d ∧ ∃ q : ℕ, q < len30705 d ∧
      (witA c (lit30705 d p / 2) != (lit30705 d p % 2 == 1)) ≠
      (witA c (lit30705 d q / 2) != (lit30705 d q % 2 == 1))) := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma lit_lt7 : ∀ c : ℕ, c < 16 → ∀ p : ℕ, p < len30705 c → lit30705 c p / 2 < 7 := by
  decide

end PEqualNP.Outside.L_lib_30705

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_30705 : (
  ∃ (Cl : List (List ℕ)),
    let m : ℕ := Cl.length
    let len : ℕ → ℕ := fun c => (Cl.getD c []).length
    let lit : ℕ → ℕ → ℕ := fun c p => (Cl.getD c []).getD p 0
    let nae : (ℕ → Bool) → ℕ → Prop := fun A c =>
      ∃ p : ℕ, p < len c ∧ ∃ q : ℕ, q < len c ∧
        (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
    (∀ c : ℕ, c < m → ((len c = 2 ∨ len c = 3) ∧
       (∀ p : ℕ, p < len c → (lit c p / 2 < 7 ∧ (∀ q : ℕ, q < p → lit c q / 2 ≠ lit c p / 2))))) ∧
    (¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < m → nae A c) ∧
    (∀ c : ℕ, c < m → ∃ A : ℕ → Bool, ∀ d : ℕ, d < m → d ≠ c → nae A d) ∧
    16 ≤ m
  ) := by
  refine ⟨PEqualNP.Outside.L_lib_30705.cl30705, ?_, ?_, ?_, ?_⟩
  · decide
  · intro h
    obtain ⟨A, hA⟩ := h
    obtain ⟨c, hc, hnot⟩ := PEqualNP.Outside.L_lib_30705.key30705 (fun i => A i)
    apply hnot
    obtain ⟨p, hp, q, hq, hneq⟩ := hA c hc
    have hp7 : PEqualNP.Outside.L_lib_30705.lit30705 c p / 2 < 7 :=
      PEqualNP.Outside.L_lib_30705.lit_lt7 c hc p hp
    have hq7 : PEqualNP.Outside.L_lib_30705.lit30705 c q / 2 < 7 :=
      PEqualNP.Outside.L_lib_30705.lit_lt7 c hc q hq
    refine ⟨p, hp, q, hq, ?_⟩
    have e1 : PEqualNP.Outside.L_lib_30705.assignOf (fun i => A i)
        (PEqualNP.Outside.L_lib_30705.lit30705 c p / 2)
        = A (PEqualNP.Outside.L_lib_30705.lit30705 c p / 2) := by
      simp only [PEqualNP.Outside.L_lib_30705.assignOf, dif_pos hp7]
    have e2 : PEqualNP.Outside.L_lib_30705.assignOf (fun i => A i)
        (PEqualNP.Outside.L_lib_30705.lit30705 c q / 2)
        = A (PEqualNP.Outside.L_lib_30705.lit30705 c q / 2) := by
      simp only [PEqualNP.Outside.L_lib_30705.assignOf, dif_pos hq7]
    rw [e1, e2]
    exact hneq
  · intro c hc
    exact ⟨PEqualNP.Outside.L_lib_30705.witA c,
      fun d hd hne => PEqualNP.Outside.L_lib_30705.wit_ok c hc d hd hne⟩
  · decide
