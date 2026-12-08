import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6718

abbrev Point := Fin 6 → Bool
abbrev Cube := Fin 6 → Fin 3
abbrev Hits (c : Cube) (x : Point) := ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

def bits (n : Nat) : Point := fun i => n.testBit i.val
def selected : Fin 15 → Nat := ![3, 10, 15, 21, 25, 30, 37, 41, 46, 49, 50, 52, 56, 59, 61]
def witness : Fin 15 → Fin 15 → Nat := ![
  ![0, 11, 11, 1, 1, 6, 1, 1, 6, 1, 18, 0, 0, 11, 1],
  ![11, 0, 11, 0, 9, 26, 0, 9, 42, 0, 18, 0, 26, 11, 9],
  ![11, 11, 0, 29, 9, 31, 39, 9, 47, 1, 6, 6, 9, 11, 29],
  ![1, 0, 29, 0, 29, 22, 53, 1, 6, 53, 16, 53, 16, 29, 29],
  ![1, 9, 9, 29, 0, 26, 1, 9, 9, 57, 16, 16, 57, 57, 29],
  ![6, 26, 31, 22, 26, 0, 6, 9, 62, 16, 18, 22, 26, 26, 29],
  ![1, 0, 39, 53, 1, 6, 0, 33, 39, 33, 32, 53, 32, 33, 53],
  ![1, 9, 9, 1, 9, 9, 33, 0, 42, 33, 32, 32, 57, 57, 57],
  ![6, 42, 47, 6, 9, 62, 39, 42, 0, 32, 42, 44, 42, 42, 44],
  ![1, 0, 1, 53, 57, 16, 33, 33, 32, 0, 48, 48, 48, 51, 53],
  ![18, 18, 6, 16, 16, 18, 32, 32, 42, 48, 0, 48, 48, 51, 48],
  ![0, 0, 6, 53, 16, 22, 53, 32, 44, 48, 48, 0, 48, 48, 53],
  ![0, 26, 9, 16, 57, 26, 32, 57, 42, 48, 48, 48, 0, 57, 57],
  ![11, 11, 11, 29, 57, 26, 33, 57, 42, 51, 51, 48, 57, 0, 57],
  ![1, 9, 29, 29, 29, 29, 53, 57, 44, 53, 48, 53, 57, 57, 0]]
def onBoard (x : Point) : Bool :=
  Nat.testBit ((1538979260 : Nat) + (689335156 : Nat) * 4294967296)
    (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)

theorem allSelected : ∀ i, onBoard (bits (selected i)) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem separates : ∀ i j : Fin 15, i ≠ j →
    onBoard (bits (witness i j)) = false ∧
    ∀ a : Fin 6, bits (witness i j) a = bits (selected i) a ∨ bits (witness i j) a = bits (selected j) a := by
  decide +kernel

def tickets (c : Cube) : Finset (Fin 15) :=
  Finset.univ.filter (fun j => Hits c (bits (selected j)))

theorem oneTicket (c : Cube) (safe : ∀ x, Hits c x → onBoard x = true) :
    (tickets c).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra ne
  obtain ⟨off,split⟩ := separates i j ne
  have ci : Hits c (bits (selected i)) := (Finset.mem_filter.mp hi).2
  have cj : Hits c (bits (selected j)) := (Finset.mem_filter.mp hj).2
  have hit : Hits c (bits (witness i j)) := by
    intro a
    rcases split a with e | e
    · rw [e]
      exact ci a
    · rw [e]
      exact cj a
  have bad := safe _ hit
  rw [off] at bad
  contradiction

end PEqualNP.Outside.L_lib_6718

open PEqualNP.Outside.L_lib_6718

theorem PEqualNP.Outside.L_lib_6718 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1538979260 : Nat) + (689335156 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨cover, size, describes⟩
  have safe (c : Cube) (hc : c ∈ cover) : ∀ x, Hits c x → onBoard x = true := by
    intro x hx
    exact (describes x).mpr ⟨c, hc, hx⟩
  have included : (Finset.univ : Finset (Fin 15)) ⊆ cover.biUnion tickets := by
    intro j _
    obtain ⟨c,hc,hj⟩ := (describes (bits (selected j))).mp (allSelected j)
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have total : 15 ≤ cover.card := calc
    15 = (Finset.univ : Finset (Fin 15)).card := by decide
    _ ≤ (cover.biUnion tickets).card := Finset.card_le_card included
    _ ≤ ∑ c ∈ cover, (tickets c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ cover, 1 := Finset.sum_le_sum fun c hc => oneTicket c (safe c hc)
    _ = cover.card := by simp
  omega
