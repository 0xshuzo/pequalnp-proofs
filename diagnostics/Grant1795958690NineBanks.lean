import PEqualNP.Defs

namespace HeawoodPatch

-- Interior input order: original vertices 0, 1, 3, 7, 8.
abbrev S := Fin 32
abbrev C := Fin 16
def bit (w i : Nat) : Bool := w.testBit i
def exterior (a b c d e : Bool) : Nat :=
  (if a then 1024 else 0) ||| (if b then 8704 else 0) |||
  (if c then 6144 else 0) ||| (if d then 0 else 0) ||| (if e then 68 else 0)
def dirty (s : S) : Bool :=
  ((bit s 0 || bit s 1 || bit s 2) && bit s 3) || (bit s 0 && bit s 4)
def inputProfile (s : S) : Nat :=
  if dirty s then 16384 else exterior (bit s 0) (bit s 1) (bit s 2) (bit s 3) (bit s 4)
def codeProfile (w : C) : Nat :=
  if bit w 0 && bit w 2 then 16384 else
  exterior (bit w 0) (bit w 3) (bit w 1) false (bit w 2)
def left (s : S) : Bool := bit s 0 || ((bit s 1 || bit s 2) && bit s 3)
def right (s : S) : Bool := bit s 4 || (bit s 3 && left s)
def coord (b : Bool) (k : Nat) := if b then 2^k else 0
def encode (s : S) : C :=
  ⟨(coord (left s) 0 + coord (bit s 2) 1 + coord (right s) 2 + coord (bit s 1) 3) % 16,
   Nat.mod_lt _ (by decide)⟩

theorem control : ∀ s : S, codeProfile (encode s) = inputProfile s := by decide +kernel
theorem allCodes : ∀ w : C, ∃ s : S, encode s = w := by decide +kernel
theorem forced : ∀ (s : S) (w : C), codeProfile w = inputProfile s →
    bit w 0 = left s ∧ bit w 2 = right s ∧ (dirty s = false → encode s = w) := by decide +kernel

-- Any encoder into the canonical graph, including one that does not use all dirty
-- words, fills the complete face with the first bit false.
theorem cleanRange (enc : S → C) (h : ∀ s, codeProfile (enc s) = inputProfile s)
    (w : C) (zero : bit w 0 = false) : ∃ s : S, enc s = w := by
  obtain ⟨s,hs⟩ := allCodes w
  have hd : ∀ t : S, bit (encode t) 0 = false → dirty t = false := by decide +kernel
  have hz : bit (encode s) 0 = false := by rwa [hs]
  exact ⟨s,((forced s (enc s) (h s)).2.2 (hd s hz)).symm.trans hs⟩

-- The two expensive outputs have four common essential coordinates on the fifth
-- coordinate's zero face, and neither is the other's signed copy.
def switch (s : S) (i : Fin 4) : S := ⟨(s.val ^^^ (2^i.val)) % 32, Nat.mod_lt _ (by decide)⟩
theorem fullFour : ∀ i : Fin 4,
    (∃ s : S, bit s 4 = false ∧ left s ≠ left (switch s i)) ∧
    (∃ s : S, bit s 4 = false ∧ right s ≠ right (switch s i)) := by decide +kernel
theorem signedDistinct : ∀ b : Bool, ∃ s : S, bit s 4 = false ∧
    right s ≠ (if b then !(left s) else left s) := by decide +kernel

abbrev K := Fin 9
abbrev Y := Fin 512
def banks : Array Nat := #[0, 1, 8, 9, 2, 3, 10, 11, 0, 5, 13, 13, 7, 7, 15, 15, 4, 5, 12, 13, 6, 7, 14, 15, 4, 5, 13, 13, 7, 7, 15, 15, 0, 1, 8, 9, 2, 3, 10, 11, 0, 5, 5, 5, 7, 7, 7, 7, 4, 5, 12, 13, 6, 7, 14, 15, 4, 5, 5, 5, 7, 7, 7, 7, 0, 1, 8, 9, 2, 3, 10, 11, 0, 5, 13, 13, 5, 5, 13, 13, 4, 5, 12, 13, 6, 7, 14, 15, 4, 5, 13, 13, 5, 5, 13, 13, 0, 1, 8, 9, 2, 3, 10, 11, 0, 7, 13, 15, 7, 7, 15, 15, 4, 5, 12, 13, 6, 7, 14, 15, 4, 7, 13, 15, 7, 7, 15, 15, 0, 1, 8, 9, 2, 3, 10, 11, 0, 5, 15, 15, 7, 7, 15, 15, 4, 5, 12, 13, 6, 7, 14, 15, 4, 5, 15, 15, 7, 7, 15, 15, 0, 1, 8, 9, 2, 3, 10, 11, 0, 7, 15, 15, 7, 7, 15, 15, 4, 5, 12, 13, 6, 7, 14, 15, 4, 7, 15, 15, 7, 7, 15, 15, 0, 1, 8, 9, 2, 3, 10, 11, 0, 13, 13, 13, 7, 15, 15, 15, 4, 5, 12, 13, 6, 7, 14, 15, 4, 13, 13, 13, 7, 15, 15, 15, 0, 1, 8, 9, 2, 3, 10, 11, 0, 5, 13, 13, 15, 15, 15, 15, 4, 5, 12, 13, 6, 7, 14, 15, 4, 5, 13, 13, 15, 15, 15, 15, 0, 1, 8, 9, 2, 3, 10, 11, 0, 13, 13, 13, 15, 15, 15, 15, 4, 5, 12, 13, 6, 7, 14, 15, 4, 13, 13, 13, 15, 15, 15, 15]
def bank (k : K) (s : S) : C :=
  ⟨banks[32*k.val+s.val]!.mod 16, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
theorem bankProfile (k : K) : ∀ s : S, codeProfile (bank k s) = inputProfile s := by
  fin_cases k <;> decide +kernel
theorem bankOnto (k : K) : ∀ w : C, ∃ s : S, bank k s = w := by
  fin_cases k <;> decide +kernel
def board (x : Fin 14 → Bool) : Bool := (x 0 && x 7) || (x 0 && x 8) || (x 0 && x 10) || (x 1 && x 7) || (x 1 && x 9) || (x 1 && x 13) || (x 2 && x 8) || (x 2 && x 12) || (x 2 && x 13) || (x 3 && x 7) || (x 3 && x 11) || (x 3 && x 12) || (x 4 && x 10) || (x 4 && x 11) || (x 4 && x 13) || (x 5 && x 9) || (x 5 && x 10) || (x 5 && x 12) || (x 6 && x 8) || (x 6 && x 9) || (x 6 && x 11)
def actualInput (s : S) (y : Y) : Fin 14 → Bool := ![bit s 0, bit s 1, bit y 0, bit s 2, bit y 1, bit y 2, bit y 3, bit s 3, bit s 4, bit y 4, bit y 5, bit y 6, bit y 7, bit y 8]
def deletedInput (w : C) (y : Y) : Fin 14 → Bool := ![bit w 0, bit w 3, bit y 0, bit w 1, bit y 1, bit y 2, bit y 3, false, bit w 2, bit y 4, bit y 5, bit y 6, bit y 7, bit y 8]
def interpret (prof : Nat) (y : Y) : Bool := decide (prof = 16384) || (bit prof 2 && bit y 0) || (bit prof 4 && bit y 1) || (bit prof 5 && bit y 2) || (bit prof 6 && bit y 3) || (bit prof 9 && bit y 4) || (bit prof 10 && bit y 5) || (bit prof 11 && bit y 6) || (bit prof 12 && bit y 7) || (bit prof 13 && bit y 8) || (bit y 0 && bit y 7) || (bit y 0 && bit y 8) || (bit y 1 && bit y 5) || (bit y 1 && bit y 6) || (bit y 1 && bit y 8) || (bit y 2 && bit y 4) || (bit y 2 && bit y 5) || (bit y 2 && bit y 7) || (bit y 3 && bit y 4) || (bit y 3 && bit y 6)
theorem actualResponse (s : S) : ∀ y : Y,
    board (actualInput s y) = interpret (inputProfile s) y := by
  fin_cases s <;> decide +kernel
theorem deletedResponse (w : C) : ∀ y : Y,
    board (deletedInput w y) = interpret (codeProfile w) y := by
  fin_cases w <;> decide +kernel

-- Every cell of the exterior decoder is forced for each of the nine banks.
theorem fullDecoder (k : K) (dec : C → Y → Bool)
    (physical : ∀ (s : S) (y : Y), dec (bank k s) y = board (actualInput s y))
    (w : C) (y : Y) : dec w y = board (deletedInput w y) := by
  obtain ⟨s,rfl⟩ := bankOnto k w
  rw [physical, actualResponse, deletedResponse, bankProfile]
end HeawoodPatch
