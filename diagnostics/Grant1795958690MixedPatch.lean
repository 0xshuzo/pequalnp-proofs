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
end HeawoodPatch
