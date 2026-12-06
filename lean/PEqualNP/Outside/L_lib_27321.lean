import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27321

def K27 (_x14 : ℕ) (_x22 : ℕ) (_x5 : ℕ) (_x4 : ℕ) (_x26 : ℕ) (_x21 : ℕ) (_x6 : ℕ) (_x9 : ℕ) (_x13 : ℕ) (_x25 : ℕ) (_x10 : ℕ) (_x15 : ℕ) (_x1 : ℕ) (_x3 : ℕ) (x17 : ℕ) (_x0 : ℕ) (_x12 : ℕ) (_x27 : ℕ) (_x11 : ℕ) (_x7 : ℕ) (_x16 : ℕ) (_x8 : ℕ) (_x20 : ℕ) (x18 : ℕ) (_x2 : ℕ) (x19 : ℕ) (_x23 : ℕ) : Prop := ∃ x24, x24 < 3 ∧ x17 ≠ x24 ∧ x18 ≠ x24 ∧ x19 ≠ x24 ∧ True

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) (x18 : ℕ) (x2 : ℕ) (x19 : ℕ) (x23 : ℕ) : Decidable (K27 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2 x19 x23) :=
  inferInstanceAs (Decidable (∃ x24, x24 < 3 ∧ x17 ≠ x24 ∧ x18 ≠ x24 ∧ x19 ≠ x24 ∧ True))

def K26 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) (x18 : ℕ) (x2 : ℕ) (x19 : ℕ) : Prop := ∃ x23, x23 < 3 ∧ x5 ≠ x23 ∧ x17 ≠ x23 ∧ x19 ≠ x23 ∧ K27 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2 x19 x23

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) (x18 : ℕ) (x2 : ℕ) (x19 : ℕ) : Decidable (K26 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2 x19) :=
  inferInstanceAs (Decidable (∃ x23, x23 < 3 ∧ x5 ≠ x23 ∧ x17 ≠ x23 ∧ x19 ≠ x23 ∧ K27 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2 x19 x23))

def K25 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) (x18 : ℕ) (x2 : ℕ) : Prop := ∃ x19, x19 < 3 ∧ x7 ≠ x19 ∧ x14 ≠ x19 ∧ K26 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2 x19

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) (x18 : ℕ) (x2 : ℕ) : Decidable (K25 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2) :=
  inferInstanceAs (Decidable (∃ x19, x19 < 3 ∧ x7 ≠ x19 ∧ x14 ≠ x19 ∧ K26 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2 x19))

def K24 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) (x18 : ℕ) : Prop := ∃ x2, x2 < 3 ∧ x2 ≠ x8 ∧ x2 ≠ x17 ∧ x2 ≠ x18 ∧ K25 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) (x18 : ℕ) : Decidable (K24 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18) :=
  inferInstanceAs (Decidable (∃ x2, x2 < 3 ∧ x2 ≠ x8 ∧ x2 ≠ x17 ∧ x2 ≠ x18 ∧ K25 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18 x2))

def K23 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) : Prop := ∃ x18, x18 < 3 ∧ x7 ≠ x18 ∧ x16 ≠ x18 ∧ K24 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) (x20 : ℕ) : Decidable (K23 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20) :=
  inferInstanceAs (Decidable (∃ x18, x18 < 3 ∧ x7 ≠ x18 ∧ x16 ≠ x18 ∧ K24 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20 x18))

def K22 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) : Prop := ∃ x20, x20 < 3 ∧ x8 ≠ x20 ∧ x17 ≠ x20 ∧ x20 ≠ x21 ∧ K23 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) (x8 : ℕ) : Decidable (K22 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8) :=
  inferInstanceAs (Decidable (∃ x20, x20 < 3 ∧ x8 ≠ x20 ∧ x17 ≠ x20 ∧ x20 ≠ x21 ∧ K23 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8 x20))

def K21 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) : Prop := ∃ x8, x8 < 3 ∧ x8 ≠ x16 ∧ x8 ≠ x26 ∧ K22 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) (x16 : ℕ) : Decidable (K21 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16) :=
  inferInstanceAs (Decidable (∃ x8, x8 < 3 ∧ x8 ≠ x16 ∧ x8 ≠ x26 ∧ K22 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16 x8))

def K20 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) : Prop := ∃ x16, x16 < 3 ∧ x4 ≠ x16 ∧ x11 ≠ x16 ∧ K21 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) (x7 : ℕ) : Decidable (K20 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7) :=
  inferInstanceAs (Decidable (∃ x16, x16 < 3 ∧ x4 ≠ x16 ∧ x11 ≠ x16 ∧ K21 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7 x16))

def K19 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) : Prop := ∃ x7, x7 < 3 ∧ x7 ≠ x11 ∧ x7 ≠ x22 ∧ K20 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) (x11 : ℕ) : Decidable (K19 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11) :=
  inferInstanceAs (Decidable (∃ x7, x7 < 3 ∧ x7 ≠ x11 ∧ x7 ≠ x22 ∧ K20 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11 x7))

def K18 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) : Prop := ∃ x11, x11 < 3 ∧ x1 ≠ x11 ∧ x11 ≠ x12 ∧ K19 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) (x27 : ℕ) : Decidable (K18 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27) :=
  inferInstanceAs (Decidable (∃ x11, x11 < 3 ∧ x1 ≠ x11 ∧ x11 ≠ x12 ∧ K19 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27 x11))

def K17 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) : Prop := ∃ x27, x27 < 3 ∧ x5 ≠ x27 ∧ x12 ≠ x27 ∧ x17 ≠ x27 ∧ K18 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) (x12 : ℕ) : Decidable (K17 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12) :=
  inferInstanceAs (Decidable (∃ x27, x27 < 3 ∧ x5 ≠ x27 ∧ x12 ≠ x27 ∧ x17 ≠ x27 ∧ K18 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12 x27))

def K16 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) : Prop := ∃ x12, x12 < 3 ∧ x0 ≠ x12 ∧ x4 ≠ x12 ∧ K17 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) (x0 : ℕ) : Decidable (K16 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0) :=
  inferInstanceAs (Decidable (∃ x12, x12 < 3 ∧ x0 ≠ x12 ∧ x4 ≠ x12 ∧ K17 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0 x12))

def K15 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) : Prop := ∃ x0, x0 < 3 ∧ x0 ≠ x1 ∧ x0 ≠ x17 ∧ K16 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) (x17 : ℕ) : Decidable (K15 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17) :=
  inferInstanceAs (Decidable (∃ x0, x0 < 3 ∧ x0 ≠ x1 ∧ x0 ≠ x17 ∧ K16 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17 x0))

def K14 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) : Prop := ∃ x17, x17 < 3 ∧ x3 ≠ x17 ∧ K15 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) (x3 : ℕ) : Decidable (K14 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3) :=
  inferInstanceAs (Decidable (∃ x17, x17 < 3 ∧ x3 ≠ x17 ∧ K15 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3 x17))

def K13 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) : Prop := ∃ x3, x3 < 3 ∧ x1 ≠ x3 ∧ x3 ≠ x21 ∧ K14 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) (x1 : ℕ) : Decidable (K13 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1) :=
  inferInstanceAs (Decidable (∃ x3, x3 < 3 ∧ x1 ≠ x3 ∧ x3 ≠ x21 ∧ K14 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1 x3))

def K12 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) : Prop := ∃ x1, x1 < 3 ∧ x1 ≠ x15 ∧ K13 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) (x15 : ℕ) : Decidable (K12 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15) :=
  inferInstanceAs (Decidable (∃ x1, x1 < 3 ∧ x1 ≠ x15 ∧ K13 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15 x1))

def K11 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) : Prop := ∃ x15, x15 < 3 ∧ x6 ≠ x15 ∧ x10 ≠ x15 ∧ K12 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) (x10 : ℕ) : Decidable (K11 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10) :=
  inferInstanceAs (Decidable (∃ x15, x15 < 3 ∧ x6 ≠ x15 ∧ x10 ≠ x15 ∧ K12 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10 x15))

def K10 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) : Prop := ∃ x10, x10 < 3 ∧ x10 ≠ x13 ∧ x10 ≠ x25 ∧ K11 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) (x25 : ℕ) : Decidable (K10 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25) :=
  inferInstanceAs (Decidable (∃ x10, x10 < 3 ∧ x10 ≠ x13 ∧ x10 ≠ x25 ∧ K11 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25 x10))

def K9 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) : Prop := ∃ x25, x25 < 3 ∧ x9 ≠ x25 ∧ x22 ≠ x25 ∧ K10 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) (x13 : ℕ) : Decidable (K9 x14 x22 x5 x4 x26 x21 x6 x9 x13) :=
  inferInstanceAs (Decidable (∃ x25, x25 < 3 ∧ x9 ≠ x25 ∧ x22 ≠ x25 ∧ K10 x14 x22 x5 x4 x26 x21 x6 x9 x13 x25))

def K8 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) : Prop := ∃ x13, x13 < 3 ∧ x6 ≠ x13 ∧ x9 ≠ x13 ∧ K9 x14 x22 x5 x4 x26 x21 x6 x9 x13

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) (x9 : ℕ) : Decidable (K8 x14 x22 x5 x4 x26 x21 x6 x9) :=
  inferInstanceAs (Decidable (∃ x13, x13 < 3 ∧ x6 ≠ x13 ∧ x9 ≠ x13 ∧ K9 x14 x22 x5 x4 x26 x21 x6 x9 x13))

def K7 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) : Prop := ∃ x9, x9 < 3 ∧ x6 ≠ x9 ∧ x9 ≠ x22 ∧ K8 x14 x22 x5 x4 x26 x21 x6 x9

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) (x6 : ℕ) : Decidable (K7 x14 x22 x5 x4 x26 x21 x6) :=
  inferInstanceAs (Decidable (∃ x9, x9 < 3 ∧ x6 ≠ x9 ∧ x9 ≠ x22 ∧ K8 x14 x22 x5 x4 x26 x21 x6 x9))

def K6 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) : Prop := ∃ x6, x6 < 3 ∧ x6 ≠ x22 ∧ K7 x14 x22 x5 x4 x26 x21 x6

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) (x21 : ℕ) : Decidable (K6 x14 x22 x5 x4 x26 x21) :=
  inferInstanceAs (Decidable (∃ x6, x6 < 3 ∧ x6 ≠ x22 ∧ K7 x14 x22 x5 x4 x26 x21 x6))

def K5 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) : Prop := ∃ x21, x21 < 3 ∧ x21 ≠ x22 ∧ x21 ≠ x26 ∧ K6 x14 x22 x5 x4 x26 x21

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) (x26 : ℕ) : Decidable (K5 x14 x22 x5 x4 x26) :=
  inferInstanceAs (Decidable (∃ x21, x21 < 3 ∧ x21 ≠ x22 ∧ x21 ≠ x26 ∧ K6 x14 x22 x5 x4 x26 x21))

def K4 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) : Prop := ∃ x26, x26 < 3 ∧ x4 ≠ x26 ∧ x14 ≠ x26 ∧ K5 x14 x22 x5 x4 x26

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) (x4 : ℕ) : Decidable (K4 x14 x22 x5 x4) :=
  inferInstanceAs (Decidable (∃ x26, x26 < 3 ∧ x4 ≠ x26 ∧ x14 ≠ x26 ∧ K5 x14 x22 x5 x4 x26))

def K3 (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) : Prop := ∃ x4, x4 < 3 ∧ x4 ≠ x5 ∧ K4 x14 x22 x5 x4

instance (x14 : ℕ) (x22 : ℕ) (x5 : ℕ) : Decidable (K3 x14 x22 x5) :=
  inferInstanceAs (Decidable (∃ x4, x4 < 3 ∧ x4 ≠ x5 ∧ K4 x14 x22 x5 x4))

def K2 (x14 : ℕ) (x22 : ℕ) : Prop := ∃ x5, x5 < 3 ∧ x5 ≠ x14 ∧ K3 x14 x22 x5

instance (x14 : ℕ) (x22 : ℕ) : Decidable (K2 x14 x22) :=
  inferInstanceAs (Decidable (∃ x5, x5 < 3 ∧ x5 ≠ x14 ∧ K3 x14 x22 x5))

def K1 (x14 : ℕ) : Prop := ∃ x22, x22 < 3 ∧ x14 ≠ x22 ∧ K2 x14 x22

instance (x14 : ℕ) : Decidable (K1 x14) :=
  inferInstanceAs (Decidable (∃ x22, x22 < 3 ∧ x14 ≠ x22 ∧ K2 x14 x22))

def K0  : Prop := ∃ x14, x14 < 3 ∧ K1 x14

instance  : Decidable (K0 ) :=
  inferInstanceAs (Decidable (∃ x14, x14 < 3 ∧ K1 x14))

set_option maxHeartbeats 0 in
theorem key : ¬ K0 := by
  decide +kernel

end PEqualNP.Outside.L_lib_27321

theorem PEqualNP.Outside.L_lib_27321 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 12), (0, 17), (1, 3), (1, 11), (1, 15), (2, 8), (2, 17), (2, 18), (3, 17), (3, 21), (4, 5), (4, 12), (4, 16), (4, 26), (5, 14), (5, 23), (5, 27), (6, 9), (6, 13), (6, 15), (6, 22), (7, 11), (7, 18), (7, 19), (7, 22), (8, 16), (8, 20), (8, 26), (9, 13), (9, 22), (9, 25), (10, 13), (10, 15), (10, 25), (11, 12), (11, 16), (12, 27), (14, 19), (14, 22), (14, 26), (16, 18), (17, 20), (17, 23), (17, 24), (17, 27), (18, 24), (19, 23), (19, 24), (20, 21), (21, 22), (21, 26), (22, 25)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE hc
  subst hE
  obtain ⟨col, h⟩ := hc
  apply PEqualNP.Outside.L_lib_27321.key
  unfold PEqualNP.Outside.L_lib_27321.K0
  refine ⟨(col 14).val, (col 14).isLt, ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K1
  refine ⟨(col 22).val, (col 22).isLt, fun hh => h (14, 22) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K2
  refine ⟨(col 5).val, (col 5).isLt, fun hh => h (5, 14) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K3
  refine ⟨(col 4).val, (col 4).isLt, fun hh => h (4, 5) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K4
  refine ⟨(col 26).val, (col 26).isLt, fun hh => h (4, 26) (by simp) (Fin.ext hh), fun hh => h (14, 26) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K5
  refine ⟨(col 21).val, (col 21).isLt, fun hh => h (21, 22) (by simp) (Fin.ext hh), fun hh => h (21, 26) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K6
  refine ⟨(col 6).val, (col 6).isLt, fun hh => h (6, 22) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K7
  refine ⟨(col 9).val, (col 9).isLt, fun hh => h (6, 9) (by simp) (Fin.ext hh), fun hh => h (9, 22) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K8
  refine ⟨(col 13).val, (col 13).isLt, fun hh => h (6, 13) (by simp) (Fin.ext hh), fun hh => h (9, 13) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K9
  refine ⟨(col 25).val, (col 25).isLt, fun hh => h (9, 25) (by simp) (Fin.ext hh), fun hh => h (22, 25) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K10
  refine ⟨(col 10).val, (col 10).isLt, fun hh => h (10, 13) (by simp) (Fin.ext hh), fun hh => h (10, 25) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K11
  refine ⟨(col 15).val, (col 15).isLt, fun hh => h (6, 15) (by simp) (Fin.ext hh), fun hh => h (10, 15) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K12
  refine ⟨(col 1).val, (col 1).isLt, fun hh => h (1, 15) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K13
  refine ⟨(col 3).val, (col 3).isLt, fun hh => h (1, 3) (by simp) (Fin.ext hh), fun hh => h (3, 21) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K14
  refine ⟨(col 17).val, (col 17).isLt, fun hh => h (3, 17) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K15
  refine ⟨(col 0).val, (col 0).isLt, fun hh => h (0, 1) (by simp) (Fin.ext hh), fun hh => h (0, 17) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K16
  refine ⟨(col 12).val, (col 12).isLt, fun hh => h (0, 12) (by simp) (Fin.ext hh), fun hh => h (4, 12) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K17
  refine ⟨(col 27).val, (col 27).isLt, fun hh => h (5, 27) (by simp) (Fin.ext hh), fun hh => h (12, 27) (by simp) (Fin.ext hh), fun hh => h (17, 27) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K18
  refine ⟨(col 11).val, (col 11).isLt, fun hh => h (1, 11) (by simp) (Fin.ext hh), fun hh => h (11, 12) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K19
  refine ⟨(col 7).val, (col 7).isLt, fun hh => h (7, 11) (by simp) (Fin.ext hh), fun hh => h (7, 22) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K20
  refine ⟨(col 16).val, (col 16).isLt, fun hh => h (4, 16) (by simp) (Fin.ext hh), fun hh => h (11, 16) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K21
  refine ⟨(col 8).val, (col 8).isLt, fun hh => h (8, 16) (by simp) (Fin.ext hh), fun hh => h (8, 26) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K22
  refine ⟨(col 20).val, (col 20).isLt, fun hh => h (8, 20) (by simp) (Fin.ext hh), fun hh => h (17, 20) (by simp) (Fin.ext hh), fun hh => h (20, 21) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K23
  refine ⟨(col 18).val, (col 18).isLt, fun hh => h (7, 18) (by simp) (Fin.ext hh), fun hh => h (16, 18) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K24
  refine ⟨(col 2).val, (col 2).isLt, fun hh => h (2, 8) (by simp) (Fin.ext hh), fun hh => h (2, 17) (by simp) (Fin.ext hh), fun hh => h (2, 18) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K25
  refine ⟨(col 19).val, (col 19).isLt, fun hh => h (7, 19) (by simp) (Fin.ext hh), fun hh => h (14, 19) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K26
  refine ⟨(col 23).val, (col 23).isLt, fun hh => h (5, 23) (by simp) (Fin.ext hh), fun hh => h (17, 23) (by simp) (Fin.ext hh), fun hh => h (19, 23) (by simp) (Fin.ext hh), ?_⟩
  unfold PEqualNP.Outside.L_lib_27321.K27
  refine ⟨(col 24).val, (col 24).isLt, fun hh => h (17, 24) (by simp) (Fin.ext hh), fun hh => h (18, 24) (by simp) (Fin.ext hh), fun hh => h (19, 24) (by simp) (Fin.ext hh), trivial⟩
