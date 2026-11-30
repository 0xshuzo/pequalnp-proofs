import Mathlib
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
namespace FourCnf
abbrev G := Fin 512
abbrev W := Fin 64
def L (s : W) (v : Fin 3) : Bool := s.val.testBit v.val
def R (s : W) (v : Fin 3) : Bool := s.val.testBit (3 + v.val)
def E (g : G) (i j : Fin 3) : Bool := g.val.testBit (3*i.val + j.val)
def ok (g : G) : Bool := decide
 ((∀ i, E g i i = true) ∧
 (∀ i j k m, i ≠ j → k ≠ m → E g i k = true → E g j k = true →
    E g i m = true → E g j m = false))
def free (g : G) (s : W) : Bool := decide
 (∀ i j, L s i = true → R s j = true → E g i j = false)
def blocks (s t : W) : Bool := decide
 (∃ i, (L s i = true ∨ L t i = true) ∧ (R s i = true ∨ R t i = true))
def book (g : G) : Array W :=
  match g.val with
  | 273 => #[7, 14, 21, 28, 35]
  | 275 => #[7, 14, 28, 35, 42]
  | 277 => #[7, 14, 21, 28, 42]
  | 279 => #[7, 14, 28, 42, 56]
  | 281 => #[7, 21, 28, 35, 49]
  | 285 => #[7, 21, 28, 34, 56]
  | 305 => #[7, 14, 21, 28, 49]
  | 307 => #[7, 14, 28, 33, 56]
  | 309 => #[7, 14, 21, 28, 56]
  | 313 => #[7, 21, 28, 49, 56]
  | 337 => #[7, 21, 35, 42, 49]
  | 339 => #[7, 20, 35, 42, 56]
  | 345 => #[7, 21, 35, 49, 56]
  | 369 => #[7, 10, 21, 49, 56]
  | 371 => #[7, 10, 20, 33, 56]
  | 401 => #[7, 14, 35, 42, 49]
  | 403 => #[7, 14, 35, 42, 56]
  | 405 => #[7, 14, 17, 42, 56]
  | 409 => #[7, 12, 35, 49, 56]
  | 413 => #[7, 12, 17, 34, 56]
  | 465 => #[7, 35, 42, 49, 56]
  | _ => #[]
def row (g : G) (i : Fin 5) : W := (book g)[i.val]?.getD 0
def checkRow (g : G) : Bool := decide
 ((∀ i, free g (row g i) = true) ∧
 (∀ i j, i ≠ j → blocks (row g i) (row g j) = true))
theorem book_ok : ∀ g : G, ok g = true → checkRow g = true := by decide +kernel

theorem price (g : G) (hg : ok g = true) (k : ℕ)
    (al ar : Fin k → Fin 3 → Bool)
    (matched : ∀ t i, al t i = true ∨ ar t i = true)
    (safe : ∀ s, free g s = true → ∃ t, (∀ i, L s i = true → al t i = false) ∧
      (∀ i, R s i = true → ar t i = false)) : 5 ≤ k := by
  have data := of_decide_eq_true (book_ok g hg : decide _ = true)
  choose t hL hR using fun i => safe (row g i) (data.1 i)
  have inj : Function.Injective t := by
    intro a b e
    by_contra ne
    obtain ⟨i, hl, hr⟩ := of_decide_eq_true (data.2 a b ne : decide _ = true)
    rcases matched (t a) i with h | h
    · rcases hl with hl | hl
      · exact Bool.noConfusion ((hL a i hl).symm.trans h)
      · rw [e] at h
        exact Bool.noConfusion ((hL b i hl).symm.trans h)
    · rcases hr with hr | hr
      · exact Bool.noConfusion ((hR a i hr).symm.trans h)
      · rw [e] at h
        exact Bool.noConfusion ((hR b i hr).symm.trans h)
  simpa using Fintype.card_le_of_injective _ inj
end FourCnf
