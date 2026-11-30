import PEqualNP.Defs

namespace Grant1796022446.LastParent
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
def hit (x m : Nat) : Bool := (x &&& m) != 0
def bit (i : Fin 7) : Nat := 2^i.val
def output (s : Bool) (i : Nat) : Nat :=
  (if s then [10, 40, 69, 98, 49, 88, 22] else [10,66,69,49,88,44,22]).getD i 0
def target (s : Bool) (i : Fin 5) := output s (i.val + 2)
def known (s : Bool) (k : Fin 14) : Nat :=
  if k.val < 7 then 2^k.val else output s (k.val - 7)
def probe (i : Fin 9) : Nat := [0,127,1,2,4,8,16,32,64].getD i.val 0

theorem forced : ∀ (s : Bool) (i : Fin 5) (k : Fin 14) (c b : Bool),
    known s k ≠ target s i →
    (∀ z : Fin 9, hit (probe z) (known s k) = c →
      hit (probe z) (target s i) = b) →
    k.val < 7 ∧ c = true ∧ b = true ∧ hit (2^k.val) (target s i) = true := by
  decide +kernel

theorem exclusive : ∀ (s : Bool) (i j : Fin 5) (a b : Fin 7), i ≠ j →
    hit (bit a) (target s i) = true → hit (bit b) (target s j) = true →
    ∃ k : Fin 7, k ≠ a ∧ k ≠ b ∧
      hit (bit k) (target s i) = true ∧ hit (bit k) (target s j) = false := by
  decide +kernel

/-- Three distinct output pairs cannot each be a function of a common bit. -/
theorem three (u v : Bool → Bool) (p q r : Bool)
    (p₀ : u p = false) (p₁ : v p = false)
    (q₀ : u q = true)  (q₁ : v q = false)
    (r₀ : u r = false) (r₁ : v r = true) : False := by
  cases p <;> cases q <;> cases r <;> simp_all

end Grant1796022446.LastParent
