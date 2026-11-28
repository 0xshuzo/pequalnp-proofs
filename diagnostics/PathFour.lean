import PEqualNP.Defs
namespace PEqualNP.Outside.PathFour9838
abbrev K := Fin 7
def target (w : Nat) : Bool :=
  (w.testBit 0 && w.testBit 2) || (w.testBit 0 && w.testBit 3) || (w.testBit 1 && w.testBit 3)
def side : K → Nat := ![14,3,5,7,9,11,13]
def a : K → Nat := ![2,0,4,4,0,8,4]
def b : K → Nat := ![12,3,1,6,1,3,13]
def c : K → Nat := ![14,2,5,7,8,11,12]
def ab : K → Nat := ![1,4,8,8,4,4,0]
def ac : K → Nat := ![0,8,0,0,2,0,2]
def bc : K → Nat := ![0,4,0,0,2,0,0]

theorem test : ∀ k : K,
    target (a k ||| ab k) ≠ target (b k ||| ab k) ∧
    target (a k ||| ac k) ≠ target (c k ||| ac k) ∧
    target (b k ||| bc k) ≠ target (c k ||| bc k) ∧
    ((a k ||| b k ||| c k) &&& (15 ^^^ side k))=0 ∧
    ((ab k ||| ac k ||| bc k) &&& side k)=0 := by decide +kernel

theorem three (p q r : Bool) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : False := by
  cases p <;> cases q <;> cases r <;> contradiction

/-- Every unordered nontrivial root partition of the four variables occurs
as side k versus its complement.  On the selected side three valuations
already have pairwise different residual functions on the opposite side. -/
theorem noRoot (k : K) (u v : Nat → Bool) (g : Bool → Bool → Bool)
    (sim : ∀ x ∈ [a k,b k,c k], ∀ y ∈ [ab k,ac k,bc k],
      target (x ||| y)=g (u x) (v y)) : False := by
  obtain ⟨h1,h2,h3,_,_⟩ := test k
  apply three (u (a k)) (u (b k)) (u (c k))
  · intro eq
    exact h1 (by rw [sim (a k) (by simp) (ab k) (by simp),sim (b k) (by simp) (ab k) (by simp),eq])
  · intro eq
    exact h2 (by rw [sim (a k) (by simp) (ac k) (by simp),sim (c k) (by simp) (ac k) (by simp),eq])
  · intro eq
    exact h3 (by rw [sim (b k) (by simp) (bc k) (by simp),sim (c k) (by simp) (bc k) (by simp),eq])
end PEqualNP.Outside.PathFour9838
