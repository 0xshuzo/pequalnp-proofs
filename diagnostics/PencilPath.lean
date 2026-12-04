import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9838.PencilPath

def val (x : Fin 16) : Bool :=
  let b := x.val.testBit
  (b 0 && b 1) || (b 1 && b 2) || (b 2 && b 3)

def lhs (s x : Fin 16) : Nat := x.val &&& s.val
def rhs (s x : Fin 16) : Nat := x.val &&& (15 - s.val)
def op (k a b : Bool) : Bool := if k then a && b else a || b

def chart (i : Fin 16) (k : Bool) : Fin 16 × Fin 16 × Fin 16 :=
  if k then (![(0,0,0),(6,3,2),(12,3,1),(6,3,2),(3,6,2),(3,12,9),(3,6,2),(12,3,4),(3,12,4),(3,12,5),(12,3,9),(6,3,2),(3,6,2),(3,12,1),(3,6,2),(0,0,0)] : Fin 16 → Fin 16 × Fin 16 × Fin 16) i
  else (![(0,0,0),(1,2,3),(2,1,3),(2,4,6),(4,2,6),(1,2,3),(2,1,3),(4,8,12),(8,4,12),(1,2,3),(2,1,3),(2,4,6),(4,2,6),(1,2,3),(2,1,3),(0,0,0)] : Fin 16 → Fin 16 × Fin 16 × Fin 16) i

theorem checked : ∀ (s : Fin 16), 0 < s.val → s.val < 15 → ∀ k : Bool,
    let t := chart s k
    val t.1 = k ∧ val t.2.1 = k ∧ val t.2.2 = !k ∧
      lhs s t.2.2 = lhs s t.1 ∧ rhs s t.2.2 = rhs s t.2.1 := by decide

theorem rectangle : ∀ k a b c d : Bool,
    op k a b = k → op k c d = k → op k a d = k := by decide

/-- No AND or OR of arbitrary functions on two disjoint, nonempty parts of the
four raw inputs computes the remaining path. -/
theorem no_split (s : Fin 16) (lo : 0 < s.val) (hi : s.val < 15)
    (k : Bool) (g h : Nat → Bool) :
    ¬ ∀ x, val x = op k (g (lhs s x)) (h (rhs s x)) := by
  intro eqv
  obtain ⟨hx,hy,hz,l,r⟩ := checked s lo hi k
  rw [eqv] at hx hy hz
  rw [l,r,rectangle k _ _ _ _ hx hy] at hz
  cases k <;> contradiction

end PEqualNP.Outside.L_meta_9838.PencilPath
