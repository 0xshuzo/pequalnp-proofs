import PEqualNP.Defs
namespace CartLedger
def cup (cell : Nat → Nat) (ls : List Nat) := ls.foldr (fun x a => cell x ||| a) 0
def cap (cell : Nat → Nat) (all : Nat) (ls : List Nat) := ls.foldr (fun x a => cell x &&& a) all
def wide (w : Nat) := w ||| (w >>> 1)
theorem cupHit (cell : Nat → Nat) (ls : List Nat) (i : Nat) :
    (cup cell ls).testBit i=true ↔ ∃ x∈ls, (cell x).testBit i=true := by
  induction ls with
  | nil => simp [cup]
  | cons a as ih =>
    change ((cell a) ||| cup cell as).testBit i=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp
theorem capHit (cell : Nat → Nat) (all : Nat) (ls : List Nat) (j : Nat) (hj : all.testBit j=true)
    (h : ∀ x∈ls, (cell x).testBit j=true) : (cap cell all ls).testBit j=true := by
  induction ls with
  | nil => exact hj
  | cons a as ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    change ((cell a) &&& cap cell all as).testBit j=true
    simp [Nat.testBit_and,h₁,h₂]

def feasible (cell : Nat → Nat) (all roots : Nat) : List (List Nat) → Nat
  | [] => roots
  | xs :: rest =>
    (if cap cell all xs = 0 then wide (cup cell xs) else roots) &&& feasible cell all roots rest

theorem price {cell : Nat → Nat} {all roots f j : Nat} {ok : Nat → Prop}
    (deck : List (List Nat)) (hj : all.testBit j=true) (hf : roots.testBit f=true)
    (screen : ∀ xs∈deck, ∀ x∈xs, ok x)
    (cover : ∀ x, ok x → (cell x).testBit f=true ∨ (cell x).testBit (f+1)=true ∨
      (cell x).testBit j=true) : (feasible cell all roots deck).testBit f=true := by
  induction deck with
  | nil => exact hf
  | cons xs rest ih =>
    have tail := ih (fun ys hy => screen ys (List.mem_cons_of_mem _ hy))
    have localHit : (if cap cell all xs = 0 then wide (cup cell xs) else roots).testBit f=true := by
      split
      next hz =>
        by_contra root
        have last : ∀ x∈xs, (cell x).testBit j=true := by
          intro x hx
          rcases cover x (screen xs (by simp) x hx) with e|e|e
          · have bad := (cupHit cell xs f).mpr ⟨x,hx,e⟩
            exact False.elim (root (by simp [wide,Nat.testBit_or,bad]))
          · have bad := (cupHit cell xs (f+1)).mpr ⟨x,hx,e⟩
            have also : (cup cell xs).testBit (1+f)=true := by simpa only [Nat.add_comm 1 f] using bad
            exact False.elim (root (by simp [wide,Nat.testBit_or,Nat.testBit_shiftRight,bad,also]))
          · exact e
        have bad := capHit cell all xs j hj last
        simp [hz] at bad
      next => exact hf
    change Nat.testBit ((if cap cell all xs = 0 then wide (cup cell xs) else roots) &&& feasible cell all roots rest) f=true
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨localHit,tail⟩
end CartLedger
