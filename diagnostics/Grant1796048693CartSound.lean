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
theorem tariff {cell : Nat → Nat} {all f i j : Nat} (ls : List Nat)
    (hj : all.testBit j=true) (paid : cap cell all ls=0)
    (cover : ∀ x,(cell x).testBit f=true ∨ (cell x).testBit (f+1)=true ∨
      (cell x).testBit i=true ∨ (cell x).testBit j=true) :
    (wide (cup cell ls)).testBit f=true ∨ (cup cell ls).testBit i=true := by
  by_cases root : (wide (cup cell ls)).testBit f=true
  · exact Or.inl root
  right
  by_contra missed
  have last : ∀ x∈ls, (cell x).testBit j=true := by
    intro x hx
    rcases cover x with e|e|e|e
    · have bad := (cupHit cell ls f).mpr ⟨x,hx,e⟩
      exact False.elim (root (by simp [wide,Nat.testBit_or,bad]))
    · have bad := (cupHit cell ls (f+1)).mpr ⟨x,hx,e⟩
      have also : (cup cell ls).testBit (1+f)=true := by simpa only [Nat.add_comm 1 f] using bad
      exact False.elim (root (by simp [wide,Nat.testBit_or,Nat.testBit_shiftRight,bad,also]))
    · have bad := (cupHit cell ls i).mpr ⟨x,hx,e⟩
      exact False.elim (missed bad)
    · exact e
  have bad := capHit cell all ls j hj last
  simp [paid] at bad
inductive Tree where
  | done
  | branch (boards : List Nat) (l r : Tree)
def audit (cell : Nat → Nat) (all : Nat) (leaf : Nat → Nat → Bool) : Tree → Nat → Nat → Bool
  | .done, roots, signed => leaf roots signed
  | .branch ls l r, roots, signed =>
    let w := cup cell ls
    let yes := roots &&& wide w
    (cap cell all ls == 0) && audit cell all leaf l yes signed &&
      audit cell all leaf r (roots ^^^ yes) (signed &&& w)
theorem verified {cell : Nat → Nat} {all f i j : Nat} {leaf : Nat → Nat → Bool}
    {K : Nat → Nat → Prop} (finish : ∀ a b, leaf a b=true → a.testBit f=true →
      b.testBit i=true → K f i) (hj : all.testBit j=true)
    (cover : ∀ x,(cell x).testBit f=true ∨ (cell x).testBit (f+1)=true ∨
      (cell x).testBit i=true ∨ (cell x).testBit j=true) (tree : Tree) :
    ∀ a b, audit cell all leaf tree a b=true → a.testBit f=true → b.testBit i=true → K f i := by
  induction tree with
  | done => exact finish
  | branch ls l r ihl ihr =>
    intro a b ok ra sb
    simp only [audit,Bool.and_eq_true,beq_iff_eq] at ok
    by_cases h : (wide (cup cell ls)).testBit f=true
    · apply ihl _ _ ok.1.2 _ sb
      simp [Nat.testBit_and,ra,h]
    · have h₂ := (tariff ls hj ok.1.1 cover).resolve_left h
      apply ihr _ _ ok.2
      · simp [Nat.testBit_xor,Nat.testBit_and,ra,h]
      · simp [Nat.testBit_and,sb,h₂]
end CartLedger
