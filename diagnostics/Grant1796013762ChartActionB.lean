import PEqualNP.Defs
namespace ChartAction
def plant (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i::l => (if f i then 2^i else 0) ^^^ plant f l

theorem plant_bit (f : Nat → Bool) (l : List Nat) (nd : l.Nodup) (j : Nat) :
    (plant f l).testBit j = (decide (j∈l) && f j) := by
  induction l with
  | nil => simp [plant]
  | cons a l ih =>
    have n := List.nodup_cons.mp nd
    rw [plant,Nat.testBit_xor,ih n.2]
    by_cases eq : a=j
    · subst j; cases e : f a <;> simp [e,Nat.testBit_two_pow,n.1]
    · cases e : f a <;> simp [e,Nat.testBit_two_pow,eq,Ne.symm eq]

def allCoords := List.range 12
def pull (p : Nat → Nat) (m : Nat) :=
  ((List.range 12).map (fun i => if m.testBit i then 2^(p i) else 0)).foldr (· ^^^ ·) 0
def move (p : Nat → Nat) (x : Nat) := plant (fun i => x.testBit (p i)) allCoords
theorem coordinate (p : Nat → Nat) (x i : Nat) (hi : i<12) :
    (move p x).testBit i = x.testBit (p i) := by
  rw [move,plant_bit _ _ (List.nodup_range)]
  simp [allCoords,hi]

theorem full_mask (m : Nat) (hm : m<4096) : plant m.testBit allCoords=m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [plant_bit _ _ (List.nodup_range)]
  by_cases h : j<12
  · simp [allCoords,h]
  · have high : 4096 ≤ 2^j := by
      change 2^12 ≤ 2^j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simp [allCoords,h,Nat.testBit_lt_two_pow (lt_of_lt_of_le hm high)]

theorem transpose (par : Nat → Nat → Bool) (zero : ∀ x, par x 0=false)
    (lin : ∀ x m n, par x (m ^^^ n)=(par x m ^^ par x n))
    (unit : ∀ x i, i<12 → par x (2^i)=x.testBit i) (p : Nat → Nat)
    (pvalid : ∀ i, i<12 → p i<12) (x m : Nat) (hm : m<4096) :
    par (move p x) m = par x (pull p m) := by
  have assemble (l : List Nat) (hs : ∀ i∈l,i<12) :
      par (move p x) (plant m.testBit l) =
        par x ((l.map (fun i => if m.testBit i then 2^(p i) else 0)).foldr (· ^^^ ·) 0) := by
    induction l with
    | nil => simp [plant,zero]
    | cons a l ih =>
      have ha := hs a (by simp)
      have tail := ih (fun i hi => hs i (by simp [hi]))
      cases e : m.testBit a <;> simp [plant,e,lin,unit _ _ ha,unit _ _ (pvalid _ ha),zero,
        coordinate _ _ _ ha,tail]
  have eq := assemble allCoords (by simp [allCoords])
  rw [full_mask m hm] at eq
  exact eq

/-- Changing coordinates transports both proper labels and their immutable owner. -/
structure Pair {X I : Type} (fault priv : X → I → Prop) (f a b : X → Bool)
    (sa sb : Bool) (owner : I → Nat) : Prop where
  cover : ∀ x, ∃ i, fault x i ∧
    ((owner i=0 ∧ ∀ y, priv y i → f x=f y) ∨
     (owner i=1 ∧ a x=sa ∧ ∀ y, priv y i → a y=sa) ∨
     (owner i=2 ∧ b x=sb ∧ ∀ y, priv y i → b y=sb))
theorem transport {X I : Type} {fault priv : X → I → Prop} {f a b : X → Bool}
    {sa sb : Bool} {owner : I → Nat} (H : Pair fault priv f a b sa sb owner)
    (w : X → X) (p : I ≃ I)
    (acts : ∀ x i, fault (w x) i → fault x (p i))
    (pullPrivate : ∀ y i, priv y (p i) → priv (w y) i) :
    Pair fault priv (f ∘ w) (a ∘ w) (b ∘ w) sa sb (owner ∘ p.symm) := by
  constructor
  intro x
  obtain ⟨i,fx,h⟩ := H.cover (w x)
  refine ⟨p i,acts x i fx,?_⟩
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rcases h with ⟨z,s⟩ | ⟨z,v,s⟩ | ⟨z,v,s⟩
  · exact Or.inl ⟨z,fun y hy => s _ (pullPrivate y i hy)⟩
  · exact Or.inr (Or.inl ⟨z,v,fun y hy => s _ (pullPrivate y i hy)⟩)
  · exact Or.inr (Or.inr ⟨z,v,fun y hy => s _ (pullPrivate y i hy)⟩)
end ChartAction
