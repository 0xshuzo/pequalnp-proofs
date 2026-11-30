import PEqualNP.Defs

namespace Grant1796047130.OrderedLinks
inductive Expr
  | atom (i : Nat)
  | join (x y : Expr)

def rep : Expr → Nat
  | .atom i => i
  | .join x y => min (rep x) (rep y)

def occurs (a : Nat) : Expr → Prop
  | .atom i => a = i
  | .join x y => occurs a x ∨ occurs a y

def links (E : Nat → Nat → Prop) (k : Nat) : Expr → Prop
  | .atom _ => True
  | .join x y => links E k x ∧ links E k y ∧
      (rep x ≤ k → rep y ≤ k → E (rep x) (rep y))

theorem lower {a : Nat} (t : Expr) (h : occurs a t) : rep t ≤ a := by
  induction t with
  | atom i => change a = i at h; subst a; exact Nat.le_refl _
  | join x y hx hy =>
    rcases h with u|v
    · exact (min_le_left _ _).trans (hx u)
    · exact (min_le_right _ _).trans (hy v)

theorem connects {E : Nat → Nat → Prop} (equ : Equivalence E) (k a : Nat)
    (t : Expr) (ok : links E k t) (live : occurs a t) (under : a ≤ k) :
    E a (rep t) := by
  induction t with
  | atom i =>
    change a = i at live
    subst a
    exact equ.refl _
  | join x y ix iy =>
    obtain ⟨lx,ly,bridge⟩ := ok
    change E a (min (rep x) (rep y))
    rcases live with hx|hy
    · have cx := ix lx hx
      by_cases ord : rep x ≤ rep y
      · simpa only [min_eq_left ord] using cx
      · have oy : rep y ≤ rep x := le_of_not_ge ord
        have ax := (lower x hx).trans under
        rw [min_eq_right oy]
        exact equ.trans cx (bridge ax (oy.trans ax))
    · have cy := iy ly hy
      by_cases ord : rep y ≤ rep x
      · simpa only [min_eq_right ord] using cy
      · have ox : rep x ≤ rep y := le_of_not_ge ord
        have ay := (lower y hy).trans under
        rw [min_eq_left ox]
        exact equ.trans cy (equ.symm (bridge (ox.trans ay) ay))

end Grant1796047130.OrderedLinks
