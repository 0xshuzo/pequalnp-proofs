import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9743.CutPaths
inductive Shape (V : Type) where
  | leaf (v : V)
  | gate (a b : Shape V)
  deriving Repr
variable {V : Type}

def Shape.allLeaves (P : V → Prop) : Shape V → Prop
  | .leaf v => P v
  | .gate a b => a.allLeaves P ∧ b.allLeaves P

inductive Painted (V : Type) where
  | leaf (v : V)
  | gate (isOr : Bool) (a b : Painted V)

def Painted.shape : Painted V → Shape V
  | .leaf v => .leaf v
  | .gate _ a b => .gate a.shape b.shape

def Painted.eval (x : V → Bool) : Painted V → Bool
  | .leaf v => x v
  | .gate k a b => if k then a.eval x || b.eval x else a.eval x && b.eval x

theorem all_equal (t : Painted V) (x : V → Bool) (v : Bool)
    (h : t.shape.allLeaves (fun p => x p = v)) : t.eval x = v := by
  induction t with
  | leaf p => exact h
  | gate k a b ia ib =>
    have ha : a.eval x = v := ia h.1
    have hb : b.eval x = v := ib h.2
    cases k <;> cases v <;> simp_all [Painted.eval]

def good (x y : V → Bool) : Shape V → Prop
  | .leaf v => x v = true ∧ y v = false
  | .gate a b =>
    (good x y a ∧ ¬ b.allLeaves (fun p => x p = false ∧ y p = true)) ∨
    (good x y b ∧ ¬ a.allLeaves (fun p => x p = false ∧ y p = true))

theorem all_imp {P Q : V → Prop} (s : Shape V) (h : ∀v, P v → Q v) :
    s.allLeaves P → s.allLeaves Q := by
  induction s with
  | leaf v => exact h v
  | gate a b ha hb => exact fun w => ⟨ha w.1, hb w.2⟩

theorem ray (t : Painted V) (x y : V → Bool) (hx : t.eval x = true) (hy : t.eval y = false) :
    good x y t.shape := by
  induction t with
  | leaf p => exact ⟨hx,hy⟩
  | gate k a b ia ib =>
    have avoid (t : Painted V) (h : t.eval x = true ∨ t.eval y = false) :
        ¬ t.shape.allLeaves (fun p => x p = false ∧ y p = true) := by
      intro bad
      have ex := all_equal t x false (all_imp (P := fun p => x p = false ∧ y p = true) t.shape (fun _ hp => hp.1) bad)
      have ey := all_equal t y true (all_imp (P := fun p => x p = false ∧ y p = true) t.shape (fun _ hp => hp.2) bad)
      rcases h with h|h <;> simp_all
    cases k with
    | false =>
      have ax : a.eval x = true := by
        cases aa : a.eval x <;> cases bb : b.eval x <;> simp_all [Painted.eval]
      have bx : b.eval x = true := by
        cases aa : a.eval x <;> cases bb : b.eval x <;> simp_all [Painted.eval]
      cases ay : a.eval y with
      | false => exact Or.inl ⟨ia ax ay, avoid b (Or.inl bx)⟩
      | true =>
        have byy : b.eval y = false := by simpa [Painted.eval, ay] using hy
        exact Or.inr ⟨ib bx byy, avoid a (Or.inl ax)⟩
    | true =>
      have ay : a.eval y = false := by
        cases aa : a.eval y <;> cases bb : b.eval y <;> simp_all [Painted.eval]
      have byy : b.eval y = false := by
        cases aa : a.eval y <;> cases bb : b.eval y <;> simp_all [Painted.eval]
      cases ax : a.eval x with
      | true => exact Or.inl ⟨ia ax ay, avoid b (Or.inr byy)⟩
      | false =>
        have bx : b.eval x = true := by simpa [Painted.eval, ax] using hx
        exact Or.inr ⟨ib bx byy, avoid a (Or.inr ay)⟩

inductive Repairs (allowed : V → Prop) : Shape V → Shape V → Prop where
  | keep (s) : Repairs allowed s s
  | replace (s) {h : V} (ok : allowed h) : Repairs allowed s (.leaf h)
  | branch {a b c d} : Repairs allowed a c → Repairs allowed b d →
      Repairs allowed (.gate a b) (.gate c d)

theorem repairsAll {allowed P : V → Prop} (h : ∀ i, allowed i → P i)
    {s t : Shape V} (r : Repairs allowed s t) :
    s.allLeaves P → t.allLeaves P := by
  induction r with
  | keep s => exact id
  | replace s ok => exact fun _ => h _ ok
  | branch rl rr il ir => exact fun w => ⟨il w.1,ir w.2⟩

theorem repairsPath {allowed : V → Prop} (x y : V → Bool)
    (wrong : ∀ i, allowed i → x i = false ∧ y i = true)
    {s t : Shape V} (r : Repairs allowed s t) :
    good x y t → good x y s := by
  induction r with
  | keep s => exact id
  | replace s ok =>
    intro w
    have hx := (wrong _ ok).1
    have bad : false = true := hx.symm.trans w.1
    contradiction
  | branch rl rr il ir =>
    intro w
    rcases w with ⟨path,other⟩|⟨path,other⟩
    · exact Or.inl ⟨il path,fun h => other (repairsAll wrong rr h)⟩
    · exact Or.inr ⟨ir path,fun h => other (repairsAll wrong rl h)⟩

/-- Any number of replacements from the same signal bank still needs a
separating path when every signal in the bank reverses this response pair. -/
theorem broadcastBarrier {allowed : V → Prop} (x y : V → Bool)
    (wrong : ∀ i, allowed i → x i = false ∧ y i = true)
    {s : Shape V} (blocked : ¬good x y s) (c : Painted V)
    (r : Repairs allowed s c.shape) :
    ¬(c.eval x = true ∧ c.eval y = false) := by
  rintro ⟨hx,hy⟩
  exact blocked (repairsPath x y wrong r (ray c x y hx hy))

end PEqualNP.Outside.L_meta_9743.CutPaths
