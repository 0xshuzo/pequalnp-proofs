import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9750_aux.Mixed

variable {X Y : Type}
def Below (a b : Y → Bool) := ∀ y, a y = true → b y = true
def Nested (h : X → Y → Bool) := ∀ x z, Below (h x) (h z) ∨ Below (h z) (h x)

theorem const_row (b : Bool) (f : Y → Bool) :
    Below (fun _ => b) f ∨ Below f (fun _ => b) := by
  cases b with
  | false => left; intro y h; contradiction
  | true => right; intro y _; rfl

theorem mask_left {h : X → Y → Bool} (hn : Nested h) (use : X → Bool) (c : Bool) :
    Nested (fun x y => if use x then h x y else c) := by
  intro x z
  cases a : use x <;> cases b : use z
  · left; intro y; simp [a,b]
  · simpa [a,b] using const_row c (h z)
  · simpa [a,b] using (const_row c (h x)).symm
  · simpa [a,b] using hn x z

theorem mask_right {h : X → Y → Bool} (hn : Nested h) (use : Y → Bool) (c : Bool) :
    Nested (fun x y => if use y then h x y else c) := by
  have preserve (a b : Y → Bool) (ab : Below a b) :
      Below (fun y => if use y then a y else c) (fun y => if use y then b y else c) := by
    intro y
    cases t : use y with
    | false => simp [t]
    | true => simpa [t] using ab y
  intro x z
  exact (hn x z).imp (preserve _ _) (preserve _ _)

/-- The current mixed signal may be gated by an arbitrary pure signal on either shore. -/
inductive Trunk : (X → Y → Bool) → Prop
  | left (p : X → Bool) : Trunk (fun x _ => p x)
  | right (p : Y → Bool) : Trunk (fun _ y => p y)
  | leftStep {h} (old : Trunk h) (use : X → Bool) (c : Bool) :
      Trunk (fun x y => if use x then h x y else c)
  | rightStep {h} (old : Trunk h) (use : Y → Bool) (c : Bool) :
      Trunk (fun x y => if use y then h x y else c)

theorem trunk_nested {h : X → Y → Bool} (t : Trunk h) : Nested h := by
  induction t with
  | left p =>
    intro x z
    exact const_row (p x) (fun _ => p z)
  | right p => intro x z; left; intro y h; exact h
  | leftStep _ use c ih => exact mask_left ih use c
  | rightStep _ use c ih => exact mask_right ih use c

theorem no_square {h : X → Y → Bool} (hn : Nested h) (x z : X) (s t : Y)
    (xs : h x s = true) (zs : h z s = false) (xt : h x t = false) (zt : h z t = true) :
    False := by
  rcases hn x z with a|b
  · have eq := a s xs; rw [zs] at eq; contradiction
  · have eq := b t zt; rw [xt] at eq; contradiction

theorem square_of_not_nested {h : X → Y → Bool} (no : ¬Nested h) :
    ∃ x z s t, h x s = true ∧ h z s = false ∧ h x t = false ∧ h z t = true := by
  classical
  by_contra deny
  apply no
  intro x z
  by_cases fwd : Below (h x) (h z)
  · exact Or.inl fwd
  · right
    have missing : ∃ s, h x s = true ∧ h z s = false := by
      by_contra ns
      apply fwd
      intro s xs
      cases zs : h z s with
      | true => rfl
      | false => exact False.elim (ns ⟨s,xs,zs⟩)
    obtain ⟨s,xs,zs⟩ := missing
    intro t zt
    cases xt : h x t with
    | true => rfl
    | false => exact False.elim (deny ⟨x,z,s,t,xs,zs,xt,zt⟩)

end PEqualNP.Outside.L_meta_9750_aux.Mixed
