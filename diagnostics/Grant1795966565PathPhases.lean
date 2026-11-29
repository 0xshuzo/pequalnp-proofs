import PEqualNP.Defs

namespace PathPhases9822

def flip (e x : Bool) : Bool := Bool.xor e x
def path (a u v c : Bool) : Bool := (a && c) || (c && v) || (u && v)
def tag (e : Bool → Bool) (a u c : Bool) : Bool := flip (e c) (if c then a else u)
def output (e : Bool → Bool) (h v c : Bool) : Bool :=
  if c then (flip (e c) h || v) else (flip (e c) h && v)

private theorem decode (q : Bool → Bool) (e i t : Bool)
    (lo : q e = false) (hi : q i = true) : t = flip e (q t) := by
  cases e <;> cases i <;> cases t <;> simp_all [flip]

private theorem unflip (e b : Bool) : flip e (flip e b) = b := by
  cases e <;> cases b <;> rfl

theorem phases (p g : Bool → Bool → Bool → Bool)
    (rep : ∀ a u v c, g (p a u c) v c = path a u v c) :
    ∃ e : Bool → Bool, (∀ a u c, p a u c = tag e a u c) ∧
      (∀ h v c, g h v c = output e h v c) := by
  let e := fun c => p false false c
  have probe (a u c : Bool) : g (p a u c) (!c) c = (if c then a else u) := by
    rw [rep]
    cases c <;> cases a <;> cases u <;> rfl
  have first (a u c : Bool) : p a u c = tag e a u c := by
    have lo : g (e c) (!c) c = false := by
      simpa [e] using probe false false c
    have hi : g (p true true c) (!c) c = true := by
      simpa using probe true true c
    have k := decode (fun b => g b (!c) c) (e c) (p true true c) (p a u c) lo hi
    change p a u c = flip (e c) (if c then a else u)
    rw [← probe a u c]
    exact k
  refine ⟨e, first, ?_⟩
  intro h v c
  let b := flip (e c) h
  have key : p b b c = h := by
    rw [first]
    simpa [tag, b] using unflip (e c) h
  have k := rep b b v c
  rw [key] at k
  rw [k]
  change path b b v c = (if c then (b || v) else (b && v))
  cases c <;> cases b <;> cases v <;> rfl

def freeFace (f : Bool → Bool → Bool → Bool) : Prop :=
  (∀ t : Bool, ∃ a b x y : Bool, f t a b ≠ f t x y) ∧
  (∀ t : Bool, ∃ a b x y : Bool, f a t b ≠ f x t y) ∧
  (∀ t : Bool, ∃ a b x y : Bool, f a b t ≠ f x y t)

theorem phaseTable (p q : Bool) :
    freeFace (tag (fun c => if c then q else p)) ∧
    freeFace (output (fun c => if c then q else p)) := by
  unfold freeFace
  cases p <;> cases q <;> decide

end PathPhases9822
