import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33669.Padding

variable {V D : Type} [DecidableEq V]

def leftover (p : V → V) := {x : V // p x = x}

def extend (p : V → V) (b : leftover p ≃ D) : V ⊕ D → V ⊕ D
  | .inl x => if h : p x = x then .inr (b ⟨x,h⟩) else .inl (p x)
  | .inr d => .inl (b.symm d).1

theorem extendInv {p : V → V} (inv : Function.Involutive p) (b : leftover p ≃ D) :
    Function.Involutive (extend p b) := by
  rintro (x | d)
  · by_cases h : p x = x
    · simp [extend,h]
      exact congrArg (fun z : leftover p => z.val) (b.symm_apply_apply ⟨x,h⟩)
    · have hh : p (p x) ≠ p x := fun eq => h (inv.injective eq)
      simp [extend,h,hh,Ne.symm h,inv x]
  · simp only [extend]
    rw [dif_pos (b.symm d).property]
    exact congrArg Sum.inr (b.apply_symm_apply d)

def augmented (A : V → V → Prop) : V ⊕ D → V ⊕ D → Prop
  | .inl x,.inl y => x ≠ y ∧ A x y
  | .inr _,.inr _ => False
  | _,_ => True

theorem extendLegal {p : V → V} (A : V → V → Prop)
    (h : ∀ x, p x ≠ x → A x (p x)) (b : leftover p ≃ D) :
    ∀ u, augmented A u (extend p b u) := by
  rintro (x | d)
  · by_cases eq : p x = x
    · simp [extend,eq,augmented]
    · simpa [extend,eq,augmented] using And.intro (Ne.symm eq) (h x eq)
  · trivial

def project (q : V ⊕ D → V ⊕ D) (x : V) : V :=
  match q (.inl x) with
  | .inl y => y
  | .inr _ => x

theorem roundTrip (p : V → V) (b : leftover p ≃ D) : project (extend p b) = p := by
  funext x
  by_cases h : p x = x <;> simp [project,extend,h]

theorem projectInv {q : V ⊕ D → V ⊕ D} (inv : Function.Involutive q) :
    Function.Involutive (project q) := by
  intro x
  cases eq : q (.inl x) with
  | inl y =>
    have back : q (.inl y) = .inl x := eq ▸ inv (.inl x)
    simp [project,eq,back]
  | inr d => simp [project,eq]

theorem projectLegal {q : V ⊕ D → V ⊕ D} {A : V → V → Prop}
    (h : ∀ u, augmented A u (q u)) : ∀ x, project q x ≠ x → A x (project q x) := by
  intro x hx
  have hh := h (.inl x)
  cases eq : q (.inl x) with
  | inl y =>
    rw [eq] at hh
    simpa [project,eq] using hh.2
  | inr d => exact False.elim (hx (by simp [project,eq]))

theorem fix_iff {q : V ⊕ D → V ⊕ D} {A : V → V → Prop}
    (h : ∀ u, augmented A u (q u)) (x : V) :
    project q x = x ↔ ∃ d, q (.inl x) = .inr d := by
  have hh := h (.inl x)
  cases eq : q (.inl x) with
  | inl y =>
    rw [eq] at hh
    simp [project,eq,Ne.symm hh.1]
  | inr d => simp [project,eq]

end PEqualNP.Outside.L_meta_33669.Padding
