import PEqualNP.Defs

namespace SignedBoundary9737
abbrev Signal (X : Type) := X → Bool
def Improves {X : Type} (target : Signal X) (a b : Signal X) : Prop :=
  (∀ x, target x = true → a x = true → b x = true) ∧
  (∀ x, target x = false → b x = true → a x = true)

theorem refl {X : Type} (t a : Signal X) : Improves t a a :=
  ⟨fun _ _ => id,fun _ _ => id⟩
theorem trans {X : Type} {t a b c : Signal X} (ab : Improves t a b) (bc : Improves t b c) :
    Improves t a c := ⟨fun x hx ha => bc.1 x hx (ab.1 x hx ha),
                        fun x hx hc => ab.2 x hx (bc.2 x hx hc)⟩

def gate (op a b : Bool) := if op then a || b else a && b
theorem gate_mono (op a b c d : Bool)
    (ac : a = true → c = true) (bd : b = true → d = true)
    (yes : gate op a b = true) : gate op c d = true := by
  cases op <;> cases a <;> cases b <;> cases c <;> cases d <;> simp_all [gate]
theorem combine {X : Type} {t a b c d : Signal X} (op : Bool)
    (ac : Improves t a c) (bd : Improves t b d) :
    Improves t (fun x => gate op (a x) (b x)) (fun x => gate op (c x) (d x)) :=
  ⟨fun x hx => gate_mono _ _ _ _ _ (ac.1 x hx) (bd.1 x hx),
   fun x hx => gate_mono _ _ _ _ _ (ac.2 x hx) (bd.2 x hx)⟩

theorem result {X : Type} {t a : Signal X} (h : Improves t t a) : a = t := by
  funext x
  cases e : t x with
  | true => exact h.1 x e e
  | false =>
    cases z : a x with
    | false => rfl
    | true => have bad := h.2 x e z; simp [e] at bad
end SignedBoundary9737
