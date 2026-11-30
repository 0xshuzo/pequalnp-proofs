import PEqualNP.Defs
namespace RestoreDecoder
private theorem bitAt (l r p p0 p1 t : Bool)
    (mo : l = true → r = true)
    (z : (if p0 then r else l) = false)
    (o : (if p1 then r else l) = true)
    (v : (if p then r else l) = t) : p = t := by
  revert l r p p0 p1 t
  decide

-- With one port for the missing pair, a monotone decoder fixes its polarity on every fiber.
theorem decodedArm {H : Bool → Bool → Bool → Bool → Bool}
    {D : Bool → Bool → Bool → Bool}
    (mon : ∀ c d, D false c d = true → D true c d = true)
    (hd : ∀ a b c d, D (H a b c d) c d = (a || b)) :
    ∀ a b c d, H a b c d = (a || b) := by
  intro a b c d
  have eval (p : Bool) : (if p then D true c d else D false c d) = D p c d := by cases p <;> rfl
  exact bitAt _ _ _ (H false false c d) (H true false c d) _ (mon c d)
    ((eval _).trans (hd false false c d)) ((eval _).trans (hd true false c d))
    ((eval _).trans (hd a b c d))

-- Omitting one raw peripheral port on each arm would transmit two independent bits in one.
theorem no_cross (H : Bool → Bool → Bool) (A B : Bool → Bool) :
    ¬ (∀ p q, A (H p q) = p ∧ B (H p q) = q) := by
  intro h
  let f : Bool × Bool → Bool := fun x => H x.1 x.2
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    change H a b = H c d at he
    exact Prod.ext ((h a b).1.symm.trans ((congrArg A he).trans (h c d).1))
      ((h a b).2.symm.trans ((congrArg B he).trans (h c d).2))
  have small := Fintype.card_le_of_injective f inj
  change 4 ≤ 2 at small
  omega
end RestoreDecoder
