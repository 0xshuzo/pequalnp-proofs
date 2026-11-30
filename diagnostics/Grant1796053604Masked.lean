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

-- A missing residual bit and one missing arm member require at least three messages.
theorem residualAndArm (H0 H1 HW : Bool) (emptyPress armPress : Bool → Bool)
    (e0 : emptyPress H0 = false) (e1 : emptyPress H1 = false) (ew : emptyPress HW = true)
    (a0 : armPress H0 = false) (a1 : armPress H1 = true) : False := by
  cases H0 <;> cases H1 <;> cases HW <;> simp_all

def target (w u v a b c d : Bool) := w || (u && v) || (u && (a || b)) || (v && (c || d))
def suffix (w u v hint c d : Bool) := w || ((u && hint) || (v && (u || (c || d))))

-- The donated wire may take either value when w already makes the output true.
theorem positiveMasked (w u v a b c d hint : Bool)
    (right : w = false → hint = (a || b)) : suffix w u v hint c d = target w u v a b c d := by
  revert w u v a b c d hint
  decide

-- An arbitrary outside parameter is permitted: a full w=0 chart where each arm value occurs
-- pins the sole monotone decoder to identity, uniformly on every other w=0 assignment.
theorem allFibers {X : Type} (A W H : X → Bool) (C D : X → Bool)
    (get : Bool → Bool → Bool → Bool)
    (mon : ∀ c d, get false c d = true → get true c d = true)
    (zeros : ∀ c d, ∃ x, W x = false ∧ C x = c ∧ D x = d ∧ A x = false)
    (ones : ∀ c d, ∃ x, W x = false ∧ C x = c ∧ D x = d ∧ A x = true)
    (ok : ∀ x, W x = false → get (H x) (C x) (D x) = A x) :
    ∀ x, W x = false → H x = A x := by
  intro x wx
  obtain ⟨z,wz,cz,dz,az⟩ := zeros (C x) (D x)
  obtain ⟨o,wo,co',do',ao⟩ := ones (C x) (D x)
  have ez := ok z wz
  have eo := ok o wo
  rw [cz,dz,az] at ez
  rw [co',do',ao] at eo
  have ev (p : Bool) : (if p then get true (C x) (D x) else get false (C x) (D x)) =
      get p (C x) (D x) := by cases p <;> rfl
  exact bitAt _ _ _ (H z) (H o) _ (mon (C x) (D x))
    ((ev _).trans ez) ((ev _).trans eo) ((ev _).trans (ok x wx))
end RestoreDecoder
