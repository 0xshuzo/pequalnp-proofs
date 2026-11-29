import PEqualNP.Defs

namespace Median9737
variable {P L : Type}
def Linear (E : P → L → Prop) := ∀ {r s l m}, E r l → E r m → E s l → E s m → r = s ∨ l = m

/-- A raw pivot t and a true singleton q on one side of a safe median.
A and B below record only false dyads; A discards the raw q's own dyads. -/
theorem grid (E A B : P → L → Prop) (t : L) (q : P)
    (linear : Linear E) (base : E q t)
    (wA : ∀ {r l}, A r l → r ≠ q ∧ ¬ E r l ∧ E r t)
    (wB : ∀ {x m}, B x m → ¬ E x m ∧ E x t ∧ E q m)
    (cross : ∀ {r l x m}, A r l → B x m → E r m ∨ E x l)
    (ap : ∃ r l, A r l) (bp : ∃ x m, B x m) :
    ∃ x, x ≠ q ∧ E x t ∧ (∀ y m, B y m → y = x ∧ m ≠ t ∧ E q m) ∧
      (∀ r l, A r l → r ≠ x ∧ l ≠ t ∧ E x l) := by
  obtain ⟨r,l,ha⟩ := ap
  obtain ⟨x,m,hb⟩ := bp
  have link : ∀ {a i y j}, A a i → B y j → E y i := by
    intro a i y j ahi byj
    obtain ⟨aq,_,at'⟩ := wA ahi
    obtain ⟨nyj,yt,qj⟩ := wB byj
    rcases cross ahi byj with aj | yi
    · rcases linear at' aj base qj with h | h
      · exact (aq h).elim
      · exact (nyj (h ▸ yt)).elim
    · exact yi
  obtain ⟨nxm,xt,qm⟩ := wB hb
  refine ⟨x, (by intro h; subst x; exact nxm qm), xt, ?_, ?_⟩
  · intro y j hy
    obtain ⟨nyj,yt,qj⟩ := wB hy
    refine ⟨?_, (by intro h; subst j; exact nyj yt), qj⟩
    rcases linear yt (link ha hy) xt (link ha hb) with eq | eq
    · exact eq
    · exact ((wA ha).2.1 (eq ▸ (wA ha).2.2)).elim
  · intro a i h
    have xi := link h hb
    refine ⟨?_, ?_, xi⟩
    · intro ax
      subst a
      exact (wA h).2.1 xi
    · intro it'
      subst i
      exact (wA h).2.1 (wA h).2.2
end Median9737
