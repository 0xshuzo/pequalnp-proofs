import PEqualNP.Defs

namespace OmissionPrice9737

variable {V : Type} {n : Nat}
def prior (raw : V → Prop) (w : Fin n → V) (i : Fin n) (a : V) :=
  raw a ∨ ∃ j : Fin n, j.val < i.val ∧ w j = a

theorem mustPay (op : Bool → V → V → V) (raw valid : V → Prop) (w : Fin n → V)
    (paidValid : ∀ i, valid (w i))
    (trace : ∀ i, ∃ t a b, prior raw w i a ∧ prior raw w i b ∧ op t a b = w i)
    (avoid wanted : V) (reach : V → Prop) (start : ∀ a, raw a → reach a)
    (step : ∀ t a b, valid (op t a b) → op t a b ≠ avoid →
      reach a → reach b → reach (op t a b))
    (need : raw wanted ∨ ∃ i, w i = wanted) (miss : ¬ reach wanted) :
    ∃ i, w i = avoid := by
  classical
  by_contra no
  have seen (m : Nat) : ∀ i : Fin n, i.val = m → reach (w i) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i eq
      obtain ⟨t,a,b,ha,hb,calc'⟩ := trace i
      have get (v : V) (hv : prior raw w i v) : reach v := by
        rcases hv with h | ⟨j,lt,rfl⟩
        · exact start v h
        · exact ih j.val (by omega) j rfl
      have hneq : w i ≠ avoid := fun bad => no ⟨i,bad⟩
      have out := step t a b (calc'.symm ▸ paidValid i) (calc'.symm ▸ hneq) (get a ha) (get b hb)
      exact calc' ▸ out
  rcases need with h | ⟨i,rfl⟩
  · exact miss (start _ h)
  · exact miss (seen i.val i rfl)

theorem countTwo [DecidableEq V] (w : Fin n → V) (bills : Finset V) (x y : V)
    (distinct : x ≠ y) (newX : x ∉ bills) (newY : y ∉ bills)
    (pay : ∀ a ∈ bills, ∃ i, w i = a) (hx : ∃ i, w i = x) (hy : ∃ i, w i = y) :
    bills.card + 2 ≤ n := by
  classical
  let used := Finset.univ.image w
  have mem (a : V) (h : ∃ i, w i = a) : a ∈ used := by
    obtain ⟨i,hi⟩ := h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
  have bound : insert x (insert y bills) ⊆ used := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h | ha
    · exact h.symm ▸ mem x hx
    rcases Finset.mem_insert.mp ha with h | ha
    · exact h.symm ▸ mem y hy
    · exact mem a (pay a ha)
  have ax : x ∉ insert y bills := by simpa only [Finset.mem_insert,not_or] using And.intro distinct newX
  have h := Finset.card_le_card bound
  have hu : used.card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using (Finset.card_image_le (s := Finset.univ) (f := w))
  rw [Finset.card_insert_of_notMem ax,Finset.card_insert_of_notMem newY] at h
  omega

end OmissionPrice9737
