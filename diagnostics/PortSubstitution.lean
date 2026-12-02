import Mathlib
import PEqualNP.Defs

namespace CrownRewrite17394
variable {A : Type} [DecidableEq A]
def put (on : Bool) (base extra : Finset A) := if on then base ∪ extra else base
def fire (l r : A) (out state : Finset A) := if l ∈ state ∧ r ∈ state then state ∪ out else state
def agree (l r : A) (s t : Finset A) := ∀ a, a ≠ l → a ≠ r → (a ∈ s ↔ a ∈ t)

theorem locked (l r : A) (state out : Finset A) : fire l r out (state ∪ out) = state ∪ out := by
  unfold fire
  split <;> simp

theorem jump (l r : A) (out residual : Finset A) (on : Bool) :
    agree l r (fire l r out (put on residual {l,r})) (fire l r out (put on residual out)) := by
  cases on with
  | false => simp [put,agree]
  | true =>
    simp only [put,if_true,locked]
    have hl : l ∈ residual ∪ {l,r} := by simp
    have hr : r ∈ residual ∪ {l,r} := by simp
    rw [fire,if_pos ⟨hl,hr⟩]
    intro a al ar
    simp [al,ar]

theorem later (l r a b : A) (al : a ≠ l) (ar : a ≠ r) (bl : b ≠ l) (br : b ≠ r)
    (out s t : Finset A) (h : agree l r s t) :
    agree l r (fire a b out s) (fire a b out t) := by
  have eq : (a ∈ s ∧ b ∈ s) ↔ (a ∈ t ∧ b ∈ t) := and_congr (h a al ar) (h b bl br)
  by_cases enabled : a ∈ s ∧ b ∈ s
  · simp only [fire,if_pos enabled,if_pos (eq.mp enabled)]
    intro x xl xr
    simp only [Finset.mem_union,h x xl xr]
  · simpa only [fire,if_neg enabled,if_neg (fun ht => enabled (eq.mpr ht))] using h

structure Op (A : Type) where
  l : A
  r : A
  out : Finset A

def run (ops : List (Op A)) (s : Finset A) := ops.foldl (fun t g => fire g.l g.r g.out t) s

theorem suffix (l r : A) (ops : List (Op A))
    (after : ∀ g ∈ ops, g.l ≠ l ∧ g.l ≠ r ∧ g.r ≠ l ∧ g.r ≠ r)
    (s t : Finset A) (h : agree l r s t) : agree l r (run ops s) (run ops t) := by
  induction ops generalizing s t with
  | nil => exact h
  | cons g ops ih =>
    obtain ⟨al,ar,bl,br⟩ := after g (by simp)
    apply ih (fun k hk => after k (by simp [hk]))
    exact later l r g.l g.r al ar bl br g.out s t h

theorem output_preserved (l r final : A) (fl : final ≠ l) (fr : final ≠ r)
    (out residual : Finset A) (trigger : Bool) (ops : List (Op A))
    (after : ∀ g ∈ ops, g.l ≠ l ∧ g.l ≠ r ∧ g.r ≠ l ∧ g.r ≠ r) :
    (final ∈ run ops (fire l r out (put trigger residual {l,r}))) ↔
    (final ∈ run ops (fire l r out (put trigger residual out))) :=
  suffix l r ops after _ _ (jump l r out residual trigger) final fl fr
end CrownRewrite17394
