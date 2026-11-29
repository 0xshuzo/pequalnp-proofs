import PEqualNP.Defs
namespace SmallHull54
abbrev Tag := Fin 5
abbrev Hole := Fin 4
abbrev Row := Fin 5
abbrev Board := Row → Tag
def b (p : Tag) (h : Hole) : Bool := decide (p.val = h.val)

theorem oneRow (t a d c : Tag) (u v : Hole)
    (h0 : b a u = b t u) (h1 : b d u ≠ b t u) (h2 : b c u ≠ b t u)
    (h3 : b d v = b t v) (h4 : b a v ≠ b t v) (h5 : b c v ≠ b t v) : False := by
  revert t a d c u v
  decide +kernel

theorem third (i j : Fin 6) : ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by decide +revert

theorem six (x : Board) (p : Fin 6 → Board)
    (need : ∀ i, ∃ r h, b (p i r) h = b (x r) h ∧
      ∀ j, j ≠ i → b (p j r) h ≠ b (x r) h) : False := by
  classical
  choose r h same other using need
  have inj : Function.Injective r := by
    intro i j eq
    by_contra ne
    obtain ⟨k,ki,kj⟩ := third i j
    have x1 := same j
    have x2 := other j i ne
    have x3 := other j k kj
    rw [←eq] at x1 x2 x3
    exact oneRow _ _ _ _ _ _ (same i) (other i j (Ne.symm ne)) (other i k ki) x1 x2 x3
  have impossible := Fintype.card_le_of_injective r inj
  simp [Row] at impossible

theorem drop (x : Board) (p : Fin 6 → Board) :
    ∃ i : Fin 6, ∀ r h, b (p i r) h = b (x r) h →
      ∃ j : Fin 6, j ≠ i ∧ b (p j r) h = b (x r) h := by
  classical
  by_contra! all
  exact six x p all
end SmallHull54
