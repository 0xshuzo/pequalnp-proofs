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

def covers (x : Board) (s : Finset Board) (r : Row) (h : Hole) : Prop :=
  ∃ z ∈ s, b (z r) h = b (x r) h

theorem compressAux (n : Nat) (x : Board) (s : Finset Board) (size : s.card = n) :
    ∃ t ⊆ s, t.card ≤ 5 ∧ ∀ r h, covers x s r h ↔ covers x t r h := by
  classical
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases small : n ≤ 5
    · exact ⟨s,Finset.Subset.rfl, by omega,fun _ _ => Iff.rfl⟩
    let F := {z : Board // z ∈ s}
    have many : 6 ≤ Fintype.card F := by
      change 6 ≤ Fintype.card {z : Board // z ∈ s}
      simpa [size] using (show 6 ≤ n by omega)
    let f (i : Fin 6) : Fin (Fintype.card F) := ⟨i.val,Nat.lt_of_lt_of_le i.isLt many⟩
    let p (i : Fin 6) : F := (Fintype.equivFin F).symm (f i)
    have inj : Function.Injective p := by
      intro i j eq
      have e := (Fintype.equivFin F).symm.injective eq
      exact Fin.ext (congrArg Fin.val e)
    obtain ⟨i,replaceOne⟩ := drop x (fun j => (p j).val)
    have dec := Finset.card_erase_lt_of_mem (p i).property
    obtain ⟨t,sub,sz,same⟩ := ih (s.erase (p i).val).card (by omega) (s.erase (p i).val) rfl
    refine ⟨t,sub.trans (Finset.erase_subset _ _),sz,?_⟩
    intro r h
    rw [←same r h]
    constructor
    · rintro ⟨z,mem,yes⟩
      by_cases eq : z = (p i).val
      · obtain ⟨j,ne,matchJ⟩ := replaceOne r h (eq ▸ yes)
        refine ⟨(p j).val,Finset.mem_erase.mpr ⟨?_,(p j).property⟩,matchJ⟩
        exact fun bad => ne (inj (Subtype.ext bad))
      · exact ⟨z,Finset.mem_erase.mpr ⟨eq,mem⟩,yes⟩
    · rintro ⟨z,mem,yes⟩
      exact ⟨z,(Finset.mem_erase.mp mem).2,yes⟩

theorem compress (x : Board) (s : Finset Board) :
    ∃ t ⊆ s, t.card ≤ 5 ∧ ∀ r h, covers x s r h ↔ covers x t r h :=
  compressAux s.card x s rfl

def emptyBoard : Board := fun _ => 4
def tight (i : Row) : Board := fun r => if r=i then 4 else 0
theorem fiveNeeded : ∀ i : Row, b (tight i i) 0 = b (emptyBoard i) 0 ∧
    ∀ j : Row, j ≠ i → b (tight j i) 0 ≠ b (emptyBoard i) 0 := by decide +kernel
end SmallHull54
