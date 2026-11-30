import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9815.Stars

abbrev V := Fin 7
def edge (i j : V) : Bool := (([10,69,66,49,88,44,22] : List ℕ).getD i.val 0).testBit j.val
def mate (i : V) : V := ([1,0,6,5,3,2,4] : List V).getD i.val 0
private theorem diagonal : ∀ i, edge i (mate i) = true := by decide
private theorem oneMate : ∀ i j, mate i = mate j → i = j := by decide
private theorem corner : ∀ i u v, edge i v = true → edge u (mate i) = true →
    edge u v = true → u = i ∨ v = mate i := by decide

private theorem uniform (a : V → Bool)
    (h : ∀ i j, edge i (mate j) = true → a i = true ∨ a j = false) :
    (∀ i, a i = true) ∨ (∀ i, a i = false) := by
  have yes (i j : V) (e : edge i (mate j) = true) (p : a j = true) : a i = true :=
    (h i j e).resolve_right (by simp [p])
  have no (i j : V) (e : edge i (mate j) = true) (p : a i = false) : a j = false :=
    (h i j e).resolve_left (by simp [p])
  cases h0 : a 0 with
  | false =>
    have h4 := no 0 4 (by decide) h0
    have h6 := no 4 6 (by decide) h4
    have h5 := no 6 5 (by decide) h6
    have h3 := no 5 3 (by decide) h5
    have h1 := no 3 1 (by decide) h3
    have h2 := no 1 2 (by decide) h1
    right; intro i; fin_cases i <;> assumption
  | true =>
    have h2 := yes 2 0 (by decide) h0
    have h1 := yes 1 2 (by decide) h2
    have h3 := yes 3 1 (by decide) h1
    have h5 := yes 5 3 (by decide) h3
    have h6 := yes 6 5 (by decide) h5
    have h4 := yes 4 6 (by decide) h6
    left; intro i; fin_cases i <;> assumption

theorem seven_stars (R C : V → V → Prop)
    (covered : ∀ i j, edge i j = true ↔ ∃ k, R k i ∧ C k j) :
    ∃ p : V → V, Function.Bijective p ∧ (∀ i, R (p i) i ∧ C (p i) (mate i)) ∧
    ((∀ i j, C (p i) j ↔ edge i j = true) ∨ (∀ i j, C (p i) j ↔ j = mate i)) := by
  classical
  choose p anchor using fun i => (covered i (mate i)).mp (diagonal i)
  have sound {k i j : V} (r : R k i) (c : C k j) : edge i j = true :=
    (covered i j).mpr ⟨k,r,c⟩
  have inj : Function.Injective p := by
    intro i j eq
    have rj : R (p i) j := by rw [eq]; exact (anchor j).1
    have cj : C (p i) (mate j) := by rw [eq]; exact (anchor j).2
    rcases corner i j (mate j) (sound (anchor i).1 cj) (sound rj (anchor i).2)
        (diagonal j) with h | h
    · exact h.symm
    · exact (oneMate j i h).symm
  have onto := Finite.surjective_of_injective inj
  let a : V → Bool := fun i => decide (∀ u, R (p i) u → u = i)
  have row {i u : V} (s : a i = true) (r : R (p i) u) : u = i :=
    (of_decide_eq_true s) u r
  have col {i v : V} (s : a i = false) (c : C (p i) v) : v = mate i := by
    have bad : ¬ (∀ u, R (p i) u → u = i) := by simpa [a] using s
    push_neg at bad
    obtain ⟨u,ru,other⟩ := bad
    exact (corner i u v (sound (anchor i).1 c) (sound ru (anchor i).2) (sound ru c)).resolve_left other
  have orient : ∀ i j, edge i (mate j) = true → a i = true ∨ a j = false := by
    intro i j e
    obtain ⟨k,r,c⟩ := (covered _ _).mp e
    obtain ⟨w,rfl⟩ := onto k
    cases s : a w with
    | true => left; simpa [row s r] using s
    | false =>
      have hw : j = w := oneMate _ _ (col s c)
      right; simpa [hw] using s
  refine ⟨p,⟨inj,onto⟩,anchor,?_⟩
  rcases uniform a orient with allr | allc
  · left
    intro i j
    refine ⟨fun c => sound (anchor i).1 c, ?_⟩
    intro e
    obtain ⟨k,r,c⟩ := (covered _ _).mp e
    obtain ⟨w,rfl⟩ := onto k
    have hw : i = w := row (allr w) r
    simpa [hw] using c
  · right
    intro i j
    exact ⟨fun c => col (allc i) c,fun e => by simpa [e] using (anchor i).2⟩

end PEqualNP.Outside.L_meta_9815.Stars
