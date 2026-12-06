import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Prod.Basic

namespace PEqualNP.Outside.L_lib_27365

def bottom (i : Fin 13) : Nat :=
  ([4, 26, 27, 20, 15, 24, 12, 5, 10, 18, 9, 6, 29] : List Nat).getD i.val 0

def upper (i : Fin 13) : Nat :=
  ([0, 13, 28, 22, 16, 11, 19, 17, 1, 23, 25, 3, 14] : List Nat).getD i.val 0

abbrev Edge (E : List (Nat × Nat)) (u v : Nat) : Prop := (u,v) ∈ E ∨ (v,u) ∈ E

def lowerColour (col : Nat → Fin 3) (i : Fin 13) : Fin 3 :=
  if col (bottom i) = col 21 then col (upper i) else col (bottom i)

theorem escape (col : Nat → Fin 3) (i : Fin 13) (apex : col (upper i) ≠ col 21) :
    lowerColour col i ≠ col 21 := by
  unfold lowerColour
  split
  · exact apex
  · assumption

theorem stepDiff (col : Nat → Fin 3) (i : Fin 13)
    (cycle : col (bottom i) ≠ col (bottom (i+1)))
    (left : col (upper i) ≠ col (bottom (i+1)))
    (right : col (bottom i) ≠ col (upper (i+1))) :
    lowerColour col i ≠ lowerColour col (i+1) := by
  unfold lowerColour
  split <;> split
  · rename_i a b
    exact False.elim (cycle (a.trans b.symm))
  · exact left
  · exact right
  · exact cycle

theorem forceFlip : ∀ (r a b : Fin 3), a ≠ r → b ≠ r → a ≠ b →
    (b == r+1) = !(a == r+1) := by decide +kernel

theorem oddCycle (colour : Fin 13 → Bool)
    (diff : ∀ i : Fin 13, colour (i+1) = !(colour i)) : False := by
  have at1 : colour 1 = !(colour 0) := by
    have h := diff 0
    change colour 1 = !(colour 0) at h
    exact h
  have at2 : colour 2 = colour 0 := by
    have h := diff 1
    change colour 2 = !(colour 1) at h
    simpa only [at1,Bool.not_not] using h
  have at3 : colour 3 = !(colour 0) := by
    have h := diff 2
    change colour 3 = !(colour 2) at h
    simpa only [at2,Bool.not_not] using h
  have at4 : colour 4 = colour 0 := by
    have h := diff 3
    change colour 4 = !(colour 3) at h
    simpa only [at3,Bool.not_not] using h
  have at5 : colour 5 = !(colour 0) := by
    have h := diff 4
    change colour 5 = !(colour 4) at h
    simpa only [at4,Bool.not_not] using h
  have at6 : colour 6 = colour 0 := by
    have h := diff 5
    change colour 6 = !(colour 5) at h
    simpa only [at5,Bool.not_not] using h
  have at7 : colour 7 = !(colour 0) := by
    have h := diff 6
    change colour 7 = !(colour 6) at h
    simpa only [at6,Bool.not_not] using h
  have at8 : colour 8 = colour 0 := by
    have h := diff 7
    change colour 8 = !(colour 7) at h
    simpa only [at7,Bool.not_not] using h
  have at9 : colour 9 = !(colour 0) := by
    have h := diff 8
    change colour 9 = !(colour 8) at h
    simpa only [at8,Bool.not_not] using h
  have at10 : colour 10 = colour 0 := by
    have h := diff 9
    change colour 10 = !(colour 9) at h
    simpa only [at9,Bool.not_not] using h
  have at11 : colour 11 = !(colour 0) := by
    have h := diff 10
    change colour 11 = !(colour 10) at h
    simpa only [at10,Bool.not_not] using h
  have at12 : colour 12 = colour 0 := by
    have h := diff 11
    change colour 12 = !(colour 11) at h
    simpa only [at11,Bool.not_not] using h
  have close := diff 12
  change colour 0 = !(colour 12) at close
  rw [at12] at close
  cases h : colour 0 <;> simp [h] at close

def edges : List (Nat × Nat) := [(0, 21), (0, 26), (0, 29), (1, 5), (1, 18), (1, 21), (2, 3), (2, 10), (2, 15), (2, 16), (3, 9), (3, 21), (3, 29), (4, 13), (4, 14), (4, 26), (4, 29), (5, 8), (5, 10), (5, 12), (5, 19), (6, 9), (6, 11), (6, 14), (6, 25), (6, 29), (7, 9), (7, 20), (7, 29), (8, 14), (8, 27), (9, 18), (9, 23), (10, 17), (10, 18), (10, 23), (11, 12), (11, 15), (11, 21), (12, 17), (12, 24), (13, 21), (13, 27), (14, 21), (15, 20), (15, 22), (15, 24), (16, 20), (16, 21), (16, 24), (17, 21), (18, 25), (19, 21), (19, 24), (20, 27), (20, 28), (21, 22), (21, 23), (21, 25), (21, 28), (22, 27), (26, 27), (26, 28)]

def linked (u v : Nat) : Bool := edges.contains (u,v) || edges.contains (v,u)

theorem linkedEdge {u v : Nat} (h : linked u v = true) : Edge edges u v := by
  simpa [linked, Bool.or_eq_true_iff, List.contains_iff_mem] using h

theorem structureEdges (i : Fin 13) :
    Edge edges (bottom i) (bottom (i+1)) ∧
    Edge edges (upper i) (bottom (i+1)) ∧
    Edge edges (bottom i) (upper (i+1)) ∧ Edge edges (upper i) 21 := by
  have data : ∀ i : Fin 13,
      (linked (bottom i) (bottom (i+1)) && linked (upper i) (bottom (i+1)) &&
        linked (bottom i) (upper (i+1)) && linked (upper i) 21) = true := by
    decide +kernel
  obtain ⟨q,apex⟩ := Bool.and_eq_true_iff.mp (data i)
  obtain ⟨r,right⟩ := Bool.and_eq_true_iff.mp q
  obtain ⟨cycle,left⟩ := Bool.and_eq_true_iff.mp r
  exact ⟨linkedEdge cycle,linkedEdge left,linkedEdge right,linkedEdge apex⟩

end PEqualNP.Outside.L_lib_27365

open PEqualNP.Outside.L_lib_27365

theorem PEqualNP.Outside.L_lib_27365 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 21), (0, 26), (0, 29), (1, 5), (1, 18), (1, 21), (2, 3), (2, 10), (2, 15), (2, 16), (3, 9), (3, 21), (3, 29), (4, 13), (4, 14), (4, 26), (4, 29), (5, 8), (5, 10), (5, 12), (5, 19), (6, 9), (6, 11), (6, 14), (6, 25), (6, 29), (7, 9), (7, 20), (7, 29), (8, 14), (8, 27), (9, 18), (9, 23), (10, 17), (10, 18), (10, 23), (11, 12), (11, 15), (11, 21), (12, 17), (12, 24), (13, 21), (13, 27), (14, 21), (15, 20), (15, 22), (15, 24), (16, 20), (16, 21), (16, 24), (17, 21), (18, 25), (19, 21), (19, 24), (20, 27), (20, 28), (21, 22), (21, 23), (21, 25), (21, 28), (22, 27), (26, 27), (26, 28)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE
  subst E
  rintro ⟨col,proper⟩
  have ne : ∀ u v, Edge edges u v → col u ≠ col v := by
    intro u v h
    rcases h with h | h
    · exact proper (u,v) h
    · exact (proper (v,u) h).symm
  have good (i : Fin 13) : lowerColour col i ≠ col 21 :=
    escape col i (ne _ _ (structureEdges i).2.2.2)
  apply oddCycle (fun i => lowerColour col i == col 21 + 1)
  intro i
  obtain ⟨cycle,left,right,_⟩ := structureEdges i
  exact forceFlip _ _ _ (good i) (good (i+1))
    (stepDiff col i (ne _ _ cycle) (ne _ _ left) (ne _ _ right))
