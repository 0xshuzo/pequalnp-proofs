import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27643

abbrev Row := Fin 13 → Fin 3

def step (a b : Fin 3) : ℕ := if a < b then 1 else 0

theorem diamond : ∀ a b c d : Fin 3, a ≠ b → b ≠ d → a ≠ c → c ≠ d →
    step a b + step b d = step a c + step c d := by decide +kernel

def linked (a b : Row) := ∀ i, a i ≠ b (i+1) ∧ b i ≠ a (i+1)

def count (a b : Row) := ∑ i, step (a i) (b (i+1))
def score (a b : Row) := count a b + count b a

theorem centered (a b : Row) : score a b =
    ∑ i, (step (a i) (b (i+1)) + step (b (i+1)) (a (i+1+1))) := by
  rw [Finset.sum_add_distrib]
  unfold score count
  congr 1
  exact (Equiv.sum_comp (Equiv.addRight (1 : Fin 13)) (fun i => step (b i) (a (i+1)))).symm

theorem replaceRow (a b c : Row) (hb : linked a b) (hc : linked a c) :
    score b a = score a c := by
  have h : score b a = score a b := Nat.add_comm _ _
  rw [h, centered, centered]
  exact Finset.sum_congr rfl fun i _ =>
    diamond _ _ _ _ (hb i).1 (hb (i+1)).2 (hc i).1 (hc (i+1)).2

def r₀ : Fin 13 → ℕ := ![1,25,53,39,29,17,30,33,10,23,13,46,31]
def r₁ : Fin 13 → ℕ := ![44,3,45,7,18,22,16,42,15,36,47,21,49]
def r₂ : Fin 13 → ℕ := ![2,9,34,14,0,51,27,48,24,11,52,8,28]
def r₃ : Fin 13 → ℕ := ![37,5,50,41,35,19,26,12,32,38,20,4,40]
def apex : Fin 13 → ℕ := fun _ => 6

def joins (E : List (ℕ × ℕ)) (a b : Fin 13 → ℕ) :=
  ∀ i, (min (a i) (b (i+1)), max (a i) (b (i+1))) ∈ E ∧
    (min (b i) (a (i+1)), max (b i) (a (i+1))) ∈ E

instance (E : List (ℕ × ℕ)) (a b : Fin 13 → ℕ) : Decidable (joins E a b) := by
  unfold joins
  infer_instance

theorem realize {E : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (h : ∀ e ∈ E, col e.1 ≠ col e.2) {a b} (j : joins E a b) :
    linked (col ∘ a) (col ∘ b) := by
  have edge (u v : ℕ) (m : (min u v, max u v) ∈ E) : col u ≠ col v := by
    rcases le_total u v with huv | hvu
    · exact h (u,v) (by simpa [min_eq_left huv, max_eq_right huv] using m)
    · exact (h (v,u) (by simpa [min_eq_right hvu, max_eq_left hvu] using m)).symm
  exact fun i => ⟨edge _ _ (j i).1, edge _ _ (j i).2⟩

end PEqualNP.Outside.L_lib_27643

open PEqualNP.Outside.L_lib_27643

theorem PEqualNP.Outside.L_lib_27643 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 19), (0, 22), (0, 41), (1, 3), (1, 25), (1, 31), (1, 49), (2, 3), (2, 5), (2, 40), (2, 49), (3, 34), (3, 53), (4, 6), (4, 28), (4, 52), (5, 6), (5, 34), (6, 12), (6, 19), (6, 20), (6, 26), (6, 32), (6, 35), (6, 37), (6, 38), (6, 40), (6, 41), (6, 50), (7, 29), (7, 34), (7, 53), (8, 20), (8, 40), (8, 47), (8, 49), (9, 37), (9, 44), (9, 45), (9, 50), (10, 23), (10, 33), (10, 36), (10, 42), (11, 15), (11, 20), (11, 32), (11, 47), (12, 24), (12, 27), (13, 21), (13, 23), (13, 36), (13, 46), (14, 18), (14, 35), (14, 45), (14, 50), (15, 23), (15, 33), (15, 48), (16, 17), (16, 33), (16, 48), (16, 51), (17, 18), (17, 29), (17, 30), (18, 39), (18, 51), (19, 27), (21, 28), (21, 31), (21, 52), (22, 27), (22, 29), (22, 30), (23, 43), (23, 47), (24, 36), (24, 38), (24, 42), (25, 44), (25, 45), (25, 53), (26, 48), (26, 51), (27, 42), (28, 37), (28, 43), (28, 44), (29, 39), (30, 33), (30, 42), (30, 43), (31, 44), (31, 46), (32, 48), (34, 41), (35, 51), (36, 52), (38, 52), (39, 45), (39, 53), (46, 47), (46, 49)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE ⟨col, hcol⟩
  have cert : joins E r₀ r₀ ∧ joins E r₀ r₁ ∧ joins E r₁ r₂ ∧
      joins E r₂ r₃ ∧ joins E r₃ apex := by subst E; decide +kernel
  obtain ⟨j0,j1,j2,j3,j4⟩ := cert
  have flip {a b : Row} (h : linked a b) : linked b a :=
    fun i => ⟨(h i).2, (h i).1⟩
  have ht := realize hcol j4
  have eqn := (replaceRow _ _ _ (realize hcol j0) (realize hcol j1)).trans
    ((replaceRow _ _ _ (flip (realize hcol j1)) (realize hcol j2)).trans
    ((replaceRow _ _ _ (flip (realize hcol j2)) (realize hcol j3)).trans
     (replaceRow _ _ _ (flip (realize hcol j3)) ht)))
  have back : ∀ a b : Fin 3, a ≠ b → step a b + step b a = 1 := by decide +kernel
  have last : score (col ∘ r₃) (col ∘ apex) = 13 := by
    rw [show score (col ∘ r₃) (col ∘ apex) = score (col ∘ apex) (col ∘ r₃) from
      Nat.add_comm _ _, centered]
    calc
      _ = ∑ _i : Fin 13, (1 : ℕ) := Finset.sum_congr rfl fun i _ =>
        back _ _ (ht i).2
      _ = 13 := by simp
  rw [last] at eqn
  unfold score at eqn
  omega
