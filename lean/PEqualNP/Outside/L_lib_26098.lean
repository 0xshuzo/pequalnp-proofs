import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26098_aux

def value (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def nae (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    value A ((F.getD c []).getD p 0) ≠ value A ((F.getD c []).getD q 0)

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

theorem img_var (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

theorem relabel_value (f : ℕ → ℕ) (A : ℕ → Bool) (l : ℕ) :
    value (fun i => A i != (f i % 2 == 1)) l =
      (A (l / 2) != (img f l % 2 == 1)) := by
  have hp := Nat.mod_lt (f (l / 2)) (by decide : 0 < 2)
  have hq := Nat.mod_lt l (by decide : 0 < 2)
  have hm : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold img; omega
  change ((A (l / 2) != (f (l / 2) % 2 == 1)) != (l % 2 == 1)) =
    (A (l / 2) != (img f l % 2 == 1))
  rw [hm]
  generalize f (l / 2) % 2 = p at hp ⊢
  generalize l % 2 = q at hq ⊢
  interval_cases p <;> interval_cases q <;> cases A (l / 2) <;> decide

theorem pullBack (f : ℕ → ℕ) (A : ℕ → Bool) (l : ℕ) :
    value (fun i => A (f i / 2) != (f i % 2 == 1)) l = value A (img f l) := by
  rw [relabel_value, value, img_var]

theorem map_getD (L : List ℕ) (u : ℕ → ℕ) (i : ℕ) (hi : i < L.length) :
    (L.map u).getD i 0 = u (L.getD i 0) := by
  have h := List.getElem?_map (f := u) (l := L) (i := i)
  change (L.map u)[i]?.getD 0 = u (L[i]?.getD 0)
  rw [h, List.getElem?_eq_getElem hi]
  rfl


def orig : List (List ℕ) := [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]]


abbrev Spot := Fin 19 × Fin 3

def rowOf (d : Fin 18) (c : Fin 19) : Fin 18 :=
  if hc : c.val < 18 then ⟨c.val,hc⟩ else d

def original (c : Fin 18) (p : Fin 3) : ℕ := (orig.getD c.val []).getD p.val 0

theorem target_bound : ∀ (c : Fin 18) (p : Fin 3), original c p / 2 < 17 := by
  decide +kernel

def origVar (c : Fin 18) (p : Fin 3) : Fin 17 := ⟨original c p / 2, target_bound c p⟩

def target (d : Fin 18) (q : Spot) : ℕ := original (rowOf d q.1) q.2

def variableOf (d : Fin 18) (q : Spot) : Fin 17 := origVar (rowOf d q.1) q.2

def place (q : ℕ) : Spot := (Fin.ofNat _ (q / 3), Fin.ofNat _ q)

def address (q : Spot) : ℕ := 3 * q.1.val + q.2.val

def baseCoords : List (List ℕ) := [[0, 26, 45], [1, 32], [2, 16, 21, 41], [3, 23], [4, 8, 39, 43], [5, 19, 49], [6, 9, 12, 40, 53], [7, 20, 31, 37, 52], [10, 15, 22, 38], [11, 25, 36], [13, 46, 51], [14, 29, 34], [17, 27, 30, 35], [18, 42, 50], [24, 47], [28, 33], [44, 48]]

def rowPositions : List (List ℕ) := [[0, 1, 2], [3, 4, 5], [6, 7, 4], [6, 8, 9], [6, 10, 11], [8, 2, 12], [13, 5, 7], [2, 8, 3], [14, 9, 0], [12, 15, 11], [12, 7, 1], [15, 11, 12], [9, 7, 8], [4, 6, 2], [13, 4, 16], [0, 10, 14], [16, 5, 13], [10, 7, 6]]

def deletionData : List ℕ := [125491, 2176, 2192, 2440, 127543, 125495, 128673, 2184, 120053, 129591, 125489, 116190, 2953, 125743, 117409, 125746, 2208, 128546]

def allowedData : List (Fin 18 × Fin 17 × Fin 32) := [(0, 0, 5), (0, 0, 6), (0, 2, 9), (0, 2, 14), (1, 5, 5), (1, 5, 6), (3, 6, 3), (3, 6, 11), (3, 6, 18), (3, 6, 26), (4, 11, 5), (4, 11, 6), (6, 13, 5), (6, 13, 6), (7, 8, 3), (7, 8, 9), (17, 10, 3), (17, 10, 5)]

def specialData : List (List (List ℕ)) := [[[0, 0, 0, 256818, 0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 153032, 0, 2189, 251096, 251352, 0, 0, 141961, 185993, 231794, 2189, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 2192, 0, 2192, 256815, 2192, 0, 239970, 158479, 143693, 248481, 251104, 248481, 0], [0, 0, 0, 2208, 0, 0, 0, 0]], [[0, 0, 0, 231730, 0, 256815, 258615, 258863, 0, 257842, 259618, 231730, 2256, 2256, 2256, 2256, 0, 231730, 258615, 231730, 161421, 183694, 3528, 166286, 259639, 257330, 259639, 231730, 2504, 183694, 2504, 0], [0, 0, 0, 251741, 0, 250974, 256561, 248337, 0, 251743, 259617, 251741, 2504, 251423, 2506, 251421, 0, 251743, 256545, 251741, 2953, 250974, 256545, 231774, 259618, 251743, 259617, 251741, 2525, 250974, 2526, 0], [0, 0, 0, 256815, 0, 251104, 256815, 256815, 0, 2192, 256815, 2192, 251104, 2192, 256815, 0]], [[0, 0, 0, 0, 0, 256815, 258615, 258863, 0, 257842, 259618, 0, 2256, 2256, 2256, 2256, 0, 231730, 0, 231730, 256815, 256815, 258863, 258863, 257842, 257842, 0, 231730, 2256, 2256, 2256, 0], [0, 0, 0, 183434, 0, 2953, 231474, 231474, 0, 256567, 185544, 183946, 2953, 2953, 185544, 0], [0, 0, 0, 2952, 0, 251357, 231474, 0]], [[0, 0, 0, 231730, 0, 256815, 256815, 256815, 0, 257842, 259618, 231730, 2256, 2256, 2256, 2256, 0, 231730, 258615, 231730, 256815, 256815, 258615, 258863, 259618, 231730, 259618, 231730, 2256, 2256, 2256, 0], [0, 0, 0, 248286, 0, 256818, 233717, 0], [0, 0, 0, 247262, 0, 0, 0, 0]], [[0, 0, 0, 183434, 0, 2953, 231474, 231474, 0, 256567, 183434, 183434, 2953, 2953, 231474, 0], [0, 0, 0, 152776, 0, 251120, 251096, 251096, 0, 136648, 152776, 153032, 251120, 2189, 251096, 0], [0, 0, 0, 199473, 0, 247262, 256561, 165320, 0, 198110, 256561, 199217, 247262, 247262, 256561, 0]], [[0, 0, 0, 248481, 0, 0, 0, 0], [0, 0, 0, 2208, 0, 248607, 2208, 0], [0, 0, 0, 248369, 0, 250998, 256561, 248369, 0, 251445, 259617, 251445, 2504, 251445, 2506, 251445, 0, 251743, 248369, 251741, 250998, 250974, 248369, 248337, 251445, 251743, 251445, 251741, 251445, 251423, 251445, 0]], [[0, 0, 0, 153032, 0, 2189, 251088, 251352, 0, 153032, 136328, 153032, 251088, 251352, 251096, 0], [0, 0, 0, 0, 0, 2953, 231474, 231474, 0, 0, 185544, 183434, 231474, 231474, 231474, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 2953, 0, 251125, 2953, 0], [0, 0, 0, 256818, 0, 232242, 256818, 0]], [[0, 0, 0, 199473, 0, 247262, 256561, 165320, 0, 198110, 199473, 199473, 247262, 247262, 165320, 0], [0, 0, 0, 0], [0, 0, 0, 247262, 0, 198110, 247262, 0]], [[0, 0, 0, 148936, 0, 247262, 181704, 165320, 0, 157128, 256561, 199473, 181704, 165320, 256561, 0], [0, 0, 0, 251741, 0, 250974, 239650, 231442, 0, 251743, 259617, 251741, 2504, 251423, 2506, 251421, 0, 251741, 256561, 251741, 239650, 231442, 256561, 248337, 259617, 251741, 259617, 251741, 2506, 251421, 2506, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 198110, 0, 198110, 247262, 0], [0, 0, 0, 199473, 0, 198110, 256561, 157128, 0, 198110, 256561, 157128, 247262, 247262, 256561, 0]], [[0, 0, 0, 251125, 0, 251125, 2953, 0], [0, 0, 0, 251741, 0, 251230, 256561, 248337, 0, 251743, 259617, 251741, 2504, 251423, 2506, 251421, 0, 251230, 256561, 248337, 2953, 250974, 256561, 248337, 2504, 251423, 2506, 251421, 2504, 251423, 2506, 0], [0, 0, 0, 183434, 0, 256567, 185544, 183434, 0, 256567, 185544, 183434, 2953, 2953, 231474, 0]], [[0, 0, 0, 2192, 0, 2192, 248481, 2192, 0, 2192, 256815, 2192, 248481, 2192, 256815, 0], [0, 0, 0, 231730, 0, 239914, 258615, 239914, 0, 257842, 259618, 231730, 259618, 257826, 259618, 239906, 0, 239914, 258615, 239914, 256815, 256815, 258615, 258863, 259618, 257826, 259618, 239906, 2256, 2256, 2256, 0], [0, 0, 0, 153032, 0, 185800, 144584, 144584, 0, 185800, 144584, 144584, 251120, 2189, 251096, 0]], [[0, 0, 0, 152800, 0, 248481, 152800, 0], [0, 0, 0, 2192, 0, 2192, 256815, 2192, 0, 2192, 256815, 2192, 248481, 2192, 256815, 0], [0, 0, 0, 0]], [[0, 0, 0, 232242, 0, 232242, 256818, 0], [0, 0, 0, 231902, 0, 256818, 231902, 0], [0, 0, 0, 0]], [[0, 0, 0, 0], [0, 0, 0, 248607, 0, 248607, 2208, 0], [0, 0, 0, 248481, 0, 248481, 152800, 0]], [[0, 0, 0, 0, 0, 0, 233717, 0], [0, 0, 0, 251741, 0, 250974, 256561, 248337, 0, 251743, 256561, 251741, 2953, 250974, 256561, 248337, 0, 251743, 256561, 251741, 2953, 250974, 256561, 248337, 259618, 251743, 259617, 251741, 2504, 251423, 2506, 0], [0, 0, 0, 231730, 0, 256815, 258615, 258863, 0, 231730, 258615, 231730, 256815, 256815, 258615, 258863, 0, 231730, 258615, 231730, 256815, 256815, 258615, 258863, 259618, 257842, 259618, 231730, 2256, 2256, 2256, 0]]]

def baseData : List (List ℕ) := [[0, 232242, 256818, 256818], [0, 256561], [0, 136648, 136328, 153032, 251120, 2189, 251096, 251352], [0, 2184], [0, 2192, 256815, 2192, 248481, 2192, 256815, 2192], [0, 248607, 2208, 2208], [0, 231730, 258615, 231730, 256815, 256815, 258615, 258863, 259618, 257842, 259618, 231730, 2256, 2256, 2256, 2256], [0, 251743, 256561, 251741, 2953, 250974, 256561, 248337, 259618, 251743, 259617, 251741, 2504, 251423, 2506, 251421], [0, 256567, 185544, 183434, 2953, 2953, 231474, 231474], [0, 251125, 2953, 2952], [0, 256818, 233717, 248286], [0, 198110, 247262, 247262], [0, 198110, 256561, 199473, 247262, 247262, 256561, 165320], [0, 248481, 152800, 248481], [0, 234741], [0, 211505], [0, 150177]]

def pairData : List (List (Bool × ℕ)) := [[(false, 26), (false, 54), (true, 494386), (true, 494130), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 54), (false, 45), (true, 518962), (true, 518706), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(true, 494386), (true, 518962), (false, 16), (false, 56), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(true, 494130), (true, 518706), (false, 56), (false, 21), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 19), (false, 56), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 56), (false, 49), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 9), (false, 9), (false, 12), (false, 12), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 9), (false, 9), (false, 12), (false, 12), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 12), (false, 12), (false, 12), (false, 12), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 12), (false, 12), (false, 12), (false, 12), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 29), (false, 56), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 56), (false, 34), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 42), (false, 54), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 54), (false, 50), (false, 0), (false, 0), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 15), (false, 15), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 15), (false, 15), (false, 0), (false, 0)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 46), (false, 46)], [(false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 0), (false, 46), (false, 46)]]


def coords (d : Fin 18) (v : Fin 17) : List ℕ :=
  baseCoords.getD v.val [] ++ ((List.range 3).filter
    fun p => origVar d (Fin.ofNat 3 p) == v).map (fun p => 54 + p)

def spot (d : Fin 18) (v : Fin 17) (i : Fin 6) : Spot :=
  place ((coords d v).getD i.val ((coords d v).getD 0 0))

def rank (d : Fin 18) (q : Spot) : Fin 6 :=
  Fin.ofNat _ ((coords d (variableOf d q)).idxOf (address q))

set_option maxHeartbeats 5000000 in
theorem rank_bound (d : Fin 18) : ∀ q : Spot, (rank d q).val < (coords d (variableOf d q)).length := by
  fin_cases d <;> decide +kernel

theorem coord_bound (d : Fin 18) : ∀ v : Fin 17, (coords d v).length < 7 := by
  fin_cases d <;> decide +kernel

set_option maxHeartbeats 5000000 in
theorem spot_rank (d : Fin 18) : ∀ q : Spot, spot d (variableOf d q) (rank d q) = q := by
  fin_cases d <;> decide +kernel

set_option maxHeartbeats 5000000 in
theorem rep_var (d : Fin 18) : ∀ v : Fin 17, ∀ i : Fin 6, variableOf d (spot d v i) = v := by
  fin_cases d <;> decide +kernel

theorem target_distinct : ∀ c : Fin 18, ∀ p q : Fin 3, p ≠ q → origVar c p ≠ origVar c q := by
  decide +kernel

theorem width : ∀ c : Fin 18, (orig.getD c.val []).length = 3 := by decide +kernel

def Mixed (w : Fin 3 → Bool) : Prop := w 0 ≠ w 1 ∨ w 0 ≠ w 2

theorem mixed_of_ne (w : Fin 3 → Bool) (p q : Fin 3) (h : w p ≠ w q) : Mixed w := by
  by_contra hsame
  unfold Mixed at hsame
  push Not at hsame
  have ha (r : Fin 3) : w r = w 0 := by
    fin_cases r
    · rfl
    · exact hsame.1.symm
    · exact hsame.2.symm
  exact h ((ha p).trans (ha q).symm)

theorem ne_of_mixed {w : Fin 3 → Bool} (h : Mixed w) : ∃ p q : Fin 3, w p ≠ w q := by
  rcases h with h | h
  · exact ⟨0,1,h⟩
  · exact ⟨0,2,h⟩

def Sat (d : Fin 18) {N : ℕ} (U : Spot → Fin N) (A : Fin N → Bool) (c : Fin 19) : Prop :=
  Mixed (fun p => A (U (c,p)) != (target d (c,p) % 2 == 1))

def Bad (d : Fin 18) {N : ℕ} (U : Spot → Fin N) : Prop := ∀ A, ¬ ∀ c, Sat d U A c

def model (d : Fin 18) (m : ℕ) (c : Fin 19) (k : Fin 3 → ℕ) : Prop :=
  let w := fun p => m.testBit (k p) != (target d (c,p) % 2 == 1)
  w 0 ≠ w 1 ∨ w 0 ≠ w 2

set_option maxHeartbeats 2000000 in
theorem deletion_nae (h : Fin 18) : ∀ c : Fin 18, c ≠ h →
    (let w := fun p : Fin 3 => value ((deletionData.getD h.val 0).testBit) (original c p)
     w 0 ≠ w 1 ∨ w 0 ≠ w 2) := by
  fin_cases h <;> decide +kernel

theorem deletion_sat (h c : Fin 18) (hc : c ≠ h) :
    nae orig (deletionData.getD h.val 0 |>.testBit) c.val := by
  have w := width c
  rcases deletion_nae h c hc with hd | hd
  · exact ⟨0, w.symm ▸ (by decide : 0 < 3), 1, w.symm ▸ (by decide : 1 < 3), hd⟩
  · exact ⟨0, w.symm ▸ (by decide : 0 < 3), 2, w.symm ▸ (by decide : 2 < 3), hd⟩

theorem map_nae {F : List (List ℕ)} {f : ℕ → ℕ} {c d : ℕ}
    (he : (F.getD c []).map (img f) = orig.getD d []) (A : ℕ → Bool)
    (hs : nae orig A d) : nae F (fun i => A (f i / 2) != (f i % 2 == 1)) c := by
  obtain ⟨p, hp, q, hq, hn⟩ := hs
  have hlen : (F.getD c []).length = (orig.getD d []).length := by
    rw [← he, List.length_map]
  rw [← he, map_getD _ _ p (hlen ▸ hp), map_getD _ _ q (hlen ▸ hq)] at hn
  exact ⟨p, hlen ▸ hp, q, hlen ▸ hq, by simpa only [pullBack]⟩

theorem count_source {F : List (List ℕ)} {f : ℕ → ℕ}
    (dest : Fin F.length → Fin 18)
    (hdest : ∀ c, (F.getD c.val []).map (img f) = orig.getD (dest c).val [])
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c < F.length, nae F A c) :
    Function.Surjective dest := by
  classical
  intro j
  by_contra hmiss
  apply hbad
  refine ⟨fun i => (deletionData.getD j.val 0).testBit (f i / 2) != (f i % 2 == 1), ?_⟩
  intro c hc
  let d : Fin F.length := ⟨c,hc⟩
  exact map_nae (hdest d) _ (deletion_sat j (dest d) (fun e => hmiss ⟨d,e⟩))

def fourBits (a b c d e : Bool) : Fin 32 :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat, by
    have ha : a.toNat ≤ 1 := by cases a <;> decide
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    have hc : c.toNat ≤ 1 := by cases c <;> decide
    have hd : d.toNat ≤ 1 := by cases d <;> decide
    have he : e.toNat ≤ 1 := by cases e <;> decide
    omega⟩

def pickedBit (m : Fin 32) (k : Fin 6) : Bool := (2*m.val).testBit k.val

theorem readBits (a b c d e : Bool) :
    ∀ k : Fin 6, pickedBit (fourBits a b c d e) k = ![false,a,b,c,d,e] k := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

noncomputable def pattern {N : ℕ} (d : Fin 18) (U : Spot → Fin N) (v : Fin 17) (x : Fin N) : Fin 32 := by
  classical
  exact fourBits (decide (U (spot d v 1) = x)) (decide (U (spot d v 2) = x))
    (decide (U (spot d v 3) = x)) (decide (U (spot d v 4) = x)) (decide (U (spot d v 5) = x))

theorem pattern_eq {N : ℕ} (d : Fin 18) (U : Spot → Fin N) (v : Fin 17) (x : Fin N)
    (hx : U (spot d v 0) ≠ x) (k : Fin 6) :
    pickedBit (pattern d U v x) k = true ↔ U (spot d v k) = x := by
  classical
  unfold pattern
  rw [readBits]
  fin_cases k <;> simp [hx]


def sel (d : Fin 18) (v : Fin 17) (m : Fin 32) (q : Spot) : Bool :=
  (variableOf d q == v) && pickedBit m (rank d q)

theorem chosen {N : ℕ} {d : Fin 18} {U : Spot → Fin N} {fib : Fin N → Fin 17}
    (himg : ∀ q, fib (U q) = variableOf d q) {v : Fin 17} {x : Fin N}
    (hx : U (spot d v 0) ≠ x) (hv : fib x = v) (q : Spot) :
    sel d v (pattern d U v x) q = true ↔ U q = x := by
  unfold sel
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨he,hb⟩
    have hrs := (pattern_eq d U v x hx (rank d q)).mp hb
    have e : spot d v (rank d q) = q := he ▸ spot_rank d q
    exact e ▸ hrs
  · intro h
    have he := (himg q).symm.trans (h ▸ hv)
    refine ⟨he, (pattern_eq d U v x hx (rank d q)).mpr ?_⟩
    have e : spot d v (rank d q) = q := he ▸ spot_rank d q
    exact e.symm ▸ h

def only (d : Fin 18) (v : Fin 17) (m : Fin 32) (q : Spot) : ℕ :=
  if sel d v m q then 17 else (variableOf d q).val

def double (d : Fin 18) (v w : Fin 17) (m n : Fin 32) (q : Spot) : ℕ :=
  if sel d v m q then 17 else if sel d w n q then 18 else (variableOf d q).val

def usable (d : Fin 18) (v : Fin 17) (m : Fin 32) : Prop :=
  let L := (coords d v).length
  let p := (List.range L).filter fun k => (2*m.val).testBit k
  2 ≤ p.length ∧ 2 + p.length ≤ L

theorem usable_of_four (d : Fin 18) (v : Fin 17) (m : Fin 32)
    (a b c e : Spot)
    (hs : sel d v m a = true ∧ sel d v m b = true ∧ a ≠ b)
    (hn : variableOf d c = v ∧ variableOf d e = v ∧ sel d v m c = false ∧
      sel d v m e = false ∧ c ≠ e) : usable d v m := by
  let K := coords d v
  let t (j : ℕ) := (2*m.val).testBit j
  let bs := (List.range K.length).toFinset
  let yes := bs.filter (fun j => t j = true)
  let no := bs.filter (fun j => t j = false)
  have covered (q : Spot) (hq : variableOf d q = v) : (rank d q).val < K.length := by
    simpa only [hq] using rank_bound d q
  have yes_mem (q) (hq : sel d v m q = true) : (rank d q).val ∈ yes := by
    simp only [sel, Bool.and_eq_true, beq_iff_eq] at hq
    simpa [yes, bs, t, pickedBit] using And.intro (covered q hq.1) hq.2
  have no_mem (q) (hv : variableOf d q = v) (hq : sel d v m q = false) : (rank d q).val ∈ no := by
    have he : t (rank d q).val = false := by simpa [sel, hv, t, pickedBit] using hq
    simp [no, bs, covered q hv, he]
  have same (q q' : Spot) (h1 : variableOf d q = v) (h2 : variableOf d q' = v)
      (he : (rank d q).val = (rank d q').val) : q = q' := by
    have e := Fin.ext he
    calc
      q = spot d v (rank d q) := by simpa only [h1] using (spot_rank d q).symm
      _ = spot d v (rank d q') := by rw [e]
      _ = q' := by simpa only [h2] using spot_rank d q'
  have hy : 2 ≤ yes.card := by
    have va : variableOf d a = v := by
      have h := hs.1
      simp only [sel, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    have vb : variableOf d b = v := by
      have h := hs.2.1
      simp only [sel, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    have e : (rank d a).val ≠ (rank d b).val :=
      fun h => hs.2.2 (same a b va vb h)
    have incl : {(rank d a).val, (rank d b).val} ⊆ yes := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | he
      · exact yes_mem a hs.1
      · rw [Finset.mem_singleton.mp he]
        exact yes_mem b hs.2.1
    simpa [e] using Finset.card_le_card incl
  have hno : 2 ≤ no.card := by
    have hne : (rank d c).val ≠ (rank d e).val :=
      fun h => hn.2.2.2.2 (same c e hn.1 hn.2.1 h)
    have incl : {(rank d c).val, (rank d e).val} ⊆ no := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | he
      · exact no_mem c hn.1 hn.2.2.1
      · rw [Finset.mem_singleton.mp he]
        exact no_mem e hn.2.1 hn.2.2.2.1
    simpa [hne] using Finset.card_le_card incl
  have dis : Disjoint yes no := by
    rw [Finset.disjoint_left]
    intro j hj hk
    exact Bool.false_ne_true ((Finset.mem_filter.mp hk).2.symm.trans (Finset.mem_filter.mp hj).2)
  have hy' : yes.card = ((List.range K.length).filter t).length := by
    have nodup : ((List.range K.length).filter t).Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup nodup]
    congr
    ext j
    simp [yes, bs, and_comm]
  have hbs : (yes ∪ no).card ≤ K.length := by
    have inc : yes ∪ no ⊆ bs := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
    simpa [bs, List.toFinset_card_of_nodup List.nodup_range] using Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis, hy'] at hbs
  change 2 ≤ ((List.range K.length).filter t).length ∧
    2 + ((List.range K.length).filter t).length ≤ K.length
  exact ⟨hy' ▸ hy, by omega⟩

def canonical (d : Fin 18) (v : Fin 17) (m : Fin 32) : Fin 32 :=
  ⟨m.val % 2 ^ ((coords d v).length-1), Nat.mod_le _ _ |>.trans_lt m.isLt⟩

def key (d : Fin 18) (v : Fin 17) (m : Fin 32) : Fin 18 × Fin 17 × Fin 32 :=
  (d,v,canonical d v m)

def allowed (d : Fin 18) (v : Fin 17) (m : Fin 32) : Prop := key d v m ∈ allowedData

def singleModel (d : Fin 18) (v : Fin 17) (m : Fin 32) : ℕ :=
  let use := if (List.finRange 3).any (fun p => origVar d p == v)
    then (specialData.getD d.val []).getD ((rowPositions.getD d.val []).idxOf v.val) []
    else baseData.getD v.val []
  use.getD (canonical d v m).val 0

theorem mod_keep : ∀ L : Fin 7, ∀ j : Fin 6, ∀ m : Fin 32, j.val < L.val →
    (2*(m.val % 2^(L.val-1))).testBit j.val = pickedBit m j := by
  decide +kernel

theorem sel_norm (d : Fin 18) (v : Fin 17) (m : Fin 32) (q : Spot) :
    sel d v (canonical d v m) q = sel d v m q := by
  by_cases h : variableOf d q = v
  · have hk : (rank d q).val < (coords d v).length := by simpa only [h] using rank_bound d q
    simpa [sel, h, pickedBit, canonical] using
      mod_keep ⟨(coords d v).length, coord_bound d v⟩ (rank d q) m hk
  · have he : (variableOf d q == v) = false := beq_eq_false_iff_ne.mpr h
    simp [sel, he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 28000000 in
theorem single_correct (d : Fin 18) (v : Fin 17) :
    ∀ m : Fin 32, usable d v m → ¬ allowed d v m → ∀ c : Fin 19,
      model d (singleModel d v m) c (fun p => only d v m (c,p)) := by
  fin_cases d <;> fin_cases v <;> unfold usable allowed model <;> decide +kernel


def covered_alt (d : Fin 18) (a : Fin 17 × Fin 32) (q : Spot) : Bool := sel d a.1 a.2 q

def pairWitness (i j : ℕ) : Bool × ℕ := (pairData.getD i []).getD j (false,0)

def item (i : Fin allowedData.length) : Fin 18 × Fin 17 × Fin 32 := allowedData[i.val]

set_option maxHeartbeats 4000000 in
theorem pair_cases (i : Fin allowedData.length) :
    ∀ j : Fin allowedData.length, (item i).1 = (item j).1 →
      let p := pairWitness i.val j.val
      let a := item i
      let b := item j
      if p.1 then
        ∀ c : Fin 19, model a.1 p.2 c (fun t => double a.1 a.2.1 b.2.1 a.2.2 b.2.2 (c,t))
      else
        covered_alt a.1 a.2 (place p.2) = true ∧ covered_alt a.1 b.2 (place p.2) = true := by
  fin_cases i <;> unfold model <;> decide +kernel

theorem not_d5 : ∀ i : Fin allowedData.length, (item i).1 ≠ 5 := by decide +kernel

theorem cannot_model {N : ℕ} {d : Fin 18} {U : Spot → Fin N} (hbad : Bad d U)
    (A : Fin N → Bool) (M : ℕ) (v : Spot → ℕ)
    (he : ∀ q, A (U q) = M.testBit (v q))
    (hgood : ∀ c : Fin 19, model d M c (fun p => v (c,p))) : False := by
  apply hbad A
  intro c
  simpa only [Sat, Mixed, model, he] using hgood c

theorem has_alt {N : ℕ} {d : Fin 18} {U : Spot → Fin N} {fib : Fin N → Fin 17}
    (himg : ∀ q, fib (U q) = variableOf d q) (hbad : Bad d U)
    (hreps : ∀ x : Fin N, ∃ a b : Spot, U a = x ∧ U b = x ∧ a ≠ b)
    (x : Fin N) (hx : U (spot d (fib x) 0) ≠ x) :
    allowed d (fib x) (pattern d U (fib x) x) := by
  classical
  let v := fib x
  let m := pattern d U v x
  have choice (q) : sel d v m q = true ↔ U q = x := chosen himg hx rfl q
  obtain ⟨a,b,ha,hb,hnab⟩ := hreps x
  obtain ⟨c,e,hc,he,hnce⟩ := hreps (U (spot d v 0))
  have anch : fib (U (spot d v 0)) = v := (himg _).trans (rep_var d v 0)
  have hu := usable_of_four d v m a b c e ⟨(choice a).mpr ha, (choice b).mpr hb, hnab⟩
    ⟨(himg c).symm.trans (hc ▸ anch), (himg e).symm.trans (he ▸ anch),
     Bool.eq_false_of_not_eq_true (fun h => hx (hc.symm.trans ((choice c).mp h))),
     Bool.eq_false_of_not_eq_true (fun h => hx (he.symm.trans ((choice e).mp h))), hnce⟩
  by_contra hn
  let z := singleModel d v m
  let A (i : Fin N) := z.testBit (if i = x then 17 else (fib i).val)
  exact cannot_model hbad A z (only d v m) (fun q => by
    by_cases e : U q = x
    · simp [A, only, e, show sel d v m q = true from (choice q).mpr e]
    · have no : sel d v m q = false := Bool.eq_false_of_not_eq_true (fun hh => e ((choice q).mp hh))
      simp [A, only, e, no, himg q]) (single_correct d v m hu hn)

theorem at_most_one {N : ℕ} {d : Fin 18} {U : Spot → Fin N} {fib : Fin N → Fin 17}
    (himg : ∀ q, fib (U q) = variableOf d q) (hbad : Bad d U)
    (hreps : ∀ x : Fin N, ∃ a b : Spot, U a = x ∧ U b = x ∧ a ≠ b)
    {x y : Fin N} (hx : U (spot d (fib x) 0) ≠ x) (hy : U (spot d (fib y) 0) ≠ y) : x = y := by
  classical
  by_contra hxy
  let u := fib x
  let v := fib y
  let m := pattern d U u x
  let n := pattern d U v y
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (has_alt himg hbad hreps x hx)
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (has_alt himg hbad hreps y hy)
  let i' : Fin allowedData.length := ⟨i,hi⟩
  let j' : Fin allowedData.length := ⟨j,hj⟩
  have ai : item i' = (d,u,canonical d u m) := ei
  have aj : item j' = (d,v,canonical d v n) := ej
  let p := pairWitness i j
  have verify := pair_cases i' j' (by simp [ai,aj])
  simp only [ai,aj] at verify
  have xx (q) := chosen himg hx (rfl : fib x = u) q
  have yy (q) := chosen himg hy (rfl : fib y = v) q
  by_cases hp : p.1 = true
  · have hV : ∀ c : Fin 19, model d p.2 c (fun t => double d u v m n (c,t)) := by
      change (if p.1 = true then _ else _) at verify
      rw [ite_eq_left hp] at verify
      simpa only [double, sel_norm] using verify
    let A (z : Fin N) := p.2.testBit (if z = x then 17 else if z = y then 18 else (fib z).val)
    apply cannot_model hbad A p.2 (double d u v m n) _ hV
    intro q
    by_cases e : U q = x
    · simp [A, double, e, show sel d u m q = true from (xx q).mpr e]
    · have hn : sel d u m q = false := Bool.eq_false_of_not_eq_true (fun ht => e ((xx q).mp ht))
      by_cases ey : U q = y
      · have ne : y ≠ x := fun e => hxy e.symm
        simp [A, double, hn, ey, ne, show sel d v n q = true from (yy q).mpr ey]
      · have hm : sel d v n q = false := Bool.eq_false_of_not_eq_true (fun ht => ey ((yy q).mp ht))
        simp [A, double, hn, hm, e, ey, himg q]
  · have both : sel d u m (place p.2) = true ∧ sel d v n (place p.2) = true := by
      change (if p.1 = true then _ else _) at verify
      rw [ite_eq_right hp] at verify
      simpa only [covered_alt, sel_norm] using verify
    exact hxy (((xx _).mp both.1).symm.trans ((yy _).mp both.2))

theorem compress {N : ℕ} (d : Fin 18) (U : Spot → Fin N) (fib : Fin N → Fin 17)
    (himg : ∀ q, fib (U q) = variableOf d q) (hbad : Bad d U)
    (hreps : ∀ x : Fin N, ∃ a b : Spot, U a = x ∧ U b = x ∧ a ≠ b) :
    N ≤ 18 ∧ (d = 5 → N ≤ 17) := by
  classical
  let r (v : Fin 17) := U (spot d v 0)
  by_cases hx : ∃ x, r (fib x) ≠ x
  · obtain ⟨x,hx⟩ := hx
    let out (i : Fin 18) := if hi : i.val < 17 then r ⟨i.val,hi⟩ else x
    have surj : Function.Surjective out := by
      intro y
      by_cases e : r (fib y) = y
      · refine ⟨⟨(fib y).val, (fib y).isLt.trans (by decide)⟩, ?_⟩
        simpa [out, (fib y).isLt] using e
      · have he := at_most_one himg hbad hreps hx e
        exact ⟨17, by norm_num [out,he]⟩
    refine ⟨by simpa using Fintype.card_le_of_surjective out surj, ?_⟩
    intro hd
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (has_alt himg hbad hreps x hx)
    have hi' : (item ⟨i,hi⟩).1 = d := congrArg Prod.fst e
    exact (not_d5 ⟨i,hi⟩ (hi'.trans hd)).elim
  · have surj : Function.Surjective r := by
      intro y
      refine ⟨fib y, ?_⟩
      by_contra h
      exact hx ⟨y,h⟩
    have he : N ≤ 17 := by simpa using Fintype.card_le_of_surjective r surj
    exact ⟨he.trans (by decide), fun _ => he⟩

theorem cover_source {N : ℕ} (bound : 18 ≤ N ∧ N ≤ 19) (dest : Fin N → Fin 18)
    (hdest : Function.Surjective dest) :
    ∃ d : Fin 18, ∃ back : Fin 19 → Fin N,
      Function.Surjective back ∧ (∀ c, dest (back c) = rowOf d c) ∧ (N = 18 → d = 5) := by
  classical
  let core (c : Fin 18) := Classical.choose (hdest c)
  have sec (c : Fin 18) : dest (core c) = c := Classical.choose_spec (hdest c)
  have inj : Function.Injective core := fun a b he => (sec a).symm.trans ((congrArg dest he).trans (sec b))
  by_cases hn : N = 18
  · let back (i : Fin 19) := core (rowOf 5 i)
    have onto : Function.Surjective core :=
      (Finite.injective_iff_surjective_of_equiv (finCongr hn.symm)).mp inj
    refine ⟨5,back,?_,fun i => sec (rowOf 5 i),fun _ => rfl⟩
    intro a
    obtain ⟨c,hc⟩ := onto a
    exact ⟨⟨c.val, c.isLt.trans (by decide)⟩, by simpa [back, rowOf, c.isLt] using hc⟩
  · have n19 : N = 19 := by omega
    have ns : ¬ Function.Surjective core := by
      intro h
      have le : N ≤ 18 := by simpa using Fintype.card_le_of_surjective core h
      omega
    obtain ⟨spare, hspare⟩ := not_forall.mp ns
    let d := dest spare
    let back (i : Fin 19) := if hi : i.val < 18 then core ⟨i.val,hi⟩ else spare
    have bInj : Function.Injective back := by
      intro i j e
      by_cases hi : i.val < 18 <;> by_cases hj : j.val < 18
      · simp only [back, hi, hj, dite_eq_left] at e
        exact Fin.ext (congrArg (fun z : Fin 18 => z.val) (inj e))
      · simp only [back, dite_eq_left hi, dite_eq_right hj] at e
        exact (hspare ⟨_,e⟩).elim
      · simp only [back, dite_eq_right hi, dite_eq_left hj] at e
        exact (hspare ⟨_,e.symm⟩).elim
      · apply Fin.ext
        have h1 := i.isLt
        have h2 := j.isLt
        omega
    refine ⟨d,back,(Finite.injective_iff_surjective_of_equiv (finCongr n19.symm)).mp bInj,?_,
      fun hs => (hn hs).elim⟩
    intro i
    by_cases hi : i.val < 18 <;> simp [back,rowOf,hi,d,sec]

theorem toggle (a b : Bool) : ((a != b) != b) = a := by cases a <;> cases b <;> decide

theorem repeated {N : ℕ} {d : Fin 18} {U : Spot → Fin N} {fib : Fin N → Fin 17}
    (back : Fin 19 → Fin N)
    (himg : ∀ q, fib (U q) = variableOf d q) (hbad : Bad d U) (hU : Function.Surjective U)
    (columns : ∀ c c', back c = back c' → ∀ p : Fin 3, U (c,p) = U (c',p))
    (hmin : ∀ c : Fin 19, ∃ A, ∀ c', back c' ≠ back c → Sat d U A c')
    (x : Fin N) : ∃ a b : Spot, U a = x ∧ U b = x ∧ a ≠ b := by
  classical
  obtain ⟨q,hq⟩ := hU x
  by_contra hn
  have one (r : Spot) (hr : U r = x) : r = q := by
    by_contra he
    exact hn ⟨r,q,hr,hq,he⟩
  have hback (c : Fin 19) (hc : c ≠ q.1) : back c ≠ back q.1 := by
    intro e
    apply hc
    exact congrArg Prod.fst (one (c,q.2) ((columns c q.1 e q.2).trans hq))
  let p : Fin 3 := if q.2 = 0 then 1 else 0
  have hp : p ≠ q.2 := by
    by_cases e : q.2 = 0
    · simp [p,e]
    · simpa [p,e] using Ne.symm e
  have hx : U (q.1,p) ≠ x := fun e => hp (congrArg Prod.snd (one _ e))
  obtain ⟨A,hA⟩ := hmin q.1
  let b := A (U (q.1,p)) != (target d (q.1,p) % 2 == 1)
  let B (i : Fin N) := if i = x then (!b) != (target d q % 2 == 1) else A i
  apply hbad B
  intro c
  by_cases h : c = q.1
  · subst c
    apply mixed_of_ne _ q.2 p
    have sq : (q.1,q.2) = q := Prod.eta _
    have hBq : (B (U q) != (target d q % 2 == 1)) = !b := by
      simp only [B, hq, ite_eq_left rfl, toggle]
    have hBp : (B (U (q.1,p)) != (target d (q.1,p) % 2 == 1)) = b := by
      simp only [B, ite_eq_right hx, b]
    change (B (U (q.1,q.2)) != (target d (q.1,q.2) % 2 == 1)) ≠
      (B (U (q.1,p)) != (target d (q.1,p) % 2 == 1))
    rw [sq,hBq,hBp]
    cases b <;> decide
  · unfold Sat
    have e (p : Fin 3) : B (U (c,p)) = A (U (c,p)) := by
      have hn : U (c,p) ≠ x := fun e => h (congrArg Prod.fst (one _ e))
      simp [B, hn]
    simpa only [Sat,e] using hA c (hback _ h)

theorem impossible (F : List (List ℕ)) (f : ℕ → ℕ)
    (bound : F.length ≤ 19)
    (inside : ∀ c < F.length, ∀ p < (F.getD c []).length, (F.getD c []).getD p 0 / 2 < F.length)
    (occurs : ∀ v < F.length, ∃ c < F.length, ∃ p < (F.getD c []).length, (F.getD c []).getD p 0 / 2 = v)
    (hbad : ¬ ∃ A : ℕ → Bool, ∀ c < F.length, nae F A c)
    (hmin : ∀ c < F.length, ∃ A : ℕ → Bool, ∀ d < F.length, d ≠ c → nae F A d)
    (mapping : ∀ c < F.length, ∃ d < orig.length, (F.getD c []).map (img f) = orig.getD d []) :
    False := by
  classical
  have hex (c : Fin F.length) : ∃ d : Fin 18, (F.getD c.val []).map (img f) = orig.getD d.val [] := by
    obtain ⟨d,hd,he⟩ := mapping c.val c.isLt
    exact ⟨⟨d,hd⟩,he⟩
  let dest (c : Fin F.length) := Classical.choose (hex c)
  have hs (c : Fin F.length) : (F.getD c.val []).map (img f) = orig.getD (dest c).val [] :=
    Classical.choose_spec (hex c)
  have surj := count_source dest hs hbad
  have ge : 18 ≤ F.length := by simpa using Fintype.card_le_of_surjective dest surj
  obtain ⟨d,back,ontoBack,hback,h18⟩ := cover_source ⟨ge,bound⟩ dest surj
  have him (c : Fin 19) : (F.getD (back c).val []).map (img f) =
      orig.getD (rowOf d c).val [] := by
    simpa only [hback] using hs (back c)
  have hw (c : Fin 19) : (F.getD (back c).val []).length = 3 := by
    rw [← width (rowOf d c), ← him c, List.length_map]
  let code (q : Spot) := (F.getD (back q.1).val []).getD q.2.val 0
  let U (q : Spot) : Fin F.length := ⟨code q / 2,
    inside _ (back q.1).isLt _ ((hw q.1).symm ▸ q.2.isLt)⟩
  let fib (v : Fin F.length) : Fin 17 := Fin.ofNat _ (f v.val / 2)
  have hlay (q : Spot) : img f (code q) = target d q := by
    unfold code target original
    rw [← him, map_getD _ _ _ ((hw q.1).symm ▸ q.2.isLt)]
  have hfib (q) : fib (U q) = variableOf d q := by
    have e : f (code q / 2) / 2 = target d q / 2 := by rw [← hlay, img_var]
    apply Fin.ext
    change (f (code q / 2) / 2) % 17 = target d q / 2
    have h : target d q / 2 < 17 := target_bound _ _
    rw [e, Nat.mod_eq_of_lt h]
  have ontoU : Function.Surjective U := by
    intro a
    obtain ⟨c,hc,p,hp,he⟩ := occurs a.val a.isLt
    obtain ⟨j,hj⟩ := ontoBack ⟨c,hc⟩
    have w : (F.getD c []).length = 3 := by simpa only [hj] using hw j
    refine ⟨(j,⟨p,w ▸ hp⟩), ?_⟩
    exact Fin.ext (by simpa only [U, code, hj] using he)
  have cols (c c') (he : back c = back c') (p : Fin 3) : U (c,p) = U (c',p) := by
    exact Fin.ext (by simp [U,code,he])
  have normalize (A : ℕ → Bool) (q : Spot) :
      value A (code q) = ((A (U q).val != (f (U q).val % 2 == 1)) != (target d q % 2 == 1)) := by
    have eqA : (fun i => (A i != (f i % 2 == 1)) != (f i % 2 == 1)) = A := by
      funext i
      exact toggle _ _
    have e := relabel_value f (fun i => A i != (f i % 2 == 1)) (code q)
    rw [eqA, hlay] at e
    exact e
  have badU : Bad d U := by
    intro A good
    let B (i : ℕ) : Bool := if h : i < F.length then A ⟨i,h⟩ != (f i % 2 == 1) else false
    have ident (q : Spot) : value B (code q) = (A (U q) != (target d q % 2 == 1)) := by
      rw [normalize]
      have e : (U q).val < F.length := (U q).isLt
      simp only [B,dite_eq_left e,toggle]
    apply hbad
    refine ⟨B, ?_⟩
    intro c hc
    obtain ⟨j,hj⟩ := ontoBack ⟨c,hc⟩
    have hbackc : (back j).val = c := congrArg Fin.val hj
    have w : (F.getD c []).length = 3 := by rw [← hbackc]; exact hw j
    obtain ⟨p,q,hneq⟩ := ne_of_mixed (good j)
    refine ⟨p.val, ?_, q.val, ?_, ?_⟩
    · rw [w]; exact p.isLt
    · rw [w]; exact q.isLt
    · intro e
      apply hneq
      exact (ident (j,p)).symm.trans
        ((show value B (code (j,p)) = value B (code (j,q)) by
          simpa only [code,hbackc] using e).trans (ident (j,q)))
  have minU (c : Fin 19) : ∃ A, ∀ c', back c' ≠ back c → Sat d U A c' := by
    obtain ⟨A, hs⟩ := hmin (back c).val (back c).isLt
    refine ⟨fun i => A i.val != (f i.val % 2 == 1), ?_⟩
    intro b hbc
    have neq : (back b).val ≠ (back c).val := fun h => hbc (Fin.ext h)
    obtain ⟨p,hp,q,hq,hs⟩ := hs (back b).val (back b).isLt neq
    let px : Fin 3 := ⟨p,hw b ▸ hp⟩
    let qx : Fin 3 := ⟨q,hw b ▸ hq⟩
    exact mixed_of_ne _ px qx (fun e => hs ((normalize A (b,px)).trans (e.trans (normalize A (b,qx)).symm)))
  obtain ⟨h19,hd5⟩ := compress d U fib hfib badU (repeated back hfib badU ontoU cols minU)
  exact Nat.not_le_of_lt (by decide : 17 < 18) (ge.trans (hd5 (h18 (le_antisymm h19 ge))))

end PEqualNP.Outside.L_lib_26098_aux

theorem PEqualNP.Outside.L_lib_26098 :
    ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 19 := by
  intro Cl hCl
  change Cl = PEqualNP.Outside.L_lib_26098_aux.orig at hCl
  subst Cl
  dsimp only
  rintro ⟨F,f,⟨⟨inside, occurs⟩,bad,minl,mapping⟩,bound⟩
  exact PEqualNP.Outside.L_lib_26098_aux.impossible F f bound inside occurs bad minl mapping
