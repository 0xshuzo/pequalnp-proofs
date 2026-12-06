import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28516_aux

abbrev Lit := ℕ × Bool
abbrev Clause := List Lit
abbrev Step := ℕ × ℕ × ℕ

def Close (R : Finset Lit → Prop) : Prop :=
  ∀ (a b : Finset Lit) (x : ℕ), R a → R b → (x,true) ∈ a → (x,false) ∈ b →
    (¬ ∃ y : ℕ, (y,true) ∈ a.erase (x,true) ∪ b.erase (x,false) ∧
        (y,false) ∈ a.erase (x,true) ∪ b.erase (x,false)) →
    (a.erase (x,true) ∪ b.erase (x,false)).card ≤ 6 →
    R (a.erase (x,true) ∪ b.erase (x,false))

def cut (a b : Clause) (x : ℕ) : Clause :=
  ((a.filter (· != (x,true))) ++ (b.filter (· != (x,false)))).dedup

theorem cut_set (a b : Clause) (x : ℕ) :
    (cut a b x).toFinset = a.toFinset.erase (x,true) ∪ b.toFinset.erase (x,false) := by
  ext p
  simp [cut, and_comm]

def valid (a b c : Clause) (x : ℕ) : Prop :=
  (x,true) ∈ a ∧ (x,false) ∈ b ∧ c.length ≤ 6 ∧ ∀ p ∈ c, (p.1,!p.2) ∉ c

instance (a b c : Clause) (x : ℕ) : Decidable (valid a b c x) := by
  unfold valid
  infer_instance

def verify (bank : ℕ → Clause) (n : ℕ) : List Step → Bool
  | [] => true
  | (i,j,x) :: rest =>
    let a := bank i
    let b := bank j
    let d := bank n
    decide (i < n ∧ j < n ∧ valid a b d x ∧ cut a b x = d) &&
      verify bank (n+1) rest

theorem resolve (R : Finset Lit → Prop) (hr : Close R) (a b d : Clause) (x : ℕ)
    (ha : R a.toFinset) (hb : R b.toFinset)
    (ok : valid a b d x ∧ cut a b x = d) : R d.toFinset := by
  obtain ⟨⟨hp,hn,hw,ht⟩,rfl⟩ := ok
  rw [cut_set]
  apply hr _ _ x ha hb (by simpa using hp) (by simpa using hn)
  · rw [← cut_set]
    rintro ⟨y,h1,h2⟩
    exact ht (y,true) (by simpa using h1) (by simpa using h2)
  · rw [← cut_set]
    exact (List.toFinset_card_le _).trans hw

def Known (R : Finset Lit → Prop) (bank : ℕ → Clause) (n : ℕ) :=
  ∀ i < n, R (bank i).toFinset

theorem advance (R : Finset Lit → Prop) (hr : Close R) (bank : ℕ → Clause)
    (steps : List Step) (n : ℕ) (known : Known R bank n)
    (ok : verify bank n steps = true) : Known R bank (n + steps.length) := by
  induction steps generalizing n with
  | nil => exact known
  | cons step rest ih =>
    obtain ⟨i,j,x⟩ := step
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hi,hj,hv⟩,ht⟩ := ok
    have next : Known R bank (n+1) := by
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk | rfl
      · exact known k hk
      · exact resolve R hr _ _ _ x (known i hi) (known j hj) hv
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1) next ht

def graph : List (List ℕ) :=
  (List.range (6 * 12)).map (fun v =>
    ((v / 12) * 12 + (v % 12 + 1) % 12) ::
      ((if (v % 12) % 2 = 0 ∧ v / 12 + 1 < 6 then [v + 12] else []) ++
       (if (v % 12) % 2 = 1 ∧ 1 ≤ v / 12 then [v - 12] else [])))

def row (v : ℕ) (s : Bool) : Clause := (v,!s) :: (graph.getD v []).map (fun y => (y,s))
def inputs : List Clause := [[(0,true)],[(6,false)]] ++
  (List.range graph.length).map (fun v => row v true) ++
  (List.range graph.length).map (fun v => row v false)

def table0 : Array Clause := #[
  [(1,true), (12,true)],
  [(1,true), (13,true), (24,true)],
  [(1,true), (13,true), (25,true), (36,true)],
  [(1,true), (13,true), (25,true), (37,true), (48,true)],
  [(1,true), (13,true), (25,true), (37,true), (49,true), (60,true)],
  [(1,true), (13,true), (25,true), (37,true), (49,true), (61,true)],
  [(1,true), (13,true), (25,true), (37,true), (62,true), (49,true)],
  [(1,true), (13,true), (25,true), (62,true), (50,true), (37,true)],
  [(1,true), (13,true), (62,true), (50,true), (38,true), (25,true)],
  [(1,true), (62,true), (50,true), (38,true), (26,true), (13,true)],
  [(62,true), (50,true), (38,true), (26,true), (14,true), (1,true)],
  [(62,true), (50,true), (38,true), (26,true), (14,true), (2,true)],
  [(62,true), (50,true), (38,true), (26,true), (3,true), (14,true)],
  [(62,true), (50,true), (38,true), (3,true), (15,true), (26,true)],
  [(62,true), (50,true), (3,true), (15,true), (27,true), (38,true)],
  [(62,true), (3,true), (15,true), (27,true), (39,true), (50,true)],
  [(3,true), (15,true), (27,true), (39,true), (51,true), (62,true)],
  [(3,true), (15,true), (27,true), (39,true), (51,true), (63,true)],
  [(3,true), (15,true), (27,true), (39,true), (64,true), (51,true)],
  [(3,true), (15,true), (27,true), (64,true), (52,true), (39,true)],
  [(3,true), (15,true), (64,true), (52,true), (40,true), (27,true)],
  [(3,true), (64,true), (52,true), (40,true), (28,true), (15,true)],
  [(64,true), (52,true), (40,true), (28,true), (16,true), (3,true)],
  [(64,true), (52,true), (40,true), (28,true), (16,true), (4,true)]]
def table1 : Array Clause := #[
  [(64,true), (52,true), (40,true), (28,true), (5,true), (16,true)],
  [(64,true), (52,true), (40,true), (5,true), (17,true), (28,true)],
  [(64,true), (52,true), (5,true), (17,true), (29,true), (40,true)],
  [(64,true), (5,true), (17,true), (29,true), (41,true), (52,true)],
  [(5,true), (17,true), (29,true), (41,true), (53,true), (64,true)],
  [(5,true), (17,true), (29,true), (41,true), (53,true), (65,true)],
  [(5,true), (17,true), (29,true), (41,true), (66,true), (53,true)],
  [(5,true), (17,true), (29,true), (66,true), (54,true), (41,true)],
  [(5,true), (17,true), (66,true), (54,true), (42,true), (29,true)],
  [(5,true), (66,true), (54,true), (42,true), (30,true), (17,true)],
  [(66,true), (54,true), (42,true), (30,true), (18,true), (5,true)],
  [(66,true), (54,true), (42,true), (30,true), (18,true), (6,true)],
  [(66,true), (54,true), (42,true), (30,true), (18,true)],
  [(7,false), (18,false)],
  [(19,false), (30,false), (7,false)],
  [(66,true), (54,true), (42,true), (19,true), (30,true)],
  [(66,true), (54,true), (42,true), (30,true), (7,false)],
  [(66,true), (54,true), (19,true), (31,true), (42,true)],
  [(66,true), (54,true), (42,true), (19,false), (7,false)],
  [(66,true), (54,true), (7,false), (31,true), (42,true)],
  [(31,false), (42,false), (19,false), (7,false)],
  [(43,false), (54,false), (31,false), (19,false), (7,false)],
  [(66,true), (19,true), (31,true), (43,true), (54,true)],
  [(66,true), (19,false), (7,false), (43,true), (54,true)]]
def table2 : Array Clause := #[
  [(66,true), (54,true), (31,false), (19,false), (7,false)],
  [(66,true), (7,false), (31,true), (43,true), (54,true)],
  [(19,true), (31,true), (43,true), (55,true), (66,true)],
  [(19,false), (7,false), (43,true), (55,true), (66,true)],
  [(31,false), (19,false), (7,false), (55,true), (66,true)],
  [(66,true), (43,false), (31,false), (19,false), (7,false)],
  [(7,false), (31,true), (43,true), (55,true), (66,true)],
  [(55,false), (66,false), (43,false), (31,false), (19,false), (7,false)],
  [(19,true), (31,true), (43,true), (55,true), (67,true)],
  [(19,false), (7,false), (43,true), (55,true), (67,true)],
  [(31,false), (19,false), (7,false), (55,true), (67,true)],
  [(55,false), (43,false), (31,false), (19,false), (7,false)],
  [(7,false), (31,true), (43,true), (55,true), (67,true)],
  [(19,true), (31,true), (43,true), (68,true), (55,true)],
  [(19,false), (7,false), (43,true), (68,true), (55,true)],
  [(31,false), (19,false), (7,false), (68,true), (55,true)],
  [(7,false), (31,true), (43,true), (68,true), (55,true)],
  [(19,true), (31,true), (68,true), (56,true), (43,true)],
  [(19,false), (7,false), (68,true), (56,true), (43,true)],
  [(68,true), (43,false), (31,false), (19,false), (7,false)],
  [(7,false), (31,true), (68,true), (56,true), (43,true)],
  [(56,false), (43,false), (31,false), (19,false), (7,false)],
  [(19,true), (68,true), (56,true), (44,true), (31,true)],
  [(56,true), (68,true), (31,false), (19,false), (7,false)]]
def table3 : Array Clause := #[
  [(7,false), (68,true), (56,true), (44,true), (31,true)],
  [(44,false), (68,true), (31,false), (19,false), (7,false)],
  [(44,false), (56,false), (31,false), (19,false), (7,false)],
  [(32,false), (56,true), (68,true), (19,false), (7,false)],
  [(32,false), (44,false), (68,true), (19,false), (7,false)],
  [(32,false), (44,false), (56,false), (19,false), (7,false)],
  [(68,true), (56,true), (44,true), (32,true), (19,true)],
  [(44,true), (56,true), (68,true), (19,false), (7,false)],
  [(32,true), (44,true), (56,true), (68,true), (7,false)],
  [(68,true), (56,true), (44,true), (32,true), (20,true), (7,true)],
  [(20,false), (32,false), (44,false), (68,true), (7,false)],
  [(20,false), (32,false), (44,false), (56,false), (7,false)],
  [(20,false), (44,true), (56,true), (68,true), (7,false)],
  [(20,false), (32,false), (56,true), (68,true), (7,false)],
  [(20,true), (32,true), (44,true), (56,true), (68,true)],
  [(8,false), (20,false), (32,false), (44,false), (68,true)],
  [(8,false), (20,false), (32,false), (44,false), (56,false)],
  [(8,false), (20,false), (44,true), (56,true), (68,true)],
  [(8,false), (20,false), (32,false), (56,true), (68,true)],
  [(9,false), (20,false), (32,false), (44,false), (68,true)],
  [(9,false), (20,false), (32,false), (44,false), (56,false)],
  [(9,false), (20,false), (44,true), (56,true), (68,true)],
  [(9,false), (20,false), (32,false), (56,true), (68,true)],
  [(44,true), (56,true), (68,true), (21,true), (32,true)]]
def table4 : Array Clause := #[
  [(32,true), (9,false), (44,true), (56,true), (68,true)],
  [(21,false), (9,false), (32,false), (44,false), (68,true)],
  [(21,false), (9,false), (32,false), (44,false), (56,false)],
  [(21,false), (9,false), (32,false), (56,true), (68,true)],
  [(33,false), (21,false), (9,false), (44,false), (68,true)],
  [(33,false), (21,false), (9,false), (44,false), (56,false)],
  [(56,true), (68,true), (21,true), (33,true), (44,true)],
  [(9,false), (56,true), (68,true), (33,true), (44,true)],
  [(44,true), (21,false), (9,false), (56,true), (68,true)],
  [(45,false), (33,false), (21,false), (9,false), (56,false)],
  [(68,true), (21,true), (33,true), (45,true), (56,true)],
  [(9,false), (68,true), (33,true), (45,true), (56,true)],
  [(21,false), (9,false), (68,true), (45,true), (56,true)],
  [(56,true), (33,false), (21,false), (9,false), (68,true)],
  [(21,true), (33,true), (45,true), (57,true), (68,true)],
  [(9,false), (33,true), (45,true), (57,true), (68,true)],
  [(21,false), (9,false), (45,true), (57,true), (68,true)],
  [(68,true), (45,false), (33,false), (21,false), (9,false)],
  [(33,false), (21,false), (9,false), (57,true), (68,true)],
  [(57,false), (68,false), (45,false), (33,false), (21,false), (9,false)],
  [(21,true), (33,true), (45,true), (57,true), (69,true)],
  [(9,false), (33,true), (45,true), (57,true), (69,true)],
  [(21,false), (9,false), (45,true), (57,true), (69,true)],
  [(57,false), (45,false), (33,false), (21,false), (9,false)]]
def table5 : Array Clause := #[
  [(33,false), (21,false), (9,false), (57,true), (69,true)],
  [(21,true), (33,true), (45,true), (70,true), (57,true)],
  [(9,false), (33,true), (45,true), (70,true), (57,true)],
  [(21,false), (9,false), (45,true), (70,true), (57,true)],
  [(33,false), (21,false), (9,false), (70,true), (57,true)],
  [(21,true), (33,true), (70,true), (58,true), (45,true)],
  [(9,false), (33,true), (70,true), (58,true), (45,true)],
  [(21,false), (9,false), (70,true), (58,true), (45,true)],
  [(70,true), (45,false), (33,false), (21,false), (9,false)],
  [(58,false), (45,false), (33,false), (21,false), (9,false)],
  [(21,true), (70,true), (58,true), (46,true), (33,true)],
  [(9,false), (70,true), (58,true), (46,true), (33,true)],
  [(58,true), (70,true), (33,false), (21,false), (9,false)],
  [(46,false), (70,true), (33,false), (21,false), (9,false)],
  [(46,false), (58,false), (33,false), (21,false), (9,false)],
  [(34,false), (46,false), (58,false), (21,false), (9,false)],
  [(34,false), (58,true), (70,true), (21,false), (9,false)],
  [(34,false), (46,false), (70,true), (21,false), (9,false)],
  [(70,true), (58,true), (46,true), (34,true), (21,true)],
  [(46,true), (58,true), (70,true), (21,false), (9,false)],
  [(34,true), (46,true), (58,true), (70,true), (9,false)],
  [(70,true), (58,true), (46,true), (34,true), (22,true), (9,true)],
  [(22,false), (34,false), (46,false), (58,false), (9,false)],
  [(22,false), (34,false), (58,true), (70,true), (9,false)]]
def table6 : Array Clause := #[
  [(22,false), (34,false), (46,false), (70,true), (9,false)],
  [(22,false), (46,true), (58,true), (70,true), (9,false)],
  [(22,true), (34,true), (46,true), (58,true), (70,true)],
  [(10,false), (22,false), (34,false), (46,false), (58,false)],
  [(10,false), (22,false), (34,false), (58,true), (70,true)],
  [(10,false), (22,false), (34,false), (46,false), (70,true)],
  [(10,false), (22,false), (46,true), (58,true), (70,true)],
  [(11,false), (22,false), (34,false), (46,false), (58,false)],
  [(11,false), (22,false), (34,false), (58,true), (70,true)],
  [(11,false), (22,false), (34,false), (46,false), (70,true)],
  [(11,false), (22,false), (46,true), (58,true), (70,true)],
  [(46,true), (58,true), (70,true), (23,true), (34,true)],
  [(34,true), (11,false), (46,true), (58,true), (70,true)],
  [(23,false), (11,false), (34,false), (46,false), (58,false)],
  [(23,false), (11,false), (34,false), (58,true), (70,true)],
  [(23,false), (11,false), (34,false), (46,false), (70,true)],
  [(35,false), (23,false), (11,false), (46,false), (58,false)],
  [(35,false), (23,false), (11,false), (46,false), (70,true)],
  [(58,true), (70,true), (23,true), (35,true), (46,true)],
  [(11,false), (58,true), (70,true), (35,true), (46,true)],
  [(46,true), (23,false), (11,false), (58,true), (70,true)],
  [(11,false), (70,true), (35,true), (47,true), (58,true)],
  [(23,false), (11,false), (70,true), (47,true), (58,true)],
  [(58,true), (35,false), (23,false), (11,false), (70,true)]]
def table7 : Array Clause := #[
  [(47,false), (35,false), (23,false), (11,false), (58,false)],
  [(70,true), (23,true), (35,true), (47,true), (58,true)],
  [(11,false), (35,true), (47,true), (59,true), (70,true)],
  [(23,false), (11,false), (47,true), (59,true), (70,true)],
  [(70,true), (47,false), (35,false), (23,false), (11,false)],
  [(35,false), (23,false), (11,false), (59,true), (70,true)],
  [(23,true), (35,true), (47,true), (59,true), (70,true)],
  [(59,false), (70,false), (47,false), (35,false), (23,false), (11,false)],
  [(11,false), (35,true), (47,true), (59,true), (71,true)],
  [(23,false), (11,false), (47,true), (59,true), (71,true)],
  [(59,false), (47,false), (35,false), (23,false), (11,false)],
  [(35,false), (23,false), (11,false), (59,true), (71,true)],
  [(23,true), (35,true), (47,true), (59,true), (71,true)],
  [(11,false), (35,true), (47,true), (60,true), (59,true)],
  [(23,false), (11,false), (47,true), (60,true), (59,true)],
  [(35,false), (23,false), (11,false), (60,true), (59,true)],
  [(23,true), (35,true), (47,true), (60,true), (59,true)],
  [(11,false), (35,true), (60,true), (48,true), (47,true)],
  [(23,false), (11,false), (60,true), (48,true), (47,true)],
  [(60,true), (47,false), (35,false), (23,false), (11,false)],
  [(23,true), (35,true), (60,true), (48,true), (47,true)],
  [(48,false), (47,false), (35,false), (23,false), (11,false)],
  [(36,false), (60,true), (35,false), (23,false), (11,false)],
  [(36,false), (48,false), (35,false), (23,false), (11,false)]]
def table8 : Array Clause := #[
  [(11,false), (60,true), (48,true), (36,true), (35,true)],
  [(48,true), (60,true), (35,false), (23,false), (11,false)],
  [(23,true), (60,true), (48,true), (36,true), (35,true)],
  [(60,true), (48,true), (36,true), (24,true), (23,true)],
  [(24,false), (48,true), (60,true), (23,false), (11,false)],
  [(24,false), (36,false), (60,true), (23,false), (11,false)],
  [(24,false), (36,false), (48,false), (23,false), (11,false)],
  [(36,true), (48,true), (60,true), (23,false), (11,false)],
  [(24,true), (36,true), (48,true), (60,true), (11,false)],
  [(12,false), (24,false), (48,true), (60,true), (11,false)],
  [(12,false), (24,false), (36,false), (60,true), (11,false)],
  [(12,false), (24,false), (36,false), (48,false), (11,false)],
  [(12,false), (36,true), (48,true), (60,true), (11,false)],
  [(0,false), (24,true), (36,true), (48,true), (60,true)],
  [(0,false), (12,false), (24,false), (48,true), (60,true)],
  [(0,false), (12,false), (24,false), (36,false), (60,true)],
  [(0,false), (12,false), (24,false), (36,false), (48,false)],
  [(0,false), (12,false), (36,true), (48,true), (60,true)],
  [(24,true), (36,true), (48,true), (60,true)],
  [(12,false), (24,false), (48,true), (60,true)],
  [(12,false), (24,false), (36,false), (60,true)],
  [(12,false), (24,false), (36,false), (48,false)],
  [(12,false), (36,true), (48,true), (60,true)],
  [(1,true), (24,false), (48,true), (60,true)]]
def table9 : Array Clause := #[
  [(1,true), (24,false), (36,false), (60,true)],
  [(1,true), (24,false), (36,false), (48,false)],
  [(1,true), (36,true), (48,true), (60,true)],
  [(13,false), (24,false), (48,true), (60,true)],
  [(13,false), (24,false), (36,false), (60,true)],
  [(13,false), (24,false), (36,false), (48,false)],
  [(48,true), (60,true), (25,true), (36,true)],
  [(36,true), (13,false), (48,true), (60,true)],
  [(13,true), (1,true), (48,true), (60,true)],
  [(13,true), (1,true), (36,false), (60,true)],
  [(13,true), (1,true), (36,false), (48,false)],
  [(25,false), (1,true), (36,false), (60,true)],
  [(25,false), (1,true), (36,false), (48,false)],
  [(25,false), (13,false), (36,false), (60,true)],
  [(25,false), (13,false), (36,false), (48,false)],
  [(48,true), (25,false), (13,false), (60,true)],
  [(13,false), (60,true), (37,true), (48,true)],
  [(37,false), (13,true), (1,true), (48,false)],
  [(37,false), (25,false), (1,true), (48,false)],
  [(37,false), (25,false), (13,false), (48,false)],
  [(25,true), (13,true), (1,true), (60,true)],
  [(25,true), (13,true), (1,true), (48,false)],
  [(48,true), (25,false), (1,true), (60,true)],
  [(1,true), (60,true), (37,true), (48,true)]]
def table10 : Array Clause := #[
  [(60,true), (25,true), (37,true), (48,true)],
  [(13,true), (1,true), (49,true), (60,true)],
  [(60,true), (37,false), (13,true), (1,true)],
  [(49,false), (60,false), (37,false), (13,true), (1,true)],
  [(49,false), (60,false), (37,false), (25,false), (1,true)],
  [(49,false), (60,false), (37,false), (25,false), (13,false)],
  [(49,false), (60,false), (25,true), (13,true), (1,true)],
  [(25,false), (13,false), (49,true), (60,true)],
  [(60,true), (37,false), (25,false), (13,false)],
  [(13,false), (37,true), (49,true), (60,true)],
  [(37,true), (25,true), (13,true), (1,true)],
  [(25,false), (1,true), (49,true), (60,true)],
  [(60,true), (37,false), (25,false), (1,true)],
  [(25,true), (37,true), (49,true), (60,true)],
  [(1,true), (37,true), (49,true), (60,true)],
  [(49,false), (37,false), (25,false), (13,false)],
  [(13,false), (37,true), (49,true), (61,true)],
  [(25,false), (1,true), (49,true), (61,true)],
  [(49,false), (37,false), (25,false), (1,true)],
  [(25,true), (37,true), (49,true), (61,true)],
  [(1,true), (37,true), (49,true), (61,true)],
  [(49,false), (25,true), (13,true), (1,true)],
  [(13,true), (1,true), (49,true), (61,true)],
  [(49,false), (37,false), (13,true), (1,true)]]
def table11 : Array Clause := #[
  [(25,false), (13,false), (49,true), (61,true)],
  [(13,false), (37,true), (62,true), (49,true)],
  [(25,false), (1,true), (62,true), (49,true)],
  [(25,true), (37,true), (62,true), (49,true)],
  [(1,true), (37,true), (62,true), (49,true)],
  [(13,true), (1,true), (62,true), (49,true)],
  [(25,false), (13,false), (62,true), (49,true)],
  [(62,true), (25,true), (13,true), (1,true)],
  [(62,true), (37,false), (13,true), (1,true)],
  [(62,true), (37,false), (25,false), (13,false)],
  [(50,false), (37,false), (25,false), (13,false)],
  [(50,false), (37,false), (25,false), (1,true)],
  [(50,false), (37,false), (13,true), (1,true)],
  [(13,false), (62,true), (50,true), (37,true)],
  [(62,true), (37,false), (25,false), (1,true)],
  [(25,true), (62,true), (50,true), (37,true)],
  [(1,true), (62,true), (50,true), (37,true)],
  [(25,true), (50,false), (13,true), (1,true)],
  [(13,true), (1,true), (38,true), (25,true)],
  [(50,true), (62,true), (25,false), (13,false)],
  [(62,true), (50,true), (38,true), (25,true)],
  [(50,true), (62,true), (13,true), (1,true)],
  [(50,true), (62,true), (25,false), (1,true)],
  [(38,false), (62,true), (25,false), (13,false)]]
def table12 : Array Clause := #[
  [(38,false), (50,false), (25,false), (13,false)],
  [(38,false), (50,false), (25,false), (1,true)],
  [(38,false), (62,true), (25,false), (1,true)],
  [(62,true), (1,true), (26,true), (13,true)],
  [(13,true), (38,false), (62,true), (1,true)],
  [(50,false), (1,true), (26,true), (13,true)],
  [(13,true), (38,false), (50,false), (1,true)],
  [(1,true), (38,true), (26,true), (13,true)],
  [(38,true), (50,true), (62,true), (13,false)],
  [(62,true), (50,true), (38,true), (26,true), (13,true)],
  [(38,true), (50,true), (62,true), (1,true)],
  [(26,false), (50,true), (62,true), (13,false)],
  [(26,false), (38,false), (62,true), (13,false)],
  [(26,false), (38,false), (50,false), (13,false)],
  [(50,false), (26,true), (14,true), (1,true)],
  [(1,true), (26,false), (38,false), (50,false)],
  [(38,false), (50,false), (14,true), (1,true)],
  [(38,true), (26,true), (14,true), (1,true)],
  [(26,true), (38,true), (50,true), (62,true)],
  [(14,false), (1,false), (38,true), (50,true), (62,true)],
  [(14,false), (1,false), (26,false), (50,true), (62,true)],
  [(14,false), (1,false), (26,false), (38,false), (62,true)],
  [(14,false), (1,false), (26,false), (38,false), (50,false)],
  [(1,true), (26,false), (50,true), (62,true)]]
def table13 : Array Clause := #[
  [(50,true), (62,true), (14,true), (1,true)],
  [(62,true), (26,true), (14,true), (1,true)],
  [(1,true), (26,false), (38,false), (62,true)],
  [(38,false), (62,true), (14,true), (1,true)],
  [(14,false), (38,true), (50,true), (62,true)],
  [(50,false), (26,true), (14,true), (2,true)],
  [(14,false), (26,false), (38,false), (50,false)],
  [(38,false), (50,false), (14,true), (2,true)],
  [(38,true), (26,true), (14,true), (2,true)],
  [(14,false), (26,false), (50,true), (62,true)],
  [(50,true), (62,true), (14,true), (2,true)],
  [(62,true), (26,true), (14,true), (2,true)],
  [(14,false), (26,false), (38,false), (62,true)],
  [(38,false), (62,true), (14,true), (2,true)],
  [(38,false), (50,false), (3,true), (14,true)],
  [(38,true), (26,true), (3,true), (14,true)],
  [(50,true), (62,true), (3,true), (14,true)],
  [(62,true), (26,true), (3,true), (14,true)],
  [(38,false), (62,true), (3,true), (14,true)],
  [(50,false), (26,true), (3,true), (14,true)],
  [(3,true), (26,false), (38,false), (50,false)],
  [(38,true), (3,true), (15,true), (26,true)],
  [(3,true), (26,false), (50,true), (62,true)],
  [(3,true), (38,true), (50,true), (62,true)]]
def table14 : Array Clause := #[
  [(62,true), (3,true), (15,true), (26,true)],
  [(3,true), (26,false), (38,false), (62,true)],
  [(50,false), (3,true), (15,true), (26,true)],
  [(15,false), (26,false), (38,false), (50,false)],
  [(15,false), (26,false), (50,true), (62,true)],
  [(15,false), (26,false), (38,false), (62,true)],
  [(50,true), (62,true), (27,true), (38,true)],
  [(38,true), (15,false), (50,true), (62,true)],
  [(3,true), (15,true), (27,true), (38,true)],
  [(15,true), (3,true), (50,true), (62,true)],
  [(15,true), (3,true), (38,false), (62,true)],
  [(15,true), (3,true), (38,false), (50,false)],
  [(27,false), (3,true), (38,false), (50,false)],
  [(27,false), (3,true), (38,false), (62,true)],
  [(27,false), (15,false), (38,false), (50,false)],
  [(27,false), (15,false), (38,false), (62,true)],
  [(27,true), (15,true), (3,true), (62,true)],
  [(27,true), (15,true), (3,true), (50,false)],
  [(3,true), (15,true), (27,true), (39,true), (50,true)],
  [(39,false), (15,true), (3,true), (50,false)],
  [(39,false), (27,false), (3,true), (50,false)],
  [(39,false), (27,false), (15,false), (50,false)],
  [(50,true), (27,false), (3,true), (62,true)],
  [(3,true), (62,true), (39,true), (50,true)]]
def table15 : Array Clause := #[
  [(62,true), (27,true), (39,true), (50,true)],
  [(50,true), (27,false), (15,false), (62,true)],
  [(15,false), (62,true), (39,true), (50,true)],
  [(15,true), (3,true), (51,true), (62,true)],
  [(62,true), (39,false), (15,true), (3,true)],
  [(51,false), (62,false), (27,true), (15,true), (3,true)],
  [(51,false), (62,false), (39,false), (15,true), (3,true)],
  [(51,false), (62,false), (39,false), (27,false), (3,true)],
  [(51,false), (62,false), (39,false), (27,false), (15,false)],
  [(39,true), (27,true), (15,true), (3,true)],
  [(27,false), (3,true), (51,true), (62,true)],
  [(62,true), (39,false), (27,false), (3,true)],
  [(3,true), (39,true), (51,true), (62,true)],
  [(27,true), (39,true), (51,true), (62,true)],
  [(27,false), (15,false), (51,true), (62,true)],
  [(62,true), (39,false), (27,false), (15,false)],
  [(15,false), (39,true), (51,true), (62,true)],
  [(3,true), (39,true), (51,true), (63,true)],
  [(27,true), (39,true), (51,true), (63,true)],
  [(27,false), (15,false), (51,true), (63,true)],
  [(51,false), (39,false), (27,false), (15,false)],
  [(15,false), (39,true), (51,true), (63,true)],
  [(51,false), (27,true), (15,true), (3,true)],
  [(15,true), (3,true), (51,true), (63,true)]]
def table16 : Array Clause := #[
  [(51,false), (39,false), (15,true), (3,true)],
  [(27,false), (3,true), (51,true), (63,true)],
  [(51,false), (39,false), (27,false), (3,true)],
  [(3,true), (39,true), (64,true), (51,true)],
  [(27,true), (39,true), (64,true), (51,true)],
  [(27,false), (15,false), (64,true), (51,true)],
  [(15,false), (39,true), (64,true), (51,true)],
  [(15,true), (3,true), (64,true), (51,true)],
  [(27,false), (3,true), (64,true), (51,true)],
  [(52,false), (39,false), (27,false), (15,false)],
  [(52,false), (39,false), (15,true), (3,true)],
  [(52,false), (39,false), (27,false), (3,true)],
  [(3,true), (64,true), (52,true), (39,true)],
  [(27,true), (64,true), (52,true), (39,true)],
  [(64,true), (39,false), (27,false), (15,false)],
  [(15,false), (64,true), (52,true), (39,true)],
  [(64,true), (27,true), (15,true), (3,true)],
  [(64,true), (39,false), (15,true), (3,true)],
  [(64,true), (39,false), (27,false), (3,true)],
  [(52,true), (64,true), (15,true), (3,true)],
  [(52,true), (64,true), (27,false), (3,true)],
  [(64,true), (52,true), (40,true), (27,true)],
  [(52,true), (64,true), (27,false), (15,false)],
  [(40,false), (52,false), (27,false), (3,true)]]
def table17 : Array Clause := #[
  [(40,false), (64,true), (27,false), (15,false)],
  [(40,false), (64,true), (27,false), (3,true)],
  [(40,false), (52,false), (27,false), (15,false)],
  [(15,true), (3,true), (40,true), (27,true)],
  [(27,true), (52,false), (15,true), (3,true)],
  [(15,true), (40,false), (64,true), (3,true)],
  [(64,true), (3,true), (28,true), (15,true)],
  [(40,true), (52,true), (64,true), (3,true)],
  [(40,true), (52,true), (64,true), (15,false)],
  [(64,true), (52,true), (40,true), (28,true), (15,true)],
  [(3,true), (40,true), (28,true), (15,true)],
  [(15,true), (40,false), (52,false), (3,true)],
  [(52,false), (3,true), (28,true), (15,true)],
  [(28,false), (52,true), (64,true), (15,false)],
  [(28,false), (40,false), (64,true), (15,false)],
  [(28,false), (40,false), (52,false), (15,false)],
  [(16,false), (3,false), (28,false), (52,true), (64,true)],
  [(16,false), (3,false), (28,false), (40,false), (64,true)],
  [(16,false), (3,false), (28,false), (40,false), (52,false)],
  [(16,false), (3,false), (40,true), (52,true), (64,true)],
  [(3,true), (28,false), (52,true), (64,true)],
  [(52,true), (64,true), (16,true), (3,true)],
  [(40,false), (64,true), (16,true), (3,true)],
  [(3,true), (28,false), (40,false), (64,true)]]
def table18 : Array Clause := #[
  [(64,true), (28,true), (16,true), (3,true)],
  [(28,true), (40,true), (52,true), (64,true)],
  [(40,true), (28,true), (16,true), (3,true)],
  [(40,false), (52,false), (16,true), (3,true)],
  [(3,true), (28,false), (40,false), (52,false)],
  [(52,false), (28,true), (16,true), (3,true)],
  [(16,false), (28,false), (52,true), (64,true)],
  [(52,true), (64,true), (16,true), (4,true)],
  [(40,false), (64,true), (16,true), (4,true)],
  [(16,false), (28,false), (40,false), (64,true)],
  [(64,true), (28,true), (16,true), (4,true)],
  [(40,true), (28,true), (16,true), (4,true)],
  [(40,false), (52,false), (16,true), (4,true)],
  [(16,false), (28,false), (40,false), (52,false)],
  [(52,false), (28,true), (16,true), (4,true)],
  [(16,false), (40,true), (52,true), (64,true)],
  [(52,true), (64,true), (5,true), (16,true)],
  [(40,false), (64,true), (5,true), (16,true)],
  [(64,true), (28,true), (5,true), (16,true)],
  [(40,true), (28,true), (5,true), (16,true)],
  [(40,false), (52,false), (5,true), (16,true)],
  [(52,false), (28,true), (5,true), (16,true)],
  [(5,true), (28,false), (52,true), (64,true)],
  [(5,true), (40,true), (52,true), (64,true)]]
def table19 : Array Clause := #[
  [(5,true), (28,false), (40,false), (64,true)],
  [(64,true), (5,true), (17,true), (28,true)],
  [(40,true), (5,true), (17,true), (28,true)],
  [(5,true), (28,false), (40,false), (52,false)],
  [(52,false), (5,true), (17,true), (28,true)],
  [(17,false), (28,false), (52,true), (64,true)],
  [(17,false), (28,false), (40,false), (64,true)],
  [(17,false), (28,false), (40,false), (52,false)],
  [(40,true), (17,false), (52,true), (64,true)],
  [(52,true), (64,true), (29,true), (40,true)],
  [(17,true), (5,true), (52,true), (64,true)],
  [(17,true), (5,true), (40,false), (64,true)],
  [(5,true), (17,true), (29,true), (40,true)],
  [(17,true), (5,true), (40,false), (52,false)],
  [(29,false), (5,true), (40,false), (64,true)],
  [(29,false), (5,true), (40,false), (52,false)],
  [(29,false), (17,false), (40,false), (64,true)],
  [(29,false), (17,false), (40,false), (52,false)],
  [(5,true), (64,true), (41,true), (52,true)],
  [(52,true), (29,false), (5,true), (64,true)],
  [(41,false), (29,false), (17,false), (52,false)],
  [(41,false), (17,true), (5,true), (52,false)],
  [(41,false), (29,false), (5,true), (52,false)],
  [(52,true), (29,false), (17,false), (64,true)]]
def table20 : Array Clause := #[
  [(17,false), (64,true), (41,true), (52,true)],
  [(64,true), (29,true), (41,true), (52,true)],
  [(5,true), (17,true), (29,true), (41,true), (52,true)],
  [(29,true), (17,true), (5,true), (64,true)],
  [(29,true), (17,true), (5,true), (52,false)],
  [(5,true), (41,true), (53,true), (64,true)],
  [(29,false), (5,true), (53,true), (64,true)],
  [(64,true), (41,false), (29,false), (5,true)],
  [(64,true), (41,false), (29,false), (17,false)],
  [(29,false), (17,false), (53,true), (64,true)],
  [(17,false), (41,true), (53,true), (64,true)],
  [(29,true), (41,true), (53,true), (64,true)],
  [(41,true), (29,true), (17,true), (5,true)],
  [(53,false), (64,false), (41,false), (29,false), (17,false)],
  [(53,false), (64,false), (41,false), (17,true), (5,true)],
  [(53,false), (64,false), (41,false), (29,false), (5,true)],
  [(53,false), (64,false), (29,true), (17,true), (5,true)],
  [(64,true), (41,false), (17,true), (5,true)],
  [(17,true), (5,true), (53,true), (64,true)],
  [(53,false), (41,false), (17,true), (5,true)],
  [(17,true), (5,true), (53,true), (65,true)],
  [(53,false), (29,true), (17,true), (5,true)],
  [(5,true), (41,true), (53,true), (65,true)],
  [(29,false), (5,true), (53,true), (65,true)]]
def table21 : Array Clause := #[
  [(53,false), (41,false), (29,false), (5,true)],
  [(53,false), (41,false), (29,false), (17,false)],
  [(29,false), (17,false), (53,true), (65,true)],
  [(17,false), (41,true), (53,true), (65,true)],
  [(29,true), (41,true), (53,true), (65,true)],
  [(17,true), (5,true), (66,true), (53,true)],
  [(5,true), (41,true), (66,true), (53,true)],
  [(29,false), (5,true), (66,true), (53,true)],
  [(29,false), (17,false), (66,true), (53,true)],
  [(17,false), (41,true), (66,true), (53,true)],
  [(29,true), (41,true), (66,true), (53,true)],
  [(54,false), (41,false), (17,true), (5,true)],
  [(54,false), (41,false), (29,false), (5,true)],
  [(54,false), (41,false), (29,false), (17,false)],
  [(66,true), (41,false), (17,true), (5,true)],
  [(66,true), (29,true), (17,true), (5,true)],
  [(5,true), (66,true), (54,true), (41,true)],
  [(66,true), (41,false), (29,false), (5,true)],
  [(66,true), (41,false), (29,false), (17,false)],
  [(17,false), (66,true), (54,true), (41,true)],
  [(29,true), (66,true), (54,true), (41,true)],
  [(54,true), (66,true), (29,false), (5,true)],
  [(54,true), (66,true), (17,true), (5,true)],
  [(54,true), (66,true), (29,false), (17,false)]]
def table22 : Array Clause := #[
  [(66,true), (54,true), (42,true), (29,true)],
  [(42,false), (66,true), (29,false), (5,true)],
  [(42,false), (66,true), (29,false), (17,false)],
  [(42,false), (54,false), (29,false), (5,true)],
  [(42,false), (54,false), (29,false), (17,false)],
  [(17,true), (5,true), (42,true), (29,true)],
  [(29,true), (54,false), (17,true), (5,true)],
  [(17,true), (42,false), (66,true), (5,true)],
  [(66,true), (5,true), (30,true), (17,true)],
  [(42,true), (54,true), (66,true), (5,true)],
  [(5,true), (42,true), (30,true), (17,true)],
  [(17,true), (42,false), (54,false), (5,true)],
  [(54,false), (5,true), (30,true), (17,true)],
  [(30,false), (54,true), (66,true), (17,false)],
  [(30,false), (42,false), (66,true), (17,false)],
  [(30,false), (42,false), (54,false), (17,false)],
  [(54,true), (66,true), (18,true), (5,true)],
  [(5,true), (30,false), (54,true), (66,true)],
  [(5,true), (30,false), (42,false), (66,true)],
  [(66,true), (30,true), (18,true), (5,true)],
  [(42,true), (30,true), (18,true), (5,true)],
  [(5,true), (30,false), (42,false), (54,false)],
  [(42,false), (54,false), (18,true), (5,true)],
  [(54,false), (30,true), (18,true), (5,true)]]
def table23 : Array Clause := #[
  [(54,true), (66,true), (18,true), (6,true)],
  [(30,false), (54,true), (66,true), (6,true)],
  [(30,false), (42,false), (66,true), (6,true)],
  [(66,true), (30,true), (18,true), (6,true)],
  [(42,true), (30,true), (18,true), (6,true)],
  [(30,false), (42,false), (54,false), (6,true)],
  [(42,false), (54,false), (18,true), (6,true)],
  [(54,false), (30,true), (18,true), (6,true)],
  [(42,true), (54,true), (66,true), (6,true)],
  [(42,true), (54,true), (66,true)],
  [(54,true), (66,true), (18,true)],
  [(30,false), (54,true), (66,true)],
  [(30,false), (42,false), (66,true)],
  [(66,true), (30,true), (18,true)],
  [(42,true), (30,true), (18,true)],
  [(30,false), (42,false), (54,false)],
  [(42,false), (54,false), (18,true)],
  [(54,false), (30,true), (18,true)],
  [(54,true), (66,true), (7,false)],
  [(66,true), (19,true), (30,true)],
  [(66,true), (30,true), (7,false)],
  [(42,true), (19,true), (30,true)],
  [(42,true), (30,true), (7,false)],
  [(42,false), (54,false), (7,false)]]
def table24 : Array Clause := #[
  [(54,false), (19,true), (30,true)],
  [(54,false), (30,true), (7,false)],
  [(19,true), (54,true), (66,true)],
  [(19,true), (42,false), (66,true)],
  [(66,true), (19,false), (7,false)],
  [(19,true), (31,true), (42,true)],
  [(7,false), (31,true), (42,true)],
  [(42,true), (19,false), (7,false)],
  [(19,true), (42,false), (54,false)],
  [(54,false), (19,false), (7,false)],
  [(31,false), (42,false), (66,true)],
  [(31,false), (42,false), (54,false)],
  [(19,false), (7,false), (43,true), (54,true)],
  [(31,false), (19,false), (7,false)],
  [(54,true), (31,false), (66,true)],
  [(66,true), (43,true), (54,true)],
  [(31,true), (19,true), (54,false)],
  [(19,true), (31,true), (43,true), (54,true)],
  [(31,true), (19,true), (66,true)],
  [(43,false), (19,true), (54,false)],
  [(43,false), (31,false), (54,false)],
  [(43,false), (54,false), (7,false)],
  [(31,true), (54,false), (7,false)],
  [(7,false), (31,true), (43,true), (54,true)]]
def table25 : Array Clause := #[
  [(7,false), (55,true), (66,true)],
  [(66,true), (43,false), (7,false)],
  [(66,true), (43,false), (19,true)],
  [(19,true), (55,true), (66,true)],
  [(43,true), (19,false), (7,false)],
  [(31,false), (55,true), (66,true)],
  [(66,true), (43,false), (31,false)],
  [(43,true), (55,true), (66,true)],
  [(43,true), (31,true), (19,true)],
  [(55,false), (66,false), (19,false), (7,false)],
  [(55,false), (66,false), (31,true), (19,true)],
  [(55,false), (66,false), (43,false), (19,true)],
  [(55,false), (66,false), (43,false), (31,false)],
  [(55,false), (66,false), (43,false), (7,false)],
  [(43,true), (31,true), (7,false)],
  [(55,false), (19,false), (7,false)],
  [(55,false), (31,true), (19,true)],
  [(7,false), (55,true), (67,true)],
  [(55,false), (43,false), (7,false)],
  [(55,false), (43,false), (19,true)],
  [(19,true), (55,true), (67,true)],
  [(31,false), (55,true), (67,true)],
  [(55,false), (43,false), (31,false)],
  [(43,true), (55,true), (67,true)]]
def table26 : Array Clause := #[
  [(7,false), (68,true), (55,true)],
  [(19,true), (68,true), (55,true)],
  [(31,false), (68,true), (55,true)],
  [(43,true), (68,true), (55,true)],
  [(68,true), (19,false), (7,false)],
  [(68,true), (43,false), (7,false)],
  [(68,true), (31,true), (19,true)],
  [(68,true), (43,false), (19,true)],
  [(68,true), (43,false), (31,false)],
  [(68,true), (56,true), (43,true)],
  [(56,false), (43,false), (7,false)],
  [(56,false), (43,false), (19,true)],
  [(56,false), (43,false), (31,false)],
  [(31,true), (56,false), (19,true)],
  [(19,true), (44,true), (31,true)],
  [(44,false), (68,true), (31,false)],
  [(44,false), (56,false), (31,false)],
  [(31,true), (56,false), (7,false)],
  [(7,false), (44,true), (31,true)],
  [(56,true), (68,true), (7,false)],
  [(56,true), (68,true), (19,true)],
  [(56,true), (68,true), (31,false)],
  [(68,true), (56,true), (44,true), (31,true)],
  [(19,false), (56,false), (7,false)]]
def table27 : Array Clause := #[
  [(32,false), (19,false), (44,false), (56,false)],
  [(32,false), (19,false), (56,true), (68,true)],
  [(32,false), (19,false), (7,false)],
  [(32,false), (19,false), (44,false), (68,true)],
  [(7,false), (44,false), (56,false)],
  [(44,true), (19,false), (7,false)],
  [(44,true), (56,true), (68,true)],
  [(68,true), (32,true), (19,true)],
  [(19,true), (44,false), (68,true)],
  [(56,false), (32,true), (19,true)],
  [(19,true), (44,false), (56,false)],
  [(44,true), (32,true), (19,true)],
  [(20,false), (68,true), (7,false)],
  [(20,false), (56,false), (7,false)],
  [(20,false), (32,false), (7,false)],
  [(20,false), (44,true), (7,false)],
  [(56,true), (68,true), (20,true), (7,true)],
  [(32,false), (56,true), (68,true)],
  [(68,true), (32,true), (20,true), (7,true)],
  [(32,true), (68,true), (7,false)],
  [(32,false), (44,false), (68,true)],
  [(56,false), (32,true), (20,true), (7,true)],
  [(32,true), (56,false), (7,false)],
  [(44,false), (56,false), (20,true), (7,true)]]
def table28 : Array Clause := #[
  [(32,false), (44,false), (56,false)],
  [(44,true), (32,true), (20,true), (7,true)],
  [(32,true), (44,true), (7,false)],
  [(8,false), (20,false), (68,true)],
  [(8,false), (20,false), (56,false)],
  [(8,false), (20,false), (32,false)],
  [(8,false), (20,false), (44,true)],
  [(20,true), (56,true), (68,true)],
  [(20,true), (32,true), (68,true)],
  [(20,true), (32,true), (56,false)],
  [(20,true), (44,false), (56,false)],
  [(20,true), (32,true), (44,true)],
  [(9,false), (20,false), (68,true)],
  [(9,false), (20,false), (56,false)],
  [(9,false), (20,false), (32,false)],
  [(9,false), (20,false), (44,true)],
  [(32,true), (9,false), (56,false)],
  [(56,false), (21,true), (32,true)],
  [(44,false), (9,false), (56,false)],
  [(32,true), (9,false), (44,true)],
  [(44,true), (21,true), (32,true)],
  [(21,false), (9,false), (32,false)],
  [(56,true), (9,false), (68,true)],
  [(32,true), (9,false), (68,true)]]
def table29 : Array Clause := #[
  [(68,true), (21,true), (32,true)],
  [(33,false), (44,false), (68,true)],
  [(33,false), (44,false), (56,false)],
  [(33,false), (44,false), (21,false), (9,false)],
  [(56,false), (21,false), (9,false)],
  [(21,true), (44,false), (56,false)],
  [(9,false), (33,true), (44,true)],
  [(44,true), (21,false), (9,false)],
  [(21,true), (33,true), (44,true)],
  [(68,true), (21,false), (9,false)],
  [(21,true), (56,true), (68,true)],
  [(21,true), (44,false), (68,true)],
  [(33,true), (9,false), (56,false)],
  [(9,false), (33,true), (45,true), (56,true)],
  [(33,false), (21,false), (9,false)],
  [(21,false), (9,false), (45,true), (56,true)],
  [(33,true), (21,true), (56,false)],
  [(33,true), (21,true), (68,true)],
  [(21,true), (33,true), (45,true), (56,true)],
  [(68,true), (45,true), (56,true)],
  [(56,true), (33,false), (68,true)],
  [(45,false), (21,true), (56,false)],
  [(45,false), (9,false), (56,false)],
  [(45,false), (33,false), (56,false)]]
def table30 : Array Clause := #[
  [(68,true), (45,false), (9,false)],
  [(9,false), (57,true), (68,true)],
  [(68,true), (45,false), (21,true)],
  [(21,true), (57,true), (68,true)],
  [(45,true), (33,true), (9,false)],
  [(45,true), (21,false), (9,false)],
  [(45,true), (33,true), (21,true)],
  [(45,true), (57,true), (68,true)],
  [(68,true), (45,false), (33,false)],
  [(33,false), (57,true), (68,true)],
  [(57,false), (68,false), (21,false), (9,false)],
  [(57,false), (68,false), (33,true), (21,true)],
  [(57,false), (68,false), (45,false), (21,true)],
  [(57,false), (68,false), (45,false), (9,false)],
  [(57,false), (68,false), (45,false), (33,false)],
  [(57,false), (21,false), (9,false)],
  [(57,false), (33,true), (21,true)],
  [(57,false), (45,false), (9,false)],
  [(9,false), (57,true), (69,true)],
  [(57,false), (45,false), (21,true)],
  [(21,true), (57,true), (69,true)],
  [(45,true), (57,true), (69,true)],
  [(57,false), (45,false), (33,false)],
  [(33,false), (57,true), (69,true)]]
def table31 : Array Clause := #[
  [(9,false), (70,true), (57,true)],
  [(21,true), (70,true), (57,true)],
  [(45,true), (70,true), (57,true)],
  [(33,false), (70,true), (57,true)],
  [(70,true), (21,false), (9,false)],
  [(70,true), (45,false), (9,false)],
  [(70,true), (33,true), (21,true)],
  [(70,true), (45,false), (21,true)],
  [(70,true), (58,true), (45,true)],
  [(70,true), (45,false), (33,false)],
  [(58,false), (45,false), (33,false)],
  [(58,false), (45,false), (9,false)],
  [(58,false), (45,false), (21,true)],
  [(9,false), (46,true), (33,true)],
  [(33,true), (58,false), (9,false)],
  [(21,false), (58,false), (9,false)],
  [(21,true), (46,true), (33,true)],
  [(33,true), (58,false), (21,true)],
  [(58,true), (70,true), (9,false)],
  [(58,true), (70,true), (21,true)],
  [(58,true), (70,true), (33,false)],
  [(70,true), (58,true), (46,true), (33,true)],
  [(46,false), (70,true), (33,false)],
  [(46,false), (58,false), (33,false)]]
def table32 : Array Clause := #[
  [(46,true), (21,false), (9,false)],
  [(9,false), (46,false), (58,false)],
  [(46,true), (34,true), (21,true)],
  [(58,false), (34,true), (21,true)],
  [(21,true), (46,false), (58,false)],
  [(46,true), (58,true), (70,true)],
  [(34,false), (21,false), (46,false), (70,true)],
  [(34,false), (21,false), (46,false), (58,false)],
  [(34,false), (21,false), (9,false)],
  [(21,true), (46,false), (70,true)],
  [(58,true), (70,true), (22,true), (9,true)],
  [(34,true), (46,true), (9,false)],
  [(46,true), (34,true), (22,true), (9,true)],
  [(34,true), (58,false), (9,false)],
  [(58,false), (34,true), (22,true), (9,true)],
  [(34,false), (46,false), (58,false)],
  [(46,false), (58,false), (22,true), (9,true)],
  [(34,false), (46,false), (70,true)],
  [(22,false), (58,false), (9,false)],
  [(22,false), (46,true), (9,false)],
  [(22,false), (34,false), (9,false)],
  [(22,false), (70,true), (9,false)],
  [(10,false), (22,false), (58,false)],
  [(10,false), (22,false), (46,true)]]
def table33 : Array Clause := #[
  [(10,false), (22,false), (34,false)],
  [(10,false), (22,false), (70,true)],
  [(22,true), (58,true), (70,true)],
  [(22,true), (34,true), (46,true)],
  [(22,true), (34,true), (58,false)],
  [(22,true), (46,false), (58,false)],
  [(11,false), (22,false), (58,false)],
  [(11,false), (22,false), (46,true)],
  [(11,false), (22,false), (34,false)],
  [(11,false), (22,false), (70,true)],
  [(58,false), (23,true), (34,true)],
  [(46,false), (11,false), (58,false)],
  [(23,false), (11,false), (34,false)],
  [(58,true), (11,false), (70,true)],
  [(34,true), (11,false), (46,true)],
  [(46,true), (23,true), (34,true)],
  [(35,false), (46,false), (58,false)],
  [(35,false), (46,false), (70,true)],
  [(35,false), (46,false), (23,false), (11,false)],
  [(23,true), (46,false), (58,false)],
  [(11,false), (35,true), (46,true)],
  [(46,true), (23,false), (11,false)],
  [(23,true), (35,true), (46,true)],
  [(35,true), (11,false), (58,false)]]
def table34 : Array Clause := #[
  [(11,false), (35,true), (47,true), (58,true)],
  [(35,false), (23,false), (11,false)],
  [(35,true), (23,true), (58,false)],
  [(23,true), (35,true), (47,true), (58,true)],
  [(47,false), (11,false), (58,false)],
  [(47,false), (35,false), (58,false)],
  [(70,true), (47,true), (58,true)],
  [(58,true), (35,false), (70,true)],
  [(59,false), (70,false), (47,false), (11,false)],
  [(59,false), (70,false), (47,false), (35,false)],
  [(70,true), (47,false), (11,false)],
  [(11,false), (59,true), (70,true)],
  [(47,true), (35,true), (11,false)],
  [(47,true), (35,true), (23,true)],
  [(47,true), (59,true), (70,true)],
  [(70,true), (47,false), (35,false)],
  [(59,false), (47,false), (11,false)],
  [(11,false), (59,true), (71,true)],
  [(47,true), (59,true), (71,true)],
  [(59,false), (47,false), (35,false)],
  [(11,false), (60,true), (59,true)],
  [(47,true), (60,true), (59,true)],
  [(60,true), (47,false), (11,false)],
  [(60,true), (48,true), (47,true)]]
def table35 : Array Clause := #[
  [(48,false), (47,false), (11,false)],
  [(48,false), (47,false), (35,false)],
  [(36,false), (48,false), (35,false)],
  [(11,false), (36,true), (35,true)],
  [(35,true), (48,false), (11,false)],
  [(23,true), (36,true), (35,true)],
  [(48,true), (60,true), (11,false)],
  [(36,true), (24,true), (23,true)],
  [(24,false), (23,false), (11,false)],
  [(36,true), (23,false), (11,false)],
  [(11,false), (36,false), (48,false)],
  [(12,false), (24,false), (11,false)],
  [(12,false), (36,true), (11,false)],
  [(24,true), (36,true), (11,false)],
  [(0,false), (48,true), (60,true)],
  [(0,false), (36,false), (48,false)],
  [(0,false), (12,false), (24,false)],
  [(0,false), (12,false), (36,true)],
  [(0,false), (24,true), (36,true)],
  [(48,true), (60,true)],
  [(36,false), (48,false)],
  [(12,false), (24,false)],
  [(12,false), (36,true)],
  [(24,true), (36,true)]]
def table36 : Array Clause := #[
  [(1,true), (24,false)],
  [(1,true), (36,true)],
  [(13,false), (24,false)],
  [(25,true), (36,true)],
  [(36,true), (13,false)],
  [(13,true), (1,true)],
  [(25,false), (36,false), (1,true)],
  [(25,false), (36,false), (13,false)],
  [(37,false), (48,false)],
  [(25,false), (1,true)],
  [(25,true), (48,false)],
  [(25,true), (37,true), (48,true)],
  [(25,false), (13,false)],
  [(37,true), (25,true)],
  [(49,true), (60,true)],
  [(60,true), (37,false)],
  [(49,false), (60,false), (37,false)],
  [(49,true), (61,true)],
  [(49,false), (37,false)],
  [(62,true), (49,true)],
  [(50,false), (37,false)],
  [(62,true), (50,true), (37,true)],
  [(62,true), (37,false)],
  [(38,true), (25,true)]]
def table37 : Array Clause := #[
  [(25,true), (50,false)],
  [(38,false), (25,false), (50,false)],
  [(50,true), (62,true)],
  [(38,true), (13,false)],
  [(38,true), (26,true), (13,true)],
  [(38,true), (1,true)],
  [(38,false), (50,false)],
  [(26,false), (13,false)],
  [(26,true), (38,true)],
  [(1,true), (26,false)],
  [(14,true), (1,true)],
  [(14,false), (1,false), (38,true)],
  [(14,false), (1,false), (26,false)],
  [(14,false), (38,true)],
  [(14,false), (26,false)],
  [(14,true), (2,true)],
  [(3,true), (14,true)],
  [(3,true), (38,true)],
  [(3,true), (26,false)],
  [(3,true), (15,true), (26,true)],
  [(15,false), (26,false)],
  [(15,true), (3,true)],
  [(38,true), (15,false)],
  [(27,true), (38,true)]]
def table38 : Array Clause := #[
  [(27,false), (38,false), (15,false)],
  [(27,false), (38,false), (3,true)],
  [(27,false), (3,true)],
  [(39,false), (50,false)],
  [(27,false), (15,false)],
  [(27,true), (50,false)],
  [(27,true), (39,true), (50,true)],
  [(39,true), (27,true)],
  [(62,true), (39,false)],
  [(51,false), (62,false), (39,false)],
  [(51,false), (39,false)],
  [(52,false), (39,false)],
  [(27,true), (52,false)],
  [(40,true), (27,true)],
  [(40,false), (27,false), (52,false)],
  [(40,false), (52,false)],
  [(40,true), (3,true)],
  [(40,true), (15,false)],
  [(40,true), (28,true), (15,true)],
  [(28,false), (15,false)],
  [(16,false), (3,false), (40,true)],
  [(16,false), (3,false), (28,false)],
  [(16,true), (3,true)],
  [(3,true), (28,false)]]
def table39 : Array Clause := #[
  [(28,true), (40,true)],
  [(16,false), (40,true)],
  [(16,true), (4,true)],
  [(16,false), (28,false)],
  [(5,true), (16,true)],
  [(17,false), (28,false)],
  [(5,true), (17,true), (28,true)],
  [(5,true), (40,true)],
  [(5,true), (28,false)],
  [(29,true), (40,true)],
  [(40,true), (17,false)],
  [(17,true), (5,true)],
  [(29,false), (40,false), (17,false)],
  [(29,false), (40,false), (5,true)],
  [(29,false), (5,true)],
  [(29,true), (52,false)],
  [(29,true), (41,true), (52,true)],
  [(29,false), (17,false)],
  [(41,true), (29,true)],
  [(42,true), (29,true)],
  [(42,true), (5,true)],
  [(30,false), (17,false)],
  [(5,true), (30,false)],
  [(18,true), (5,true)]]
def table40 : Array Clause := #[
  [(30,false), (6,true)],
  [(18,true), (6,true)],
  [(42,true), (6,true)],
  [(30,false)],
  [(18,true)],
  [(42,true)],
  [(19,true), (30,true)],
  [(7,false)],
  [(19,true)],
  [(31,false), (42,false)],
  [(31,false)],
  [(32,false), (19,false)],
  [(20,true), (7,true)],
  [(32,false)],
  [(20,true)],
  [(8,false)],
  [(9,false), (20,false)],
  [(21,true), (32,true)],
  [(9,false)],
  [(21,true)],
  [(22,true), (9,true)],
  [(22,true)],
  [(10,false)],
  [(11,false), (22,false)]]
def table41 : Array Clause := #[
  [(11,false)],
  [(0,false)],
  []]
def tables : Array (Array Clause) := #[table0, table1, table2, table3, table4, table5, table6, table7, table8, table9, table10, table11, table12, table13, table14, table15, table16, table17, table18, table19, table20, table21, table22, table23, table24, table25, table26, table27, table28, table29, table30, table31, table32, table33, table34, table35, table36, table37, table38, table39, table40, table41]
def bank (i : ℕ) : Clause :=
  if i < 146 then inputs.getD i [] else
    ((tables[(i-146)/24]?).getD #[])[(i-146)%24]?.getD []

def batch0 : List Step := [
  (0,2,0), (146,14,12), (147,26,24), (148,38,36),
  (149,50,48), (150,62,60), (151,63,61), (152,51,49),
  (153,39,37), (154,27,25), (155,15,13), (156,3,1),
  (157,4,2), (158,16,14), (159,28,26), (160,40,38),
  (161,52,50), (162,64,62), (163,65,63), (164,53,51),
  (165,41,39), (166,29,27), (167,17,15), (168,5,3),
  (169,6,4), (170,18,16), (171,30,28), (172,42,40),
  (173,54,52), (174,66,64), (175,67,65), (176,55,53)]
def batch1 : List Step := [
  (177,43,41), (178,31,29), (179,19,17), (180,7,5),
  (181,1,6), (80,1,6), (92,183,18), (182,20,18),
  (182,183,18), (185,32,30), (186,184,30), (186,32,30),
  (104,184,30), (116,190,42), (187,44,42), (188,44,42),
  (188,190,42), (189,44,42), (192,56,54), (193,56,54),
  (194,56,54), (194,191,54), (195,56,54), (128,191,54),
  (196,68,66), (197,68,66), (198,68,66), (199,201,66),
  (200,68,66), (202,69,67), (203,69,67), (204,69,67)]
def batch2 : List Step := [
  (206,69,67), (207,57,55), (208,57,55), (209,205,55),
  (210,57,55), (129,205,55), (211,45,43), (212,213,43),
  (214,45,43), (117,213,43), (117,215,43), (105,217,31),
  (105,219,31), (105,220,31), (216,33,31), (218,217,31),
  (224,225,19), (224,21,19), (93,222,19), (93,223,19),
  (93,225,19), (93,221,19), (227,226,7), (81,228,7),
  (81,229,7), (81,230,7), (81,231,7), (82,233,8),
  (82,234,8), (82,235,8), (82,236,8), (232,22,20)]
def batch3 : List Step := [
  (232,239,20), (94,237,20), (94,238,20), (94,240,20),
  (106,243,32), (106,244,32), (241,34,32), (242,34,32),
  (242,245,32), (118,247,44), (248,46,44), (249,46,44),
  (250,46,44), (250,246,44), (252,58,56), (253,58,56),
  (254,58,56), (255,251,56), (255,58,56), (130,251,56),
  (256,70,68), (257,70,68), (258,70,68), (259,261,68),
  (260,70,68), (262,71,69), (263,71,69), (264,71,69),
  (266,71,69), (267,59,57), (268,59,57), (269,59,57)]
def batch4 : List Step := [
  (270,265,57), (131,265,57), (271,47,45), (272,47,45),
  (273,274,45), (119,274,45), (119,275,45), (107,280,33),
  (107,278,33), (107,279,33), (276,35,33), (277,278,33),
  (284,285,21), (284,23,21), (95,281,21), (95,282,21),
  (95,283,21), (95,285,21), (287,286,9), (83,288,9),
  (83,289,9), (83,290,9), (83,291,9), (84,293,10),
  (84,294,10), (84,295,10), (84,296,10), (292,24,22),
  (292,300,22), (96,297,22), (96,298,22), (96,299,22)]
def batch5 : List Step := [
  (108,303,34), (108,305,34), (301,36,34), (302,36,34),
  (302,304,34), (309,48,46), (310,48,46), (310,307,46),
  (120,306,46), (308,48,46), (311,60,58), (312,60,58),
  (313,314,58), (313,60,58), (315,60,58), (132,314,58),
  (316,72,70), (317,72,70), (318,321,70), (319,72,70),
  (320,72,70), (322,73,71), (323,73,71), (325,73,71),
  (326,73,71), (327,61,59), (328,61,59), (329,324,59),
  (330,61,59), (133,324,59), (121,333,47), (121,335,47)]
def batch6 : List Step := [
  (331,49,47), (332,333,47), (334,49,47), (340,37,35),
  (109,339,35), (109,336,35), (109,337,35), (338,339,35),
  (341,345,23), (97,342,23), (97,343,23), (97,344,23),
  (97,345,23), (85,346,11), (85,347,11), (85,348,11),
  (85,349,11), (85,350,11), (0,351,0), (0,352,0),
  (0,353,0), (0,354,0), (0,355,0), (146,357,12),
  (146,358,12), (146,359,12), (146,360,12), (86,357,12),
  (86,358,12), (86,359,12), (356,26,24), (356,365,24)]
def batch7 : List Step := [
  (147,361,24), (147,362,24), (147,363,24), (98,362,24),
  (98,363,24), (98,366,24), (98,367,24), (369,375,36),
  (369,38,36), (110,372,36), (110,374,36), (110,376,36),
  (148,371,36), (148,372,36), (364,373,36), (364,38,36),
  (368,38,36), (370,50,48), (370,379,48), (122,379,48),
  (122,380,48), (122,381,48), (122,383,48), (377,50,48),
  (377,381,48), (378,50,48), (149,383,48), (384,50,48),
  (384,380,48), (386,50,48), (385,50,48), (394,391,60)]
def batch8 : List Step := [
  (395,62,60), (397,62,60), (398,390,60), (399,62,60),
  (400,62,60), (382,392,60), (387,62,60), (388,389,60),
  (393,62,60), (402,63,61), (403,63,61), (405,63,61),
  (406,63,61), (408,63,61), (410,63,61), (415,407,49),
  (415,409,49), (416,401,49), (123,401,49), (123,404,49),
  (123,409,49), (411,51,49), (412,404,49), (413,51,49),
  (414,51,49), (396,422,37), (396,39,37), (423,419,37),
  (425,39,37), (426,418,37), (426,424,37), (111,419,37)]
def batch9 : List Step := [
  (111,420,37), (111,421,37), (111,424,37), (417,27,25),
  (417,436,25), (427,27,25), (427,435,25), (428,27,25),
  (430,429,25), (430,27,25), (430,432,25), (99,429,25),
  (99,433,25), (99,434,25), (439,15,13), (440,447,13),
  (440,15,13), (441,15,13), (443,442,13), (87,442,13),
  (87,445,13), (87,446,13), (87,447,13), (431,445,13),
  (431,15,13), (437,15,13), (438,446,13), (438,15,13),
  (444,453,1), (448,3,1), (449,456,1), (450,3,1)]
def batch10 : List Step := [
  (451,3,1), (457,454,1), (458,3,1), (459,3,1),
  (460,455,1), (461,3,1), (465,4,2), (466,4,2),
  (468,4,2), (469,4,2), (471,4,2), (463,4,2),
  (472,464,14), (473,16,14), (474,467,14), (474,462,14),
  (475,16,14), (476,470,14), (477,16,14), (88,464,14),
  (88,467,14), (88,470,14), (452,28,26), (452,486,26),
  (479,28,26), (482,480,26), (482,483,26), (484,478,26),
  (100,478,26), (100,483,26), (100,485,26), (100,487,26)]
def batch11 : List Step := [
  (490,492,38), (490,493,38), (490,40,38), (112,493,38),
  (112,494,38), (112,496,38), (481,495,38), (481,40,38),
  (488,40,38), (489,497,38), (489,40,38), (491,52,50),
  (491,501,50), (124,499,50), (124,501,50), (124,502,50),
  (124,503,50), (500,499,50), (504,52,50), (504,502,50),
  (505,52,50), (506,52,50), (507,52,50), (507,503,50),
  (508,52,50), (518,64,62), (519,64,62), (520,64,62),
  (521,514,62), (522,64,62), (498,511,62), (509,64,62)]
def batch12 : List Step := [
  (510,512,62), (516,64,62), (517,513,62), (523,65,63),
  (524,65,63), (525,65,63), (527,65,63), (529,65,63),
  (531,65,63), (125,526,51), (125,530,51), (125,532,51),
  (533,53,51), (534,53,51), (535,526,51), (536,53,51),
  (537,528,51), (537,530,51), (538,532,51), (542,547,39),
  (542,548,39), (543,41,39), (545,544,39), (113,541,39),
  (113,544,39), (113,548,39), (113,539,39), (515,41,39),
  (515,540,39), (546,555,27), (546,29,27), (551,550,27)]
def batch13 : List Step := [
  (551,552,27), (551,29,27), (557,29,27), (558,553,27),
  (558,29,27), (101,552,27), (101,554,27), (101,556,27),
  (89,567,15), (89,568,15), (89,569,15), (89,562,15),
  (549,567,15), (549,17,15), (559,17,15), (559,568,15),
  (560,17,15), (563,562,15), (564,17,15), (565,17,15),
  (565,569,15), (566,17,15), (574,570,3), (575,5,3),
  (576,5,3), (577,571,3), (578,5,3), (580,5,3),
  (581,5,3), (582,572,3), (583,5,3), (561,573,3)]
def batch14 : List Step := [
  (585,6,4), (586,6,4), (588,6,4), (589,6,4),
  (590,6,4), (592,6,4), (594,584,16), (594,593,16),
  (595,587,16), (596,18,16), (597,18,16), (598,591,16),
  (599,18,16), (90,584,16), (90,587,16), (90,591,16),
  (579,607,28), (579,30,28), (603,600,28), (603,602,28),
  (604,30,28), (606,605,28), (102,602,28), (102,605,28),
  (102,608,28), (102,609,28), (601,42,40), (601,616,40),
  (114,619,40), (114,615,40), (114,617,40), (610,618,40)]
def batch15 : List Step := [
  (610,42,40), (611,42,40), (614,42,40), (614,613,40),
  (614,615,40), (620,54,52), (621,54,52), (621,624,52),
  (625,622,52), (625,54,52), (626,54,52), (627,54,52),
  (628,630,52), (126,622,52), (126,623,52), (126,624,52),
  (126,630,52), (612,623,52), (612,54,52), (643,640,64),
  (644,66,64), (629,642,64), (631,66,64), (632,66,64),
  (633,641,64), (634,639,64), (635,66,64), (636,66,64),
  (637,66,64), (646,67,65), (648,67,65), (649,67,65)]
def batch16 : List Step := [
  (652,67,65), (653,67,65), (654,67,65), (127,645,53),
  (127,650,53), (127,651,53), (655,645,53), (655,647,53),
  (656,55,53), (657,650,53), (658,651,53), (659,55,53),
  (660,55,53), (666,667,41), (666,664,41), (669,668,41),
  (670,43,41), (115,667,41), (115,668,41), (115,662,41),
  (115,663,41), (638,43,41), (638,661,41), (665,675,29),
  (665,31,29), (674,671,29), (679,31,29), (680,677,29),
  (680,31,29), (103,673,29), (103,676,29), (103,678,29)]
def batch17 : List Step := [
  (672,19,17), (672,687,17), (681,688,17), (682,19,17),
  (684,19,17), (685,689,17), (685,19,17), (686,19,17),
  (690,7,5), (691,7,5), (692,7,5), (693,7,5),
  (694,7,5), (695,7,5), (696,7,5), (697,7,5),
  (683,7,5), (706,1,6), (698,1,6), (699,1,6),
  (700,1,6), (701,1,6), (702,1,6), (703,1,6),
  (704,1,6), (705,1,6), (708,183,18), (711,20,18),
  (711,183,18), (712,20,18), (712,183,18), (714,183,18)]
def batch18 : List Step := [
  (715,20,18), (715,183,18), (717,709,30), (717,710,30),
  (718,184,30), (719,32,30), (720,32,30), (720,184,30),
  (722,713,30), (723,184,30), (104,710,30), (104,713,30),
  (729,44,42), (729,190,42), (707,732,42), (707,44,42),
  (727,730,42), (727,44,42), (727,725,42), (116,730,42),
  (116,733,42), (116,721,42), (728,721,42), (728,44,42),
  (716,56,54), (716,743,54), (724,741,54), (724,56,54),
  (734,731,54), (736,56,54), (736,742,54), (737,56,54)]
def batch19 : List Step := [
  (739,738,54), (128,731,54), (128,738,54), (128,741,54),
  (128,742,54), (128,743,54), (745,744,54), (726,755,66),
  (740,756,66), (746,68,66), (747,759,66), (748,757,66),
  (749,68,66), (751,68,66), (752,758,66), (753,68,66),
  (763,69,67), (766,69,67), (767,69,67), (769,69,67),
  (770,761,55), (770,764,55), (771,762,55), (771,765,55),
  (772,768,55), (773,57,55), (129,764,55), (129,765,55),
  (129,768,55), (754,781,43), (754,45,43), (117,778,43)]
def batch20 : List Step := [
  (117,782,43), (760,780,43), (760,45,43), (779,775,43),
  (779,777,43), (779,778,43), (779,45,43), (750,780,43),
  (105,786,31), (105,791,31), (105,735,31), (105,785,31),
  (787,786,31), (788,735,31), (792,791,31), (776,33,31),
  (776,785,31), (783,33,31), (783,786,31), (784,33,31),
  (93,774,19), (93,793,19), (93,796,19), (93,799,19),
  (790,21,19), (790,795,19), (801,21,19), (801,774,19),
  (802,797,19), (803,21,19), (803,793,19), (804,21,19)]
def batch21 : List Step := [
  (804,794,19), (805,21,19), (805,799,19), (81,806,7),
  (81,807,7), (81,808,7), (81,809,7), (810,789,7),
  (812,813,7), (815,816,7), (817,798,7), (819,820,7),
  (82,821,8), (82,822,8), (82,823,8), (82,824,8),
  (827,831,20), (827,22,20), (828,831,20), (829,833,20),
  (829,22,20), (94,832,20), (825,830,20), (826,830,20),
  (826,22,20), (106,814,32), (106,818,32), (106,839,32),
  (834,839,32), (835,818,32), (837,34,32), (837,839,32)]
def batch22 : List Step := [
  (838,34,32), (841,839,32), (842,811,32), (842,814,32),
  (848,836,44), (848,46,44), (849,845,44), (849,46,44),
  (850,847,44), (850,853,44), (850,46,44), (800,46,44),
  (800,843,44), (118,847,44), (118,836,44), (118,844,44),
  (840,864,56), (840,58,56), (852,863,56), (852,58,56),
  (855,854,56), (857,846,56), (860,858,56), (861,58,56),
  (862,865,56), (862,58,56), (130,846,56), (130,858,56),
  (130,863,56), (130,864,56), (130,865,56), (851,876,68)]
def batch23 : List Step := [
  (859,877,68), (866,879,68), (867,70,68), (868,878,68),
  (869,70,68), (873,70,68), (874,880,68), (875,70,68),
  (884,71,69), (886,71,69), (887,71,69), (889,71,69),
  (890,881,57), (890,883,57), (891,882,57), (891,885,57),
  (892,59,57), (893,888,57), (131,888,57), (131,883,57),
  (131,885,57), (870,47,45), (870,901,45), (871,901,45),
  (872,47,45), (872,902,45), (898,895,45), (898,897,45),
  (898,899,45), (898,47,45), (119,899,45), (119,900,45)]
def batch24 : List Step := [
  (903,856,33), (904,913,33), (906,35,33), (907,35,33),
  (907,913,33), (911,910,33), (107,912,33), (107,913,33),
  (107,856,33), (896,912,33), (909,23,21), (916,914,21),
  (916,23,21), (917,905,21), (917,23,21), (918,921,21),
  (918,23,21), (923,920,21), (95,905,21), (95,914,21),
  (95,922,21), (95,894,21), (83,932,9), (83,933,9),
  (83,934,9), (83,935,9), (924,908,9), (926,925,9),
  (928,927,9), (930,915,9), (84,936,10), (84,937,10)]
def batch25 : List Step := [
  (84,938,10), (84,939,10), (942,24,22), (943,944,22),
  (96,946,22), (940,947,22), (941,945,22), (941,24,22),
  (108,929,34), (108,931,34), (108,950,34), (948,929,34),
  (952,36,34), (952,950,34), (953,36,34), (958,949,46),
  (958,48,46), (959,956,46), (960,957,46), (960,48,46),
  (120,949,46), (120,954,46), (919,48,46), (919,955,46),
  (132,966,58), (132,967,58), (951,966,58), (951,60,58),
  (962,961,58), (965,964,58), (968,60,58), (969,967,58)]
def batch26 : List Step := [
  (972,970,70), (973,72,70), (976,72,70), (977,971,70),
  (979,73,71), (980,73,71), (982,978,59), (983,61,59),
  (133,978,59), (133,981,59), (121,987,47), (974,49,47),
  (974,986,47), (975,49,47), (985,984,47), (991,37,35),
  (109,963,35), (989,963,35), (990,988,35), (97,994,23),
  (97,995,23), (993,995,23), (85,992,11), (85,996,11),
  (85,997,11), (85,998,11), (85,999,11), (0,1000,0),
  (0,1001,0), (0,1002,0), (0,1003,0), (0,1004,0)]
def batch27 : List Step := [
  (146,1007,12), (146,1008,12), (86,1007,12), (1009,26,24),
  (1009,1012,24), (147,1010,24), (98,1010,24), (98,1012,24),
  (110,1006,36), (1011,1016,36), (1013,1006,36), (1013,38,36),
  (1014,1017,36), (1021,1020,48), (1005,50,48), (1005,1018,48),
  (122,1018,48), (1024,62,60), (1025,1026,60), (1027,63,61),
  (123,1028,49), (1029,51,49), (1029,1028,49), (1023,39,37),
  (1023,1030,37), (111,1030,37), (1031,1032,37), (1033,1022,25),
  (1033,27,25), (1033,1019,25), (1034,1035,25), (99,1022,25)]
def batch28 : List Step := [
  (1038,1037,13), (1015,1041,13), (1015,15,13), (87,1037,13),
  (87,1041,13), (1039,1045,1), (1043,1046,1), (1044,3,1),
  (1049,4,2), (1050,1047,14), (1050,1048,14), (1050,16,14),
  (88,1048,14), (1053,1052,26), (1042,1054,26), (1042,28,26),
  (100,1054,26), (100,1052,26), (1051,1059,38), (112,1040,38),
  (1056,1058,38), (1057,1040,38), (1057,40,38), (1064,1063,50),
  (1036,1061,50), (124,1061,50), (1066,1067,62), (125,1068,51),
  (1065,1069,39), (1065,41,39), (113,1069,39), (1070,1072,27)]
def batch29 : List Step := [
  (1071,1060,27), (1071,1062,27), (1071,29,27), (101,1062,27),
  (89,1075,15), (89,1077,15), (1055,17,15), (1055,1077,15),
  (1076,1075,15), (1074,1078,3), (1080,5,3), (1081,1079,3),
  (1084,6,4), (90,1085,16), (1086,18,16), (1086,1083,16),
  (1086,1085,16), (1082,30,28), (1082,1087,28), (1088,1090,28),
  (102,1087,28), (102,1090,28), (1089,1095,40), (1091,1073,40),
  (1091,42,40), (1092,1094,40), (1098,1097,52), (1100,43,41),
  (1101,1096,29), (103,1099,29), (1093,1103,17), (1093,19,17)]
def batch30 : List Step := [
  (1104,7,5), (1105,7,5), (1102,7,5), (1106,1,6),
  (1107,1,6), (1108,1,6), (1110,20,18), (1110,183,18),
  (1112,1109,30), (104,1109,30), (1111,1115,42), (105,1116,31),
  (1114,21,19), (1114,1117,19), (1118,1113,7), (81,1113,7),
  (82,1121,8), (1120,22,20), (1120,1122,20), (1123,1119,32),
  (1125,23,21), (1126,1124,9), (83,1124,9), (84,1128,10),
  (1127,1129,22), (85,1130,11), (0,1131,0)]
theorem checked0 : verify bank 146 batch0 = true := by decide +kernel
theorem checked1 : verify bank 178 batch1 = true := by decide +kernel
theorem checked2 : verify bank 210 batch2 = true := by decide +kernel
theorem checked3 : verify bank 242 batch3 = true := by decide +kernel
theorem checked4 : verify bank 274 batch4 = true := by decide +kernel
theorem checked5 : verify bank 306 batch5 = true := by decide +kernel
theorem checked6 : verify bank 338 batch6 = true := by decide +kernel
theorem checked7 : verify bank 370 batch7 = true := by decide +kernel
theorem checked8 : verify bank 402 batch8 = true := by decide +kernel
theorem checked9 : verify bank 434 batch9 = true := by decide +kernel
theorem checked10 : verify bank 466 batch10 = true := by decide +kernel
theorem checked11 : verify bank 498 batch11 = true := by decide +kernel
theorem checked12 : verify bank 530 batch12 = true := by decide +kernel
theorem checked13 : verify bank 562 batch13 = true := by decide +kernel
theorem checked14 : verify bank 594 batch14 = true := by decide +kernel
theorem checked15 : verify bank 626 batch15 = true := by decide +kernel
theorem checked16 : verify bank 658 batch16 = true := by decide +kernel
theorem checked17 : verify bank 690 batch17 = true := by decide +kernel
theorem checked18 : verify bank 722 batch18 = true := by decide +kernel
theorem checked19 : verify bank 754 batch19 = true := by decide +kernel
theorem checked20 : verify bank 786 batch20 = true := by decide +kernel
theorem checked21 : verify bank 818 batch21 = true := by decide +kernel
theorem checked22 : verify bank 850 batch22 = true := by decide +kernel
theorem checked23 : verify bank 882 batch23 = true := by decide +kernel
theorem checked24 : verify bank 914 batch24 = true := by decide +kernel
theorem checked25 : verify bank 946 batch25 = true := by decide +kernel
theorem checked26 : verify bank 978 batch26 = true := by decide +kernel
theorem checked27 : verify bank 1010 batch27 = true := by decide +kernel
theorem checked28 : verify bank 1042 batch28 = true := by decide +kernel
theorem checked29 : verify bank 1074 batch29 = true := by decide +kernel
theorem checked30 : verify bank 1106 batch30 = true := by decide +kernel

theorem finish (R : Finset Lit → Prop) (hr : Close R) (start : Known R bank 146) : R ∅ := by
  have h0 : Known R bank 178 := advance R hr bank batch0 146 start checked0
  have h32 : Known R bank 210 := advance R hr bank batch1 178 h0 checked1
  have h64 : Known R bank 242 := advance R hr bank batch2 210 h32 checked2
  have h96 : Known R bank 274 := advance R hr bank batch3 242 h64 checked3
  have h128 : Known R bank 306 := advance R hr bank batch4 274 h96 checked4
  have h160 : Known R bank 338 := advance R hr bank batch5 306 h128 checked5
  have h192 : Known R bank 370 := advance R hr bank batch6 338 h160 checked6
  have h224 : Known R bank 402 := advance R hr bank batch7 370 h192 checked7
  have h256 : Known R bank 434 := advance R hr bank batch8 402 h224 checked8
  have h288 : Known R bank 466 := advance R hr bank batch9 434 h256 checked9
  have h320 : Known R bank 498 := advance R hr bank batch10 466 h288 checked10
  have h352 : Known R bank 530 := advance R hr bank batch11 498 h320 checked11
  have h384 : Known R bank 562 := advance R hr bank batch12 530 h352 checked12
  have h416 : Known R bank 594 := advance R hr bank batch13 562 h384 checked13
  have h448 : Known R bank 626 := advance R hr bank batch14 594 h416 checked14
  have h480 : Known R bank 658 := advance R hr bank batch15 626 h448 checked15
  have h512 : Known R bank 690 := advance R hr bank batch16 658 h480 checked16
  have h544 : Known R bank 722 := advance R hr bank batch17 690 h512 checked17
  have h576 : Known R bank 754 := advance R hr bank batch18 722 h544 checked18
  have h608 : Known R bank 786 := advance R hr bank batch19 754 h576 checked19
  have h640 : Known R bank 818 := advance R hr bank batch20 786 h608 checked20
  have h672 : Known R bank 850 := advance R hr bank batch21 818 h640 checked21
  have h704 : Known R bank 882 := advance R hr bank batch22 850 h672 checked22
  have h736 : Known R bank 914 := advance R hr bank batch23 882 h704 checked23
  have h768 : Known R bank 946 := advance R hr bank batch24 914 h736 checked24
  have h800 : Known R bank 978 := advance R hr bank batch25 946 h768 checked25
  have h832 : Known R bank 1010 := advance R hr bank batch26 978 h800 checked26
  have h864 : Known R bank 1042 := advance R hr bank batch27 1010 h832 checked27
  have h896 : Known R bank 1074 := advance R hr bank batch28 1042 h864 checked28
  have h928 : Known R bank 1106 := advance R hr bank batch29 1074 h896 checked29
  have h960 : Known R bank 1133 := advance R hr bank batch30 1106 h928 checked30
  exact h960 1132 (by decide)

end PEqualNP.Outside.L_lib_28516_aux

open PEqualNP.Outside.L_lib_28516_aux

theorem PEqualNP.Outside.L_lib_28516 : (
  ¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
    ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
      (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
        (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
          (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
        (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
        R (C1.erase (x, true) ∪ C2.erase (x, false))) →
      R C
  let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
    ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
  let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
    (List.range (k * m)).map (fun v =>
      ((v / m) * m + (v % m + 1) % m) ::
        ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
         (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
  ¬ Der (Cls (Ring 6 12) 0 6) 6 ∅)
  ) := by
  intro h
  apply h
  intro R hf hr
  apply finish R hr
  intro i hi
  have hl : i < inputs.length := by exact lt_of_lt_of_eq hi (by simp [inputs, graph])
  have hm : inputs.getD i [] ∈ inputs := by simp [List.getD, hl]
  simp only [bank, ite_eq_left hi]
  generalize inputs.getD i [] = a at *
  apply hf
  change a.toFinset ∈ _
  simp only [inputs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hm
  rcases hm with ((rfl | rfl) | ⟨v,hv,rfl⟩) | ⟨v,hv,rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (by simp))
  · exact List.mem_append_left _ (List.mem_append_left _ (by simp))
  · apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨v,hv, by ext p; simp [row, graph]⟩
  · apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨v,hv, by ext p; simp [row, graph]⟩
