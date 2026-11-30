import PEqualNP.Defs
namespace SplitCompletion.Board
open Finset
abbrev V := Fin 21
def nb (p : V) : Finset V := univ.filter fun q => (#[1179808,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480][p.val]!).testBit q.val
def hood (b : Bool) (r : V) : Finset V := if b then univ.filter fun c => r ∈ nb c else nb r
def graph (b : Bool) (r c : V) := c∈hood b r
theorem nocycle : ∀ b r s, r≠s → ((hood b r) ∩ (hood b s)).card ≤ 1 := by decide +kernel
theorem degree : ∀ b r, 4≤(hood b r).card := by decide +kernel
def listed : List (Nat×Nat) := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]
instance (b : Bool) (i j : V) : Decidable (graph b i j) := by unfold graph; infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem correct : ∀ b (r c : V), graph b r c ↔ (if b then (c.val,21+r.val) else (r.val,21+c.val))∈listed := by decide +kernel

theorem escape (b : Bool) (r t x y : V) (er : r≠t) (ex : x≠t) (ey : y≠t) :
    ∃ j, graph b t j ∧ ¬graph b r j ∧ ¬graph b x j ∧ ¬graph b y j := by
  classical
  by_contra neg
  let T := hood b t
  let P := T ∩ hood b r
  let X := T ∩ hood b x
  let Y := T ∩ hood b y
  have sub : T ⊆ (P ∪ X) ∪ Y := by
    intro j hj
    by_cases rj : j∈hood b r
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hj,rj⟩))
    by_cases xj : j∈hood b x
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hj,xj⟩))
    by_cases yj : j∈hood b y
    · exact mem_union_right _ (mem_inter.mpr ⟨hj,yj⟩)
    exact (neg ⟨j,hj,rj,xj,yj⟩).elim
  have a : P.card≤1 := nocycle b t r er.symm
  have d : X.card≤1 := nocycle b t x ex.symm
  have e : Y.card≤1 := nocycle b t y ey.symm
  have h : 4≤T.card := degree b t
  have i := card_le_card sub
  have k := card_union_le (P∪X) Y
  have l := card_union_le P X
  omega

theorem singleColumn (b : Bool) (r t v w : V) (ne : r≠t)
    (vr : graph b r v) (vt : graph b t v) (wr : graph b r w) (wt : graph b t w) : v=w :=
  card_le_one.mp (nocycle b r t ne) _ (mem_inter.mpr ⟨vr,vt⟩) _ (mem_inter.mpr ⟨wr,wt⟩)
end SplitCompletion.Board
