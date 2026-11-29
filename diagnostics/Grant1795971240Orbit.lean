import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18053.Board
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm PEqualNP.EdgeOwnership

abbrev Row := Fin 26
abbrev Rel (x3 x4 : Row) : Prop := ∃ (x5 : Fin (13 : ℕ)) (x6 : Fin (13 : ℕ)), (x5 = x6 ∨ x5 = x6 + (1 : Fin (13 : ℕ)) ∨ x5 = x6 + (3 : Fin (13 : ℕ)) ∨ x5 = x6 + (9 : Fin (13 : ℕ))) ∧ (x3 = Fin.castAdd (13 : ℕ) x5 ∧ x4 = Fin.natAdd (13 : ℕ) x6 ∨ x4 = Fin.castAdd (13 : ℕ) x5 ∧ x3 = Fin.natAdd (13 : ℕ) x6)

open PEqualNP.EdgeOwnership in
lemma pairInput_true {n : ℕ} (u v w : Fin n) : pairInput u v w = true ↔ w = u ∨ w = v := by
  simp [pairInput]

open PEqualNP.EdgeOwnership in
lemma graphFun_pair {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    graphFun G ∅ (pairInput u v) = true ↔ G.Adj u v := by
  simp only [graphFun, Finset.notMem_empty, false_and, exists_false, decide_false,
    Bool.false_or, decide_eq_true_eq, pairInput_true]
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (G.irrefl hab).elim
    · exact hab
    · exact hab.symm
    · exact (G.irrefl hab).elim
  · intro h
    exact ⟨u, v, h, Or.inl rfl, Or.inr rfl⟩


abbrev marked (v : Row) : Prop := v = 0 ∨ v = 1 ∨ v = 14
instance (p q : Row) : Decidable (Rel p q) := by unfold Rel; infer_instance
instance (v : Row) : Decidable (marked v) := by unfold marked; infer_instance

lemma representative_false : ∀ v : Row, marked v → ¬Rel 0 v := by decide +kernel

lemma noEdge (G : SimpleGraph Row) [DecidableRel G.Adj] (board : ∀ u v, G.Adj u v ↔ Rel u v)
    {v : Row} (hv : marked v) : graphFun G ∅ (pairInput 0 v) = false := by
  cases he : graphFun G ∅ (pairInput 0 v) with
  | false => rfl
  | true => exact (representative_false v hv ((board 0 v).mp ((graphFun_pair G 0 v).mp he))).elim

lemma marked_below (G : SimpleGraph Row) [DecidableRel G.Adj]
    (board : ∀ u v, G.Adj u v ↔ Rel u v) (C : Circuit) (j : Nat)
    (below : BelowF G C j) {v : Row} (hv : marked v) :
    gateVal 26 C j (pairInput 0 v) = false := by
  cases hh : gateVal 26 C j (pairInput 0 v) with
  | false => rfl
  | true =>
    have h := below (pairInput 0 v) hh
    rw [noEdge G board hv] at h
    contradiction


private def map0 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25]
private def map1 : List Nat := [12,0,1,2,3,4,5,6,7,8,9,10,11,25,13,14,15,16,17,18,19,20,21,22,23,24]
private def map2 : List Nat := [11,12,0,1,2,3,4,5,6,7,8,9,10,24,25,13,14,15,16,17,18,19,20,21,22,23]
private def map3 : List Nat := [10,11,12,0,1,2,3,4,5,6,7,8,9,23,24,25,13,14,15,16,17,18,19,20,21,22]
private def map4 : List Nat := [9,10,11,12,0,1,2,3,4,5,6,7,8,22,23,24,25,13,14,15,16,17,18,19,20,21]
private def map5 : List Nat := [8,9,10,11,12,0,1,2,3,4,5,6,7,21,22,23,24,25,13,14,15,16,17,18,19,20]
private def map6 : List Nat := [7,8,9,10,11,12,0,1,2,3,4,5,6,20,21,22,23,24,25,13,14,15,16,17,18,19]
private def map7 : List Nat := [6,7,8,9,10,11,12,0,1,2,3,4,5,19,20,21,22,23,24,25,13,14,15,16,17,18]
private def map8 : List Nat := [5,6,7,8,9,10,11,12,0,1,2,3,4,18,19,20,21,22,23,24,25,13,14,15,16,17]
private def map9 : List Nat := [4,5,6,7,8,9,10,11,12,0,1,2,3,17,18,19,20,21,22,23,24,25,13,14,15,16]
private def map10 : List Nat := [3,4,5,6,7,8,9,10,11,12,0,1,2,16,17,18,19,20,21,22,23,24,25,13,14,15]
private def map11 : List Nat := [2,3,4,5,6,7,8,9,10,11,12,0,1,15,16,17,18,19,20,21,22,23,24,25,13,14]
private def map12 : List Nat := [1,2,3,4,5,6,7,8,9,10,11,12,0,14,15,16,17,18,19,20,21,22,23,24,25,13]
private def map13 : List Nat := [13,25,24,23,22,21,20,19,18,17,16,15,14,0,12,11,10,9,8,7,6,5,4,3,2,1]
private def map14 : List Nat := [14,13,25,24,23,22,21,20,19,18,17,16,15,1,0,12,11,10,9,8,7,6,5,4,3,2]
private def map15 : List Nat := [15,14,13,25,24,23,22,21,20,19,18,17,16,2,1,0,12,11,10,9,8,7,6,5,4,3]
private def map16 : List Nat := [16,15,14,13,25,24,23,22,21,20,19,18,17,3,2,1,0,12,11,10,9,8,7,6,5,4]
private def map17 : List Nat := [17,16,15,14,13,25,24,23,22,21,20,19,18,4,3,2,1,0,12,11,10,9,8,7,6,5]
private def map18 : List Nat := [18,17,16,15,14,13,25,24,23,22,21,20,19,5,4,3,2,1,0,12,11,10,9,8,7,6]
private def map19 : List Nat := [19,18,17,16,15,14,13,25,24,23,22,21,20,6,5,4,3,2,1,0,12,11,10,9,8,7]
private def map20 : List Nat := [20,19,18,17,16,15,14,13,25,24,23,22,21,7,6,5,4,3,2,1,0,12,11,10,9,8]
private def map21 : List Nat := [21,20,19,18,17,16,15,14,13,25,24,23,22,8,7,6,5,4,3,2,1,0,12,11,10,9]
private def map22 : List Nat := [22,21,20,19,18,17,16,15,14,13,25,24,23,9,8,7,6,5,4,3,2,1,0,12,11,10]
private def map23 : List Nat := [23,22,21,20,19,18,17,16,15,14,13,25,24,10,9,8,7,6,5,4,3,2,1,0,12,11]
private def map24 : List Nat := [24,23,22,21,20,19,18,17,16,15,14,13,25,11,10,9,8,7,6,5,4,3,2,1,0,12]
private def map25 : List Nat := [25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]
private def map26 : List Nat := [0,2,1,8,4,5,11,7,3,12,10,6,9,25,14,18,21,17,15,24,20,16,22,23,19,13]
private def map27 : List Nat := [0,3,2,1,5,4,6,7,12,9,11,10,8,13,15,14,18,17,16,19,24,22,21,23,20,25]
private def map28 : List Nat := [0,2,4,12,1,3,11,9,5,8,10,6,7,25,14,16,24,13,15,21,22,18,20,23,19,17]
private def map29 : List Nat := [0,2,5,8,3,1,10,9,4,12,11,6,7,25,15,18,20,13,14,22,21,16,24,23,19,17]
private def map30 : List Nat := [0,2,5,12,11,10,1,6,4,8,3,9,7,25,15,22,24,23,14,18,16,21,20,13,19,17]
private def map31 : List Nat := [0,2,5,12,3,9,6,1,7,8,11,10,4,25,15,22,16,13,19,18,24,20,21,23,14,17]
private def map32 : List Nat := [0,2,3,12,5,4,10,7,1,8,11,6,9,25,15,16,22,17,14,20,24,18,21,23,19,13]
private def map33 : List Nat := [0,3,2,9,11,6,4,10,12,1,5,7,8,13,15,19,21,23,16,14,22,24,18,17,20,25]
private def map34 : List Nat := [0,2,4,12,10,6,9,11,7,8,1,3,5,25,14,16,22,23,19,21,24,20,18,13,15,17]
private def map35 : List Nat := [0,2,5,8,11,6,9,10,7,12,3,1,4,25,15,18,21,23,19,22,20,24,16,13,14,17]
private def map36 : List Nat := [0,2,3,12,11,6,7,10,9,8,5,4,1,25,15,16,24,23,19,20,22,21,18,17,14,13]
private def map37 : List Nat := [0,3,5,1,2,8,10,12,7,9,11,6,4,13,15,18,14,25,20,22,24,19,21,23,16,17]
private def map38 : List Nat := [0,1,5,3,8,2,10,12,4,9,6,11,7,13,18,15,20,25,14,22,16,21,19,23,24,17]
private def map39 : List Nat := [0,3,5,1,11,6,12,10,4,9,2,8,7,13,15,18,24,23,16,22,14,21,19,25,20,17]
private def map40 : List Nat := [0,3,5,9,2,12,6,8,4,1,11,10,7,13,15,22,19,25,16,18,21,14,24,23,20,17]
private def map41 : List Nat := [0,3,5,9,11,10,8,6,7,1,2,12,4,13,15,22,21,23,20,18,19,24,14,25,16,17]
private def map42 : List Nat := [0,1,5,3,6,11,12,10,7,9,8,2,4,13,18,15,16,23,24,22,20,19,21,25,14,17]
private def map43 : List Nat := [0,4,1,5,2,8,11,12,9,7,10,6,3,17,14,18,15,25,21,24,22,19,20,23,16,13]
private def map44 : List Nat := [0,5,1,4,8,2,11,12,3,7,6,10,9,17,18,14,21,25,15,24,16,20,19,23,22,13]
private def map45 : List Nat := [0,6,1,10,8,2,7,12,9,11,5,4,3,23,18,14,20,25,19,24,22,21,15,17,16,13]
private def map46 : List Nat := [0,7,1,4,12,2,6,8,9,5,11,10,3,17,24,14,16,25,19,18,21,22,15,23,20,13]
private def map47 : List Nat := [0,8,1,2,5,4,11,7,9,12,6,10,3,25,18,14,15,17,21,24,19,22,16,23,20,13]
private def map48 : List Nat := [0,9,2,1,6,10,5,11,12,3,7,4,8,13,19,14,18,23,22,15,24,16,20,17,21,25]
private def map49 : List Nat := [0,10,1,11,2,12,5,8,9,6,4,7,3,23,14,24,15,25,22,18,21,19,16,17,20,13]
private def map50 : List Nat := [0,11,1,10,12,2,5,8,3,6,7,4,9,23,24,14,22,25,15,18,20,16,19,17,21,13]
private def map51 : List Nat := [0,12,1,2,11,10,5,6,9,8,7,4,3,25,24,14,15,23,22,18,19,21,20,17,16,13]
private def map52 : List Nat := [0,3,4,1,12,2,11,8,5,9,6,10,7,13,16,14,24,25,15,21,18,22,19,23,20,17]
private def map53 : List Nat := [0,3,10,1,8,2,5,12,11,9,7,4,6,13,20,14,18,25,15,22,24,21,19,17,16,23]
private def map54 : List Nat := [0,9,4,1,8,2,6,12,7,3,11,10,5,13,21,14,18,25,19,16,24,20,15,23,22,17]
private def map55 : List Nat := [0,9,10,1,12,2,7,8,6,3,5,4,11,13,22,14,24,25,19,20,18,16,15,17,21,23]
private def map56 : List Nat := [0,1,11,3,12,2,4,8,10,9,7,5,6,13,24,15,16,25,14,21,20,22,19,17,18,23]
private def maps : List (List Nat) := [map0,map1,map2,map3,map4,map5,map6,map7,map8,map9,map10,map11,map12,map13,map14,map15,map16,map17,map18,map19,map20,map21,map22,map23,map24,map25,map26,map27,map28,map29,map30,map31,map32,map33,map34,map35,map36,map37,map38,map39,map40,map41,map42,map43,map44,map45,map46,map47,map48,map49,map50,map51,map52,map53,map54,map55,map56]
private def forward : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,0,0,26,27,28,29,30,31,32,33,34,35,36,0,0,27,37,0,38,33,39,40,41,0,42,0]
private def backward : List Nat := [0,12,11,10,9,8,7,6,5,4,3,2,1,13,14,15,16,17,18,19,20,21,22,23,24,25,0,0,26,27,43,44,45,46,47,48,49,50,51,0,0,27,52,0,38,48,53,54,55,0,56,0]
private def cells : List Nat := [42082304,17063936,34127872,1155072,2310144,4620288,9240576,18481152,36962304,6823936,13647872,27295744,54591488,523,1046,2092,4184,177,354,708,1416,2832,5664,3137,6274,4357]

private def edge (u v : Row) : Bool := (cells.getD u.val 0).testBit v.val
private def move (ls : List Nat) (k : Fin 52) (v : Row) : Row :=
  Fin.ofNat 26 ((maps.getD (ls.getD k.val 0) []).getD v.val v.val)
private abbrev f := move forward
private abbrev g := move backward

set_option maxHeartbeats 2000000 in
private lemma edge_spec : ∀ p q : Row, Rel p q ↔ edge p q = true := by decide +kernel
private lemma leftI : ∀ (k : Fin 52) (u : Row), g k (f k u) = u := by decide +kernel
private lemma rightI : ∀ (k : Fin 52) (u : Row), f k (g k u) = u := by decide +kernel
set_option maxHeartbeats 3000000 in
private lemma preserved : ∀ (k : Fin 52) (u v : Row), edge (f k u) (f k v) = edge u v := by decide +kernel

private def action (G : SimpleGraph Row) (board : ∀ u v, G.Adj u v ↔ Rel u v)
    (k : Fin 52) : G ≃g G where
  toFun := f k
  invFun := g k
  left_inv := leftI k
  right_inv := rightI k
  map_rel_iff' := by
    intro u v
    change G.Adj (f k u) (f k v) ↔ G.Adj u v
    rw [board, board, edge_spec, edge_spec, preserved]

private def first (p : Row) : Fin 52 := ⟨p.val, by have := p.isLt; omega⟩
private def second (v : Row) : Fin 52 := ⟨26+v.val, by have := v.isLt; omega⟩
private lemma hit : ∀ p q : Row, edge p q = false →
    let y := f (first p) q
    f (second y) (f (first p) p) = 0 ∧ marked (f (second y) y) := by decide +kernel

theorem orbit_cover (G : SimpleGraph Row) (board : ∀ u v, G.Adj u v ↔ Rel u v)
    (p q : Row) (bad : ¬G.Adj p q) : ∃ a : G ≃g G, a p = 0 ∧ marked (a q) := by
  have he : edge p q = false := by
    cases hv : edge p q with
    | false => rfl
    | true => exact (bad ((board p q).mpr ((edge_spec p q).mpr hv))).elim
  let k := first p
  let l := second (f k q)
  exact ⟨(action G board k).trans (action G board l), hit p q he⟩
end PEqualNP.Outside.L_meta_18053.Board
