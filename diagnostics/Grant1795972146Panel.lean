import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17677.Panel
open PEqualNP.HeptadCover
abbrev I := Fin 13
abbrev V := I ⊕ I
abbrev E := I × I
def dyad (e : E) : Finset V := {Sum.inl e.1, Sum.inr e.2}
abbrev Clear (U : Finset V) := ∀ p ∈ U.toLeft, ∀ l ∈ U.toRight, p ∉ singerLines3 l
abbrev Good (U : Finset V) := Clear U ∧ U.toRight.card ≤ 3 ∧
  (∀ l : I, (U.toLeft ∩ singerLines3 l).card ≤ 2) ∧
   ∀ p : I, (U.toRight.filter (fun l => p ∈ singerLines3 l)).card ≤ 2
def overlaps (a b : E) : Prop := a.1 ∈ singerLines3 b.2 ∨ b.1 ∈ singerLines3 a.2
instance (a b : E) : Decidable (overlaps a b) := by unfold overlaps; infer_instance
def vs (x : V) : Fin 26 := x.elim (Fin.castAdd 13) (Fin.natAdd 13)
def panel : Fin 30 → E × E × E := ![((0,1), (1,2), (2,8)), ((0,3), (4,2), (10,4)), ((3,5), (9,7), (12,0)), ((4,10), (6,12), (11,6)), ((3,8), (8,1), (9,12)), ((5,3), (7,5), (10,4)), ((4,2), (7,1), (10,8)), ((0,6), (1,10), (10,12)), ((2,10), (6,4), (11,3)), ((0,5), (5,7), (8,3)), ((2,9), (5,10), (8,2)), ((0,1), (4,5), (11,4)), ((1,2), (2,11), (12,5)), ((0,3), (3,1), (7,0)), ((0,2), (5,8), (11,3)), ((0,3), (4,11), (6,8)), ((0,7), (3,8), (6,0)), ((1,2), (3,4), (8,0)), ((1,2), (6,1), (10,11)), ((1,7), (7,9), (12,0)), ((2,9), (10,2), (11,12)), ((0,1), (9,10), (11,12)), ((0,9), (9,11), (12,4)), ((3,4), (4,5), (5,11)), ((2,8), (8,1), (10,6)), ((4,5), (5,0), (8,2)), ((3,9), (7,3), (9,11)), ((5,6), (6,7), (8,4)), ((1,3), (4,7), (7,0)), ((0,3), (1,10), (2,0))]
def choose : Fin 26 → Fin 26 → Fin 30 := ![![0, 14, 15, 24, 12, 24, 0, 0, 18, 9, 12, 9, 6, 0, 9, 6, 0, 0, 6, 9, 0, 0, 0, 0, 9, 0], ![14, 1, 8, 3, 3, 7, 20, 10, 1, 8, 14, 27, 27, 0, 0, 1, 7, 8, 0, 1, 3, 7, 3, 10, 0, 3], ![15, 8, 2, 22, 2, 15, 16, 29, 8, 9, 5, 19, 2, 5, 0, 0, 5, 2, 2, 0, 8, 5, 8, 2, 9, 0], ![24, 3, 22, 3, 7, 4, 4, 21, 22, 23, 23, 11, 24, 0, 4, 0, 0, 4, 11, 7, 0, 7, 3, 4, 4, 3], ![12, 3, 2, 7, 2, 3, 20, 20, 10, 12, 25, 19, 25, 3, 0, 7, 0, 0, 2, 7, 3, 0, 3, 2, 10, 3], ![24, 7, 15, 4, 3, 3, 16, 4, 13, 21, 15, 28, 16, 3, 4, 0, 7, 0, 0, 7, 3, 7, 0, 4, 4, 3], ![0, 20, 16, 4, 20, 16, 0, 6, 22, 18, 17, 19, 0, 6, 4, 6, 0, 4, 0, 0, 0, 0, 0, 0, 4, 6], ![0, 10, 29, 21, 20, 4, 6, 0, 10, 21, 14, 13, 6, 6, 4, 6, 0, 0, 6, 0, 0, 0, 0, 4, 0, 6], ![18, 1, 8, 22, 10, 13, 22, 10, 1, 18, 1, 13, 17, 8, 13, 1, 10, 8, 0, 1, 0, 0, 8, 10, 1, 0], ![9, 8, 9, 23, 12, 21, 18, 21, 18, 1, 1, 5, 11, 0, 9, 1, 5, 8, 1, 0, 8, 0, 0, 12, 1, 5], ![12, 14, 5, 23, 25, 15, 17, 14, 1, 1, 1, 5, 17, 5, 0, 1, 5, 12, 1, 1, 0, 5, 0, 0, 1, 5], ![9, 27, 19, 11, 19, 28, 19, 13, 13, 5, 5, 2, 2, 5, 2, 0, 5, 2, 2, 9, 11, 0, 11, 0, 0, 5], ![6, 27, 2, 24, 25, 16, 0, 6, 17, 11, 17, 2, 0, 6, 2, 6, 0, 2, 2, 11, 0, 0, 0, 2, 0, 0], ![0, 0, 5, 0, 3, 3, 6, 6, 8, 0, 5, 5, 6, 3, 27, 6, 5, 24, 20, 25, 3, 5, 8, 10, 10, 6], ![9, 0, 0, 4, 0, 4, 4, 4, 13, 9, 0, 2, 2, 27, 2, 22, 9, 2, 21, 9, 14, 16, 13, 4, 4, 26], ![6, 1, 0, 0, 7, 0, 6, 6, 1, 1, 1, 0, 6, 6, 22, 1, 7, 18, 6, 1, 22, 19, 15, 19, 1, 28], ![0, 7, 5, 0, 0, 7, 0, 0, 10, 5, 5, 5, 0, 5, 9, 7, 0, 20, 20, 14, 21, 7, 0, 10, 9, 5], ![0, 8, 2, 4, 0, 0, 4, 0, 8, 8, 12, 2, 2, 24, 2, 18, 20, 2, 2, 17, 8, 12, 8, 12, 4, 18], ![6, 0, 2, 11, 2, 0, 0, 6, 0, 1, 1, 2, 2, 20, 21, 6, 20, 2, 1, 11, 11, 13, 13, 2, 1, 26], ![9, 1, 0, 7, 7, 7, 0, 0, 1, 0, 1, 9, 11, 25, 9, 1, 14, 17, 11, 1, 14, 7, 11, 17, 25, 23], ![0, 3, 8, 0, 3, 3, 0, 0, 0, 8, 0, 11, 0, 3, 14, 22, 21, 8, 11, 14, 0, 0, 15, 12, 15, 3], ![0, 7, 5, 7, 0, 7, 0, 0, 0, 0, 5, 0, 0, 5, 16, 19, 7, 12, 13, 7, 0, 0, 0, 19, 16, 18], ![0, 3, 8, 3, 3, 0, 0, 0, 8, 0, 0, 11, 0, 8, 13, 15, 0, 8, 13, 11, 15, 0, 0, 17, 16, 3], ![0, 10, 2, 4, 2, 4, 0, 4, 10, 12, 0, 0, 2, 10, 4, 19, 10, 12, 2, 17, 12, 19, 17, 2, 23, 26], ![9, 0, 9, 4, 10, 4, 4, 0, 1, 1, 1, 0, 0, 10, 4, 1, 9, 4, 1, 25, 15, 16, 16, 23, 1, 23], ![0, 3, 0, 3, 3, 3, 6, 6, 0, 5, 5, 5, 0, 6, 26, 28, 5, 18, 26, 23, 3, 18, 3, 26, 23, 3]]

abbrev Pass (u v : V) := let tr := panel (choose (vs u) (vs v))
  (Clear {u,v} → Good (dyad tr.1 ∪ {u,v}) ∧ Good (dyad tr.2.1 ∪ {u,v}) ∧ Good (dyad tr.2.2 ∪ {u,v}))
abbrev Linked (t : E × E × E) := overlaps t.1 t.2.1 ∧ overlaps t.2.1 t.2.2 ∧ overlaps t.1 t.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem linked : ∀ i, Linked (panel i) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_0_inl : ∀ j : I, Pass (Sum.inl 0) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_0_inr : ∀ j : I, Pass (Sum.inl 0) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_1_inl : ∀ j : I, Pass (Sum.inl 1) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_1_inr : ∀ j : I, Pass (Sum.inl 1) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_2_inl : ∀ j : I, Pass (Sum.inl 2) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_2_inr : ∀ j : I, Pass (Sum.inl 2) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_3_inl : ∀ j : I, Pass (Sum.inl 3) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_3_inr : ∀ j : I, Pass (Sum.inl 3) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_4_inl : ∀ j : I, Pass (Sum.inl 4) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_4_inr : ∀ j : I, Pass (Sum.inl 4) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_5_inl : ∀ j : I, Pass (Sum.inl 5) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_5_inr : ∀ j : I, Pass (Sum.inl 5) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_6_inl : ∀ j : I, Pass (Sum.inl 6) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_6_inr : ∀ j : I, Pass (Sum.inl 6) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_7_inl : ∀ j : I, Pass (Sum.inl 7) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_7_inr : ∀ j : I, Pass (Sum.inl 7) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_8_inl : ∀ j : I, Pass (Sum.inl 8) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_8_inr : ∀ j : I, Pass (Sum.inl 8) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_9_inl : ∀ j : I, Pass (Sum.inl 9) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_9_inr : ∀ j : I, Pass (Sum.inl 9) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_10_inl : ∀ j : I, Pass (Sum.inl 10) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_10_inr : ∀ j : I, Pass (Sum.inl 10) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_11_inl : ∀ j : I, Pass (Sum.inl 11) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_11_inr : ∀ j : I, Pass (Sum.inl 11) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_12_inl : ∀ j : I, Pass (Sum.inl 12) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inl_12_inr : ∀ j : I, Pass (Sum.inl 12) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_0_inl : ∀ j : I, Pass (Sum.inr 0) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_0_inr : ∀ j : I, Pass (Sum.inr 0) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_1_inl : ∀ j : I, Pass (Sum.inr 1) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_1_inr : ∀ j : I, Pass (Sum.inr 1) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_2_inl : ∀ j : I, Pass (Sum.inr 2) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_2_inr : ∀ j : I, Pass (Sum.inr 2) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_3_inl : ∀ j : I, Pass (Sum.inr 3) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_3_inr : ∀ j : I, Pass (Sum.inr 3) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_4_inl : ∀ j : I, Pass (Sum.inr 4) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_4_inr : ∀ j : I, Pass (Sum.inr 4) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_5_inl : ∀ j : I, Pass (Sum.inr 5) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_5_inr : ∀ j : I, Pass (Sum.inr 5) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_6_inl : ∀ j : I, Pass (Sum.inr 6) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_6_inr : ∀ j : I, Pass (Sum.inr 6) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_7_inl : ∀ j : I, Pass (Sum.inr 7) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_7_inr : ∀ j : I, Pass (Sum.inr 7) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_8_inl : ∀ j : I, Pass (Sum.inr 8) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_8_inr : ∀ j : I, Pass (Sum.inr 8) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_9_inl : ∀ j : I, Pass (Sum.inr 9) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_9_inr : ∀ j : I, Pass (Sum.inr 9) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_10_inl : ∀ j : I, Pass (Sum.inr 10) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_10_inr : ∀ j : I, Pass (Sum.inr 10) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_11_inl : ∀ j : I, Pass (Sum.inr 11) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_11_inr : ∀ j : I, Pass (Sum.inr 11) (Sum.inr j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_12_inl : ∀ j : I, Pass (Sum.inr 12) (Sum.inl j) := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem row_inr_12_inr : ∀ j : I, Pass (Sum.inr 12) (Sum.inr j) := by decide +kernel
theorem all_inl_inl : ∀ i j : I, Pass (Sum.inl i) (Sum.inl j) := by
  intro i
  fin_cases i
  · exact row_inl_0_inl
  · exact row_inl_1_inl
  · exact row_inl_2_inl
  · exact row_inl_3_inl
  · exact row_inl_4_inl
  · exact row_inl_5_inl
  · exact row_inl_6_inl
  · exact row_inl_7_inl
  · exact row_inl_8_inl
  · exact row_inl_9_inl
  · exact row_inl_10_inl
  · exact row_inl_11_inl
  · exact row_inl_12_inl
theorem all_inl_inr : ∀ i j : I, Pass (Sum.inl i) (Sum.inr j) := by
  intro i
  fin_cases i
  · exact row_inl_0_inr
  · exact row_inl_1_inr
  · exact row_inl_2_inr
  · exact row_inl_3_inr
  · exact row_inl_4_inr
  · exact row_inl_5_inr
  · exact row_inl_6_inr
  · exact row_inl_7_inr
  · exact row_inl_8_inr
  · exact row_inl_9_inr
  · exact row_inl_10_inr
  · exact row_inl_11_inr
  · exact row_inl_12_inr
theorem all_inr_inl : ∀ i j : I, Pass (Sum.inr i) (Sum.inl j) := by
  intro i
  fin_cases i
  · exact row_inr_0_inl
  · exact row_inr_1_inl
  · exact row_inr_2_inl
  · exact row_inr_3_inl
  · exact row_inr_4_inl
  · exact row_inr_5_inl
  · exact row_inr_6_inl
  · exact row_inr_7_inl
  · exact row_inr_8_inl
  · exact row_inr_9_inl
  · exact row_inr_10_inl
  · exact row_inr_11_inl
  · exact row_inr_12_inl
theorem all_inr_inr : ∀ i j : I, Pass (Sum.inr i) (Sum.inr j) := by
  intro i
  fin_cases i
  · exact row_inr_0_inr
  · exact row_inr_1_inr
  · exact row_inr_2_inr
  · exact row_inr_3_inr
  · exact row_inr_4_inr
  · exact row_inr_5_inr
  · exact row_inr_6_inr
  · exact row_inr_7_inr
  · exact row_inr_8_inr
  · exact row_inr_9_inr
  · exact row_inr_10_inr
  · exact row_inr_11_inr
  · exact row_inr_12_inr

theorem allPass : ∀ u v : V, Pass u v := by
  rintro (u|u) (v|v)
  · exact all_inl_inl u v
  · exact all_inl_inr u v
  · exact all_inr_inl u v
  · exact all_inr_inr u v
end PEqualNP.Outside.L_meta_17677.Panel
