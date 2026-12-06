import Mathlib.Data.Fin.Basic

namespace PEqualNP.Outside.L_lib_26397

def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (1, 8), (2, 8), (2, 9), (2, 10), (3, 10), (3, 11), (3, 12), (4, 12), (4, 13), (4, 14), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 17), (7, 18), (8, 17), (9, 17), (9, 19), (9, 20), (10, 20), (11, 16), (11, 20), (11, 21), (12, 21), (13, 21), (13, 22), (13, 23), (14, 23), (15, 23), (15, 24), (16, 18), (16, 24), (17, 22), (18, 21), (18, 22), (19, 22), (19, 23), (19, 24), (20, 24)]

def Valid (col : ℕ → Fin 3) (a b c : Fin 3) : Prop :=
  (∀ e ∈ edges, col e.1 ≠ col e.2) ∧ (∀ x : Fin 3, x = a ∨ x = b ∨ x = c)

theorem thirdColor : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  decide

variable {col : ℕ → Fin 3} {a b c : Fin 3}

theorem splitColor (h : Valid col a b c) (v : ℕ)
    (ha : col v = a → False) (hb : col v = b → False) (hc : col v = c → False) : False :=
  (h.2 (col v)).elim ha (fun hbc => hbc.elim hb hc)

theorem edgeConflict (h : Valid col a b c) {u v : ℕ} (edge : (u, v) ∈ edges)
    {z : Fin 3} (hu : col u = z) (hv : col v = z) : False :=
  h.1 (u, v) edge (hu.trans hv.symm)

theorem edge0_1 (h : Valid col a b c) {z : Fin 3} (hu : col 0 = z) (hv : col 1 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge0_2 (h : Valid col a b c) {z : Fin 3} (hu : col 0 = z) (hv : col 2 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge0_3 (h : Valid col a b c) {z : Fin 3} (hu : col 0 = z) (hv : col 3 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge0_4 (h : Valid col a b c) {z : Fin 3} (hu : col 0 = z) (hv : col 4 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge0_5 (h : Valid col a b c) {z : Fin 3} (hu : col 0 = z) (hv : col 5 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge0_6 (h : Valid col a b c) {z : Fin 3} (hu : col 0 = z) (hv : col 6 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge1_7 (h : Valid col a b c) {z : Fin 3} (hu : col 1 = z) (hv : col 7 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge1_8 (h : Valid col a b c) {z : Fin 3} (hu : col 1 = z) (hv : col 8 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge2_8 (h : Valid col a b c) {z : Fin 3} (hu : col 2 = z) (hv : col 8 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge2_9 (h : Valid col a b c) {z : Fin 3} (hu : col 2 = z) (hv : col 9 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge2_10 (h : Valid col a b c) {z : Fin 3} (hu : col 2 = z) (hv : col 10 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge3_10 (h : Valid col a b c) {z : Fin 3} (hu : col 3 = z) (hv : col 10 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge3_11 (h : Valid col a b c) {z : Fin 3} (hu : col 3 = z) (hv : col 11 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge3_12 (h : Valid col a b c) {z : Fin 3} (hu : col 3 = z) (hv : col 12 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge4_12 (h : Valid col a b c) {z : Fin 3} (hu : col 4 = z) (hv : col 12 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge4_13 (h : Valid col a b c) {z : Fin 3} (hu : col 4 = z) (hv : col 13 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge4_14 (h : Valid col a b c) {z : Fin 3} (hu : col 4 = z) (hv : col 14 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge5_14 (h : Valid col a b c) {z : Fin 3} (hu : col 5 = z) (hv : col 14 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge5_15 (h : Valid col a b c) {z : Fin 3} (hu : col 5 = z) (hv : col 15 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge6_7 (h : Valid col a b c) {z : Fin 3} (hu : col 6 = z) (hv : col 7 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge6_15 (h : Valid col a b c) {z : Fin 3} (hu : col 6 = z) (hv : col 15 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge6_16 (h : Valid col a b c) {z : Fin 3} (hu : col 6 = z) (hv : col 16 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge7_17 (h : Valid col a b c) {z : Fin 3} (hu : col 7 = z) (hv : col 17 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge7_18 (h : Valid col a b c) {z : Fin 3} (hu : col 7 = z) (hv : col 18 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge8_17 (h : Valid col a b c) {z : Fin 3} (hu : col 8 = z) (hv : col 17 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge9_17 (h : Valid col a b c) {z : Fin 3} (hu : col 9 = z) (hv : col 17 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge9_19 (h : Valid col a b c) {z : Fin 3} (hu : col 9 = z) (hv : col 19 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge9_20 (h : Valid col a b c) {z : Fin 3} (hu : col 9 = z) (hv : col 20 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge10_20 (h : Valid col a b c) {z : Fin 3} (hu : col 10 = z) (hv : col 20 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge11_20 (h : Valid col a b c) {z : Fin 3} (hu : col 11 = z) (hv : col 20 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge11_21 (h : Valid col a b c) {z : Fin 3} (hu : col 11 = z) (hv : col 21 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge12_21 (h : Valid col a b c) {z : Fin 3} (hu : col 12 = z) (hv : col 21 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge13_21 (h : Valid col a b c) {z : Fin 3} (hu : col 13 = z) (hv : col 21 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge13_22 (h : Valid col a b c) {z : Fin 3} (hu : col 13 = z) (hv : col 22 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge13_23 (h : Valid col a b c) {z : Fin 3} (hu : col 13 = z) (hv : col 23 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge14_23 (h : Valid col a b c) {z : Fin 3} (hu : col 14 = z) (hv : col 23 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge15_23 (h : Valid col a b c) {z : Fin 3} (hu : col 15 = z) (hv : col 23 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge15_24 (h : Valid col a b c) {z : Fin 3} (hu : col 15 = z) (hv : col 24 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge16_18 (h : Valid col a b c) {z : Fin 3} (hu : col 16 = z) (hv : col 18 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge16_24 (h : Valid col a b c) {z : Fin 3} (hu : col 16 = z) (hv : col 24 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge17_22 (h : Valid col a b c) {z : Fin 3} (hu : col 17 = z) (hv : col 22 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge18_21 (h : Valid col a b c) {z : Fin 3} (hu : col 18 = z) (hv : col 21 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge18_22 (h : Valid col a b c) {z : Fin 3} (hu : col 18 = z) (hv : col 22 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge19_22 (h : Valid col a b c) {z : Fin 3} (hu : col 19 = z) (hv : col 22 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge19_23 (h : Valid col a b c) {z : Fin 3} (hu : col 19 = z) (hv : col 23 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge19_24 (h : Valid col a b c) {z : Fin 3} (hu : col 19 = z) (hv : col 24 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem edge20_24 (h : Valid col a b c) {z : Fin 3} (hu : col 20 = z) (hv : col 24 = z) : False :=
  edgeConflict h (by decide) hu hv

theorem exclude1 (h : Valid col a b c)
    (h1 : col 1 = a) (h2 : col 2 = c) (h17 : col 17 = b) : False :=
  splitColor h 8
    (fun h8 => edge1_8 h h1 h8)
    (fun h8 => edge8_17 h h8 h17)
    (fun h8 => edge2_8 h h2 h8)

theorem exclude2 (h : Valid col a b c)
    (h0 : col 0 = b) (h2 : col 2 = c) (h7 : col 7 = c) (h17 : col 17 = b) : False :=
  splitColor h 1
    (fun h1 => exclude1 h h1 h2 h17)
    (fun h1 => edge0_1 h h0 h1)
    (fun h1 => edge1_7 h h1 h7)

theorem exclude3 (h : Valid col a b c)
    (h0 : col 0 = b) (h2 : col 2 = c) (h6 : col 6 = a) (h17 : col 17 = b) : False :=
  splitColor h 7
    (fun h7 => edge6_7 h h6 h7)
    (fun h7 => edge7_17 h h7 h17)
    (fun h7 => exclude2 h h0 h2 h7 h17)

theorem exclude4 (h : Valid col a b c)
    (h0 : col 0 = b) (h2 : col 2 = c) (h6 : col 6 = a) (h9 : col 9 = a) (h22 : col 22 = c) : False :=
  splitColor h 17
    (fun h17 => edge9_17 h h9 h17)
    (fun h17 => exclude3 h h0 h2 h6 h17)
    (fun h17 => edge17_22 h h17 h22)

theorem exclude5 (h : Valid col a b c)
    (h0 : col 0 = b) (h2 : col 2 = c) (h6 : col 6 = a) (h20 : col 20 = b) (h22 : col 22 = c) : False :=
  splitColor h 9
    (fun h9 => exclude4 h h0 h2 h6 h9 h22)
    (fun h9 => edge9_20 h h9 h20)
    (fun h9 => edge2_9 h h2 h9)

theorem exclude6 (h : Valid col a b c)
    (h0 : col 0 = b) (h6 : col 6 = a) (h10 : col 10 = a) (h20 : col 20 = b) (h22 : col 22 = c) : False :=
  splitColor h 2
    (fun h2 => edge2_10 h h2 h10)
    (fun h2 => edge0_2 h h0 h2)
    (fun h2 => exclude5 h h0 h2 h6 h20 h22)

theorem exclude7 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = a) (h20 : col 20 = b) (h22 : col 22 = c) : False :=
  splitColor h 10
    (fun h10 => exclude6 h h0 h6 h10 h20 h22)
    (fun h10 => edge10_20 h h10 h20)
    (fun h10 => edge3_10 h h3 h10)

theorem exclude8 (h : Valid col a b c)
    (h0 : col 0 = b) (h6 : col 6 = a) (h9 : col 9 = a) (h17 : col 17 = b) : False :=
  splitColor h 2
    (fun h2 => edge2_9 h h2 h9)
    (fun h2 => edge0_2 h h0 h2)
    (fun h2 => exclude3 h h0 h2 h6 h17)

theorem exclude9 (h : Valid col a b c)
    (h0 : col 0 = b) (h6 : col 6 = a) (h9 : col 9 = a) (h22 : col 22 = c) : False :=
  splitColor h 17
    (fun h17 => edge9_17 h h9 h17)
    (fun h17 => exclude8 h h0 h6 h9 h17)
    (fun h17 => edge17_22 h h17 h22)

theorem exclude10 (h : Valid col a b c)
    (h0 : col 0 = b) (h6 : col 6 = a) (h19 : col 19 = b) (h20 : col 20 = c) (h22 : col 22 = c) : False :=
  splitColor h 9
    (fun h9 => exclude9 h h0 h6 h9 h22)
    (fun h9 => edge9_19 h h9 h19)
    (fun h9 => edge9_20 h h9 h20)

theorem exclude11 (h : Valid col a b c)
    (h0 : col 0 = b) (h6 : col 6 = a) (h20 : col 20 = c) (h22 : col 22 = c) (h24 : col 24 = a) : False :=
  splitColor h 19
    (fun h19 => edge19_24 h h19 h24)
    (fun h19 => exclude10 h h0 h6 h19 h20 h22)
    (fun h19 => edge19_22 h h19 h22)

theorem exclude12 (h : Valid col a b c)
    (h0 : col 0 = b) (h6 : col 6 = a) (h16 : col 16 = b) (h20 : col 20 = c) (h22 : col 22 = c) : False :=
  splitColor h 24
    (fun h24 => exclude11 h h0 h6 h20 h22 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => edge20_24 h h20 h24)

theorem exclude13 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = c) : False :=
  splitColor h 20
    (fun h20 => edge11_20 h h11 h20)
    (fun h20 => exclude7 h h0 h3 h6 h20 h22)
    (fun h20 => exclude12 h h0 h6 h16 h20 h22)

theorem exclude14 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) (h18 : col 18 = a) : False :=
  splitColor h 22
    (fun h22 => edge18_22 h h18 h22)
    (fun h22 => edge13_22 h h13 h22)
    (fun h22 => exclude13 h h0 h3 h6 h11 h16 h22)

theorem exclude15 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) (h21 : col 21 = c) : False :=
  splitColor h 18
    (fun h18 => exclude14 h h0 h3 h6 h11 h13 h16 h18)
    (fun h18 => edge16_18 h h16 h18)
    (fun h18 => edge18_21 h h18 h21)

theorem exclude16 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = a) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) (h21 : col 21 = c) : False :=
  splitColor h 13
    (fun h13 => edge4_13 h h4 h13)
    (fun h13 => exclude15 h h0 h3 h6 h11 h13 h16 h21)
    (fun h13 => edge13_21 h h13 h21)

theorem exclude17 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = a) (h6 : col 6 = a) (h11 : col 11 = a) (h12 : col 12 = b) (h16 : col 16 = b) : False :=
  splitColor h 21
    (fun h21 => edge11_21 h h11 h21)
    (fun h21 => edge12_21 h h12 h21)
    (fun h21 => exclude16 h h0 h3 h4 h6 h11 h16 h21)

theorem exclude18 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = a) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 12
    (fun h12 => edge4_12 h h4 h12)
    (fun h12 => exclude17 h h0 h3 h4 h6 h11 h12 h16)
    (fun h12 => edge3_12 h h3 h12)

theorem exclude19 (h : Valid col a b c)
    (h2 : col 2 = a) (h3 : col 3 = c) (h20 : col 20 = b) : False :=
  splitColor h 10
    (fun h10 => edge2_10 h h2 h10)
    (fun h10 => edge10_20 h h10 h20)
    (fun h10 => edge3_10 h h3 h10)

theorem exclude20 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h9 : col 9 = c) (h20 : col 20 = b) : False :=
  splitColor h 2
    (fun h2 => exclude19 h h2 h3 h20)
    (fun h2 => edge0_2 h h0 h2)
    (fun h2 => edge2_9 h h2 h9)

theorem exclude21 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h19 : col 19 = a) (h20 : col 20 = b) : False :=
  splitColor h 9
    (fun h9 => edge9_19 h h9 h19)
    (fun h9 => edge9_20 h h9 h20)
    (fun h9 => exclude20 h h0 h3 h9 h20)

theorem exclude22 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h11 : col 11 = a) (h19 : col 19 = a) (h24 : col 24 = c) : False :=
  splitColor h 20
    (fun h20 => edge11_20 h h11 h20)
    (fun h20 => exclude21 h h0 h3 h19 h20)
    (fun h20 => edge20_24 h h20 h24)

theorem exclude23 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h19 : col 19 = a) : False :=
  splitColor h 24
    (fun h24 => edge19_24 h h19 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => exclude22 h h0 h3 h11 h19 h24)

theorem exclude24 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = b) (h23 : col 23 = c) : False :=
  splitColor h 19
    (fun h19 => exclude23 h h0 h3 h11 h16 h19)
    (fun h19 => edge19_22 h h19 h22)
    (fun h19 => edge19_23 h h19 h23)

theorem exclude25 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h11 : col 11 = a) (h13 : col 13 = a) (h15 : col 15 = b) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 23
    (fun h23 => edge13_23 h h13 h23)
    (fun h23 => edge15_23 h h15 h23)
    (fun h23 => exclude24 h h0 h3 h11 h16 h22 h23)

theorem exclude26 (h : Valid col a b c)
    (h4 : col 4 = c) (h5 : col 5 = a) (h23 : col 23 = b) : False :=
  splitColor h 14
    (fun h14 => edge5_14 h h5 h14)
    (fun h14 => edge14_23 h h14 h23)
    (fun h14 => edge4_14 h h4 h14)

theorem exclude27 (h : Valid col a b c)
    (h0 : col 0 = b) (h4 : col 4 = c) (h15 : col 15 = c) (h23 : col 23 = b) : False :=
  splitColor h 5
    (fun h5 => exclude26 h h4 h5 h23)
    (fun h5 => edge0_5 h h0 h5)
    (fun h5 => edge5_15 h h5 h15)

theorem exclude28 (h : Valid col a b c)
    (h0 : col 0 = b) (h4 : col 4 = c) (h13 : col 13 = a) (h15 : col 15 = c) : False :=
  splitColor h 23
    (fun h23 => edge13_23 h h13 h23)
    (fun h23 => exclude27 h h0 h4 h15 h23)
    (fun h23 => edge15_23 h h15 h23)

theorem exclude29 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = a) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 15
    (fun h15 => edge6_15 h h6 h15)
    (fun h15 => exclude25 h h0 h3 h11 h13 h15 h16 h22)
    (fun h15 => exclude28 h h0 h4 h13 h15)

theorem exclude30 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = a) (h16 : col 16 = b) : False :=
  splitColor h 22
    (fun h22 => edge13_22 h h13 h22)
    (fun h22 => exclude29 h h0 h3 h4 h6 h11 h13 h16 h22)
    (fun h22 => exclude13 h h0 h3 h6 h11 h16 h22)

theorem exclude31 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) : False :=
  splitColor h 21
    (fun h21 => edge11_21 h h11 h21)
    (fun h21 => edge13_21 h h13 h21)
    (fun h21 => exclude15 h h0 h3 h6 h11 h13 h16 h21)

theorem exclude32 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 13
    (fun h13 => exclude30 h h0 h3 h4 h6 h11 h13 h16)
    (fun h13 => exclude31 h h0 h3 h6 h11 h13 h16)
    (fun h13 => edge4_13 h h4 h13)

theorem exclude33 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 4
    (fun h4 => exclude18 h h0 h3 h4 h6 h11 h16)
    (fun h4 => edge0_4 h h0 h4)
    (fun h4 => exclude32 h h0 h3 h4 h6 h11 h16)

theorem exclude34 (h : Valid col a b c)
    (h0 : col 0 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 3
    (fun h3 => edge3_11 h h3 h11)
    (fun h3 => edge0_3 h h0 h3)
    (fun h3 => exclude33 h h0 h3 h6 h11 h16)

theorem exclude35 (h : Valid col a b c)
    (h2 : col 2 = a) (h3 : col 3 = b) (h20 : col 20 = c) : False :=
  splitColor h 10
    (fun h10 => edge2_10 h h2 h10)
    (fun h10 => edge3_10 h h3 h10)
    (fun h10 => edge10_20 h h10 h20)

theorem exclude36 (h : Valid col a b c)
    (h2 : col 2 = a) (h3 : col 3 = b) (h9 : col 9 = b) (h11 : col 11 = a) : False :=
  splitColor h 20
    (fun h20 => edge11_20 h h11 h20)
    (fun h20 => edge9_20 h h9 h20)
    (fun h20 => exclude35 h h2 h3 h20)

theorem exclude37 (h : Valid col a b c)
    (h2 : col 2 = a) (h3 : col 3 = b) (h11 : col 11 = a) (h17 : col 17 = c) : False :=
  splitColor h 9
    (fun h9 => edge2_9 h h2 h9)
    (fun h9 => exclude36 h h2 h3 h9 h11)
    (fun h9 => edge9_17 h h9 h17)

theorem exclude38 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h8 : col 8 = b) (h11 : col 11 = a) (h17 : col 17 = c) : False :=
  splitColor h 2
    (fun h2 => exclude37 h h2 h3 h11 h17)
    (fun h2 => edge2_8 h h2 h8)
    (fun h2 => edge0_2 h h0 h2)

theorem exclude39 (h : Valid col a b c)
    (h0 : col 0 = c) (h1 : col 1 = a) (h3 : col 3 = b) (h11 : col 11 = a) (h17 : col 17 = c) : False :=
  splitColor h 8
    (fun h8 => edge1_8 h h1 h8)
    (fun h8 => exclude38 h h0 h3 h8 h11 h17)
    (fun h8 => edge8_17 h h8 h17)

theorem exclude40 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h7 : col 7 = b) (h11 : col 11 = a) (h17 : col 17 = c) : False :=
  splitColor h 1
    (fun h1 => exclude39 h h0 h1 h3 h11 h17)
    (fun h1 => edge1_7 h h1 h7)
    (fun h1 => edge0_1 h h0 h1)

theorem exclude41 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h7 : col 7 = b) (h11 : col 11 = a) (h22 : col 22 = a) : False :=
  splitColor h 17
    (fun h17 => edge17_22 h h17 h22)
    (fun h17 => edge7_17 h h7 h17)
    (fun h17 => exclude40 h h0 h3 h7 h11 h17)

theorem exclude42 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h18 : col 18 = c) (h22 : col 22 = a) : False :=
  splitColor h 7
    (fun h7 => edge6_7 h h6 h7)
    (fun h7 => exclude41 h h0 h3 h7 h11 h22)
    (fun h7 => edge7_18 h h7 h18)

theorem exclude43 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = a) : False :=
  splitColor h 18
    (fun h18 => edge18_22 h h18 h22)
    (fun h18 => edge16_18 h h16 h18)
    (fun h18 => exclude42 h h0 h3 h6 h11 h18 h22)

theorem exclude44 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h9 : col 9 = b) (h11 : col 11 = a) : False :=
  splitColor h 2
    (fun h2 => exclude36 h h2 h3 h9 h11)
    (fun h2 => edge2_9 h h2 h9)
    (fun h2 => edge0_2 h h0 h2)

theorem exclude45 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h11 : col 11 = a) (h17 : col 17 = a) (h19 : col 19 = c) : False :=
  splitColor h 9
    (fun h9 => edge9_17 h h9 h17)
    (fun h9 => exclude44 h h0 h3 h9 h11)
    (fun h9 => edge9_19 h h9 h19)

theorem exclude46 (h : Valid col a b c)
    (h2 : col 2 = a) (h3 : col 3 = b) (h11 : col 11 = a) (h19 : col 19 = c) : False :=
  splitColor h 9
    (fun h9 => edge2_9 h h2 h9)
    (fun h9 => exclude36 h h2 h3 h9 h11)
    (fun h9 => edge9_19 h h9 h19)

theorem exclude47 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h8 : col 8 = b) (h11 : col 11 = a) (h19 : col 19 = c) : False :=
  splitColor h 2
    (fun h2 => exclude46 h h2 h3 h11 h19)
    (fun h2 => edge2_8 h h2 h8)
    (fun h2 => edge0_2 h h0 h2)

theorem exclude48 (h : Valid col a b c)
    (h0 : col 0 = c) (h1 : col 1 = a) (h3 : col 3 = b) (h11 : col 11 = a) (h17 : col 17 = c) (h19 : col 19 = c) : False :=
  splitColor h 8
    (fun h8 => edge1_8 h h1 h8)
    (fun h8 => exclude47 h h0 h3 h8 h11 h19)
    (fun h8 => edge8_17 h h8 h17)

theorem exclude49 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h7 : col 7 = b) (h11 : col 11 = a) (h17 : col 17 = c) (h19 : col 19 = c) : False :=
  splitColor h 1
    (fun h1 => exclude48 h h0 h1 h3 h11 h17 h19)
    (fun h1 => edge1_7 h h1 h7)
    (fun h1 => edge0_1 h h0 h1)

theorem exclude50 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h17 : col 17 = c) (h19 : col 19 = c) : False :=
  splitColor h 7
    (fun h7 => edge6_7 h h6 h7)
    (fun h7 => exclude49 h h0 h3 h7 h11 h17 h19)
    (fun h7 => edge7_17 h h7 h17)

theorem exclude51 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h19 : col 19 = c) (h22 : col 22 = b) : False :=
  splitColor h 17
    (fun h17 => exclude45 h h0 h3 h11 h17 h19)
    (fun h17 => edge17_22 h h17 h22)
    (fun h17 => exclude50 h h0 h3 h6 h11 h17 h19)

theorem exclude52 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h22 : col 22 = b) (h23 : col 23 = a) : False :=
  splitColor h 19
    (fun h19 => edge19_23 h h19 h23)
    (fun h19 => edge19_22 h h19 h22)
    (fun h19 => exclude51 h h0 h3 h6 h11 h19 h22)

theorem exclude53 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = c) (h15 : col 15 = b) (h22 : col 22 = b) : False :=
  splitColor h 23
    (fun h23 => exclude52 h h0 h3 h6 h11 h22 h23)
    (fun h23 => edge15_23 h h15 h23)
    (fun h23 => edge13_23 h h13 h23)

theorem exclude54 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h22 : col 22 = b) (h24 : col 24 = a) : False :=
  splitColor h 19
    (fun h19 => edge19_24 h h19 h24)
    (fun h19 => edge19_22 h h19 h22)
    (fun h19 => exclude51 h h0 h3 h6 h11 h19 h22)

theorem exclude55 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h15 : col 15 = c) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 24
    (fun h24 => exclude54 h h0 h3 h6 h11 h22 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => edge15_24 h h15 h24)

theorem exclude56 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = c) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 15
    (fun h15 => edge6_15 h h6 h15)
    (fun h15 => exclude53 h h0 h3 h6 h11 h13 h15 h22)
    (fun h15 => exclude55 h h0 h3 h6 h11 h15 h16 h22)

theorem exclude57 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = c) (h16 : col 16 = b) : False :=
  splitColor h 22
    (fun h22 => exclude43 h h0 h3 h6 h11 h16 h22)
    (fun h22 => exclude56 h h0 h3 h6 h11 h13 h16 h22)
    (fun h22 => edge13_22 h h13 h22)

theorem exclude58 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h4 : col 4 = a) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) (h21 : col 21 = b) : False :=
  splitColor h 13
    (fun h13 => edge4_13 h h4 h13)
    (fun h13 => edge13_21 h h13 h21)
    (fun h13 => exclude57 h h0 h3 h6 h11 h13 h16)

theorem exclude59 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h4 : col 4 = a) (h6 : col 6 = a) (h11 : col 11 = a) (h12 : col 12 = c) (h16 : col 16 = b) : False :=
  splitColor h 21
    (fun h21 => edge11_21 h h11 h21)
    (fun h21 => exclude58 h h0 h3 h4 h6 h11 h16 h21)
    (fun h21 => edge12_21 h h12 h21)

theorem exclude60 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h4 : col 4 = a) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 12
    (fun h12 => edge4_12 h h4 h12)
    (fun h12 => edge3_12 h h3 h12)
    (fun h12 => exclude59 h h0 h3 h4 h6 h11 h12 h16)

theorem exclude61 (h : Valid col a b c)
    (h4 : col 4 = b) (h5 : col 5 = a) (h23 : col 23 = c) : False :=
  splitColor h 14
    (fun h14 => edge5_14 h h5 h14)
    (fun h14 => edge4_14 h h4 h14)
    (fun h14 => edge14_23 h h14 h23)

theorem exclude62 (h : Valid col a b c)
    (h0 : col 0 = c) (h4 : col 4 = b) (h15 : col 15 = b) (h23 : col 23 = c) : False :=
  splitColor h 5
    (fun h5 => exclude61 h h4 h5 h23)
    (fun h5 => edge5_15 h h5 h15)
    (fun h5 => edge0_5 h h0 h5)

theorem exclude63 (h : Valid col a b c)
    (h0 : col 0 = c) (h4 : col 4 = b) (h13 : col 13 = a) (h15 : col 15 = b) : False :=
  splitColor h 23
    (fun h23 => edge13_23 h h13 h23)
    (fun h23 => edge15_23 h h15 h23)
    (fun h23 => exclude62 h h0 h4 h15 h23)

theorem exclude64 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h4 : col 4 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = a) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 15
    (fun h15 => edge6_15 h h6 h15)
    (fun h15 => exclude63 h h0 h4 h13 h15)
    (fun h15 => exclude55 h h0 h3 h6 h11 h15 h16 h22)

theorem exclude65 (h : Valid col a b c)
    (h13 : col 13 = a) (h15 : col 15 = c) (h19 : col 19 = b) : False :=
  splitColor h 23
    (fun h23 => edge13_23 h h13 h23)
    (fun h23 => edge19_23 h h19 h23)
    (fun h23 => edge15_23 h h15 h23)

theorem exclude66 (h : Valid col a b c)
    (h13 : col 13 = a) (h15 : col 15 = c) (h22 : col 22 = c) (h24 : col 24 = a) : False :=
  splitColor h 19
    (fun h19 => edge19_24 h h19 h24)
    (fun h19 => exclude65 h h13 h15 h19)
    (fun h19 => edge19_22 h h19 h22)

theorem exclude67 (h : Valid col a b c)
    (h13 : col 13 = a) (h15 : col 15 = c) (h16 : col 16 = b) (h22 : col 22 = c) : False :=
  splitColor h 24
    (fun h24 => exclude66 h h13 h15 h22 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => edge15_24 h h15 h24)

theorem exclude68 (h : Valid col a b c)
    (h0 : col 0 = c) (h4 : col 4 = b) (h6 : col 6 = a) (h13 : col 13 = a) (h16 : col 16 = b) (h22 : col 22 = c) : False :=
  splitColor h 15
    (fun h15 => edge6_15 h h6 h15)
    (fun h15 => exclude63 h h0 h4 h13 h15)
    (fun h15 => exclude67 h h13 h15 h16 h22)

theorem exclude69 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h4 : col 4 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h13 : col 13 = a) (h16 : col 16 = b) : False :=
  splitColor h 22
    (fun h22 => edge13_22 h h13 h22)
    (fun h22 => exclude64 h h0 h3 h4 h6 h11 h13 h16 h22)
    (fun h22 => exclude68 h h0 h4 h6 h13 h16 h22)

theorem exclude70 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h4 : col 4 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 13
    (fun h13 => exclude69 h h0 h3 h4 h6 h11 h13 h16)
    (fun h13 => edge4_13 h h4 h13)
    (fun h13 => exclude57 h h0 h3 h6 h11 h13 h16)

theorem exclude71 (h : Valid col a b c)
    (h0 : col 0 = c) (h3 : col 3 = b) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 4
    (fun h4 => exclude60 h h0 h3 h4 h6 h11 h16)
    (fun h4 => exclude70 h h0 h3 h4 h6 h11 h16)
    (fun h4 => edge0_4 h h0 h4)

theorem exclude72 (h : Valid col a b c)
    (h0 : col 0 = c) (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 3
    (fun h3 => edge3_11 h h3 h11)
    (fun h3 => exclude71 h h0 h3 h6 h11 h16)
    (fun h3 => edge0_3 h h0 h3)

theorem exclude73 (h : Valid col a b c)
    (h6 : col 6 = a) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 0
    (fun h0 => edge0_6 h h0 h6)
    (fun h0 => exclude34 h h0 h6 h11 h16)
    (fun h0 => exclude72 h h0 h6 h11 h16)

theorem exclude74 (h : Valid col a b c)
    (h1 : col 1 = c) (h2 : col 2 = b) (h17 : col 17 = a) : False :=
  splitColor h 8
    (fun h8 => edge8_17 h h8 h17)
    (fun h8 => edge2_8 h h2 h8)
    (fun h8 => edge1_8 h h1 h8)

theorem exclude75 (h : Valid col a b c)
    (h0 : col 0 = a) (h2 : col 2 = b) (h7 : col 7 = b) (h17 : col 17 = a) : False :=
  splitColor h 1
    (fun h1 => edge0_1 h h0 h1)
    (fun h1 => edge1_7 h h1 h7)
    (fun h1 => exclude74 h h1 h2 h17)

theorem exclude76 (h : Valid col a b c)
    (h0 : col 0 = a) (h2 : col 2 = b) (h6 : col 6 = c) (h17 : col 17 = a) : False :=
  splitColor h 7
    (fun h7 => edge7_17 h h7 h17)
    (fun h7 => exclude75 h h0 h2 h7 h17)
    (fun h7 => edge6_7 h h6 h7)

theorem exclude77 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h9 : col 9 = c) (h17 : col 17 = a) : False :=
  splitColor h 2
    (fun h2 => edge0_2 h h0 h2)
    (fun h2 => exclude76 h h0 h2 h6 h17)
    (fun h2 => edge2_9 h h2 h9)

theorem exclude78 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h9 : col 9 = c) (h22 : col 22 = b) : False :=
  splitColor h 17
    (fun h17 => exclude77 h h0 h6 h9 h17)
    (fun h17 => edge17_22 h h17 h22)
    (fun h17 => edge9_17 h h9 h17)

theorem exclude79 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h19 : col 19 = a) (h20 : col 20 = b) (h22 : col 22 = b) : False :=
  splitColor h 9
    (fun h9 => edge9_19 h h9 h19)
    (fun h9 => edge9_20 h h9 h20)
    (fun h9 => exclude78 h h0 h6 h9 h22)

theorem exclude80 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h20 : col 20 = b) (h22 : col 22 = b) (h24 : col 24 = c) : False :=
  splitColor h 19
    (fun h19 => exclude79 h h0 h6 h19 h20 h22)
    (fun h19 => edge19_22 h h19 h22)
    (fun h19 => edge19_24 h h19 h24)

theorem exclude81 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h22 : col 22 = b) (h24 : col 24 = c) : False :=
  splitColor h 20
    (fun h20 => edge11_20 h h11 h20)
    (fun h20 => exclude80 h h0 h6 h20 h22 h24)
    (fun h20 => edge20_24 h h20 h24)

theorem exclude82 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h15 : col 15 = a) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 24
    (fun h24 => edge15_24 h h15 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => exclude81 h h0 h6 h11 h22 h24)

theorem exclude83 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h19 : col 19 = a) (h22 : col 22 = b) (h24 : col 24 = c) : False :=
  splitColor h 20
    (fun h20 => edge11_20 h h11 h20)
    (fun h20 => exclude79 h h0 h6 h19 h20 h22)
    (fun h20 => edge20_24 h h20 h24)

theorem exclude84 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h19 : col 19 = a) (h22 : col 22 = b) : False :=
  splitColor h 24
    (fun h24 => edge19_24 h h19 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => exclude83 h h0 h6 h11 h19 h22 h24)

theorem exclude85 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = b) (h23 : col 23 = c) : False :=
  splitColor h 19
    (fun h19 => exclude84 h h0 h6 h11 h16 h19 h22)
    (fun h19 => edge19_22 h h19 h22)
    (fun h19 => edge19_23 h h19 h23)

theorem exclude86 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = a) (h15 : col 15 = b) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 23
    (fun h23 => edge13_23 h h13 h23)
    (fun h23 => edge15_23 h h15 h23)
    (fun h23 => exclude85 h h0 h6 h11 h16 h22 h23)

theorem exclude87 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = a) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 15
    (fun h15 => exclude82 h h0 h6 h11 h15 h16 h22)
    (fun h15 => exclude86 h h0 h6 h11 h13 h15 h16 h22)
    (fun h15 => edge6_15 h h6 h15)

theorem exclude88 (h : Valid col a b c)
    (h9 : col 9 = b) (h22 : col 22 = c) (h24 : col 24 = a) : False :=
  splitColor h 19
    (fun h19 => edge19_24 h h19 h24)
    (fun h19 => edge9_19 h h9 h19)
    (fun h19 => edge19_22 h h19 h22)

theorem exclude89 (h : Valid col a b c)
    (h9 : col 9 = b) (h16 : col 16 = b) (h20 : col 20 = c) (h22 : col 22 = c) : False :=
  splitColor h 24
    (fun h24 => exclude88 h h9 h22 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => edge20_24 h h20 h24)

theorem exclude90 (h : Valid col a b c)
    (h9 : col 9 = b) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = c) : False :=
  splitColor h 20
    (fun h20 => edge11_20 h h11 h20)
    (fun h20 => edge9_20 h h9 h20)
    (fun h20 => exclude89 h h9 h16 h20 h22)

theorem exclude91 (h : Valid col a b c)
    (h2 : col 2 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h17 : col 17 = a) (h22 : col 22 = c) : False :=
  splitColor h 9
    (fun h9 => edge9_17 h h9 h17)
    (fun h9 => exclude90 h h9 h11 h16 h22)
    (fun h9 => edge2_9 h h2 h9)

theorem exclude92 (h : Valid col a b c)
    (h0 : col 0 = a) (h8 : col 8 = b) (h11 : col 11 = a) (h16 : col 16 = b) (h17 : col 17 = a) (h22 : col 22 = c) : False :=
  splitColor h 2
    (fun h2 => edge0_2 h h0 h2)
    (fun h2 => edge2_8 h h2 h8)
    (fun h2 => exclude91 h h2 h11 h16 h17 h22)

theorem exclude93 (h : Valid col a b c)
    (h0 : col 0 = a) (h1 : col 1 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h17 : col 17 = a) (h22 : col 22 = c) : False :=
  splitColor h 8
    (fun h8 => edge8_17 h h8 h17)
    (fun h8 => exclude92 h h0 h8 h11 h16 h17 h22)
    (fun h8 => edge1_8 h h1 h8)

theorem exclude94 (h : Valid col a b c)
    (h0 : col 0 = a) (h7 : col 7 = b) (h11 : col 11 = a) (h16 : col 16 = b) (h17 : col 17 = a) (h22 : col 22 = c) : False :=
  splitColor h 1
    (fun h1 => edge0_1 h h0 h1)
    (fun h1 => edge1_7 h h1 h7)
    (fun h1 => exclude93 h h0 h1 h11 h16 h17 h22)

theorem exclude95 (h : Valid col a b c)
    (h0 : col 0 = a) (h7 : col 7 = b) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = c) : False :=
  splitColor h 17
    (fun h17 => exclude94 h h0 h7 h11 h16 h17 h22)
    (fun h17 => edge7_17 h h7 h17)
    (fun h17 => edge17_22 h h17 h22)

theorem exclude96 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h18 : col 18 = a) (h22 : col 22 = c) : False :=
  splitColor h 7
    (fun h7 => edge7_18 h h7 h18)
    (fun h7 => exclude95 h h0 h7 h11 h16 h22)
    (fun h7 => edge6_7 h h6 h7)

theorem exclude97 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = c) : False :=
  splitColor h 18
    (fun h18 => exclude96 h h0 h6 h11 h16 h18 h22)
    (fun h18 => edge16_18 h h16 h18)
    (fun h18 => edge18_22 h h18 h22)

theorem exclude98 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = a) (h16 : col 16 = b) : False :=
  splitColor h 22
    (fun h22 => edge13_22 h h13 h22)
    (fun h22 => exclude87 h h0 h6 h11 h13 h16 h22)
    (fun h22 => exclude97 h h0 h6 h11 h16 h22)

theorem exclude99 (h : Valid col a b c)
    (h13 : col 13 = c) (h15 : col 15 = a) (h19 : col 19 = b) : False :=
  splitColor h 23
    (fun h23 => edge15_23 h h15 h23)
    (fun h23 => edge19_23 h h19 h23)
    (fun h23 => edge13_23 h h13 h23)

theorem exclude100 (h : Valid col a b c)
    (h13 : col 13 = c) (h15 : col 15 = a) (h22 : col 22 = a) (h24 : col 24 = c) : False :=
  splitColor h 19
    (fun h19 => edge19_22 h h19 h22)
    (fun h19 => exclude99 h h13 h15 h19)
    (fun h19 => edge19_24 h h19 h24)

theorem exclude101 (h : Valid col a b c)
    (h13 : col 13 = c) (h15 : col 15 = a) (h16 : col 16 = b) (h22 : col 22 = a) : False :=
  splitColor h 24
    (fun h24 => edge15_24 h h15 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => exclude100 h h13 h15 h22 h24)

theorem exclude102 (h : Valid col a b c)
    (h4 : col 4 = b) (h5 : col 5 = c) (h23 : col 23 = a) : False :=
  splitColor h 14
    (fun h14 => edge14_23 h h14 h23)
    (fun h14 => edge4_14 h h4 h14)
    (fun h14 => edge5_14 h h5 h14)

theorem exclude103 (h : Valid col a b c)
    (h0 : col 0 = a) (h4 : col 4 = b) (h15 : col 15 = b) (h23 : col 23 = a) : False :=
  splitColor h 5
    (fun h5 => edge0_5 h h0 h5)
    (fun h5 => edge5_15 h h5 h15)
    (fun h5 => exclude102 h h4 h5 h23)

theorem exclude104 (h : Valid col a b c)
    (h0 : col 0 = a) (h4 : col 4 = b) (h13 : col 13 = c) (h15 : col 15 = b) : False :=
  splitColor h 23
    (fun h23 => exclude103 h h0 h4 h15 h23)
    (fun h23 => edge15_23 h h15 h23)
    (fun h23 => edge13_23 h h13 h23)

theorem exclude105 (h : Valid col a b c)
    (h0 : col 0 = a) (h4 : col 4 = b) (h6 : col 6 = c) (h13 : col 13 = c) (h16 : col 16 = b) (h22 : col 22 = a) : False :=
  splitColor h 15
    (fun h15 => exclude101 h h13 h15 h16 h22)
    (fun h15 => exclude104 h h0 h4 h13 h15)
    (fun h15 => edge6_15 h h6 h15)

theorem exclude106 (h : Valid col a b c)
    (h0 : col 0 = a) (h4 : col 4 = b) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = c) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 15
    (fun h15 => exclude82 h h0 h6 h11 h15 h16 h22)
    (fun h15 => exclude104 h h0 h4 h13 h15)
    (fun h15 => edge6_15 h h6 h15)

theorem exclude107 (h : Valid col a b c)
    (h0 : col 0 = a) (h4 : col 4 = b) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = c) (h16 : col 16 = b) : False :=
  splitColor h 22
    (fun h22 => exclude105 h h0 h4 h6 h13 h16 h22)
    (fun h22 => exclude106 h h0 h4 h6 h11 h13 h16 h22)
    (fun h22 => edge13_22 h h13 h22)

theorem exclude108 (h : Valid col a b c)
    (h0 : col 0 = a) (h4 : col 4 = b) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 13
    (fun h13 => exclude98 h h0 h6 h11 h13 h16)
    (fun h13 => edge4_13 h h4 h13)
    (fun h13 => exclude107 h h0 h4 h6 h11 h13 h16)

theorem exclude109 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) (h18 : col 18 = a) : False :=
  splitColor h 22
    (fun h22 => edge18_22 h h18 h22)
    (fun h22 => edge13_22 h h13 h22)
    (fun h22 => exclude96 h h0 h6 h11 h16 h18 h22)

theorem exclude110 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) (h21 : col 21 = c) : False :=
  splitColor h 18
    (fun h18 => exclude109 h h0 h6 h11 h13 h16 h18)
    (fun h18 => edge16_18 h h16 h18)
    (fun h18 => edge18_21 h h18 h21)

theorem exclude111 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) : False :=
  splitColor h 21
    (fun h21 => edge11_21 h h11 h21)
    (fun h21 => edge13_21 h h13 h21)
    (fun h21 => exclude110 h h0 h6 h11 h13 h16 h21)

theorem exclude112 (h : Valid col a b c)
    (h0 : col 0 = a) (h4 : col 4 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 13
    (fun h13 => exclude98 h h0 h6 h11 h13 h16)
    (fun h13 => exclude111 h h0 h6 h11 h13 h16)
    (fun h13 => edge4_13 h h4 h13)

theorem exclude113 (h : Valid col a b c)
    (h0 : col 0 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 4
    (fun h4 => edge0_4 h h0 h4)
    (fun h4 => exclude108 h h0 h4 h6 h11 h16)
    (fun h4 => exclude112 h h0 h4 h6 h11 h16)

theorem exclude114 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h17 : col 17 = a) (h20 : col 20 = b) : False :=
  splitColor h 9
    (fun h9 => edge9_17 h h9 h17)
    (fun h9 => edge9_20 h h9 h20)
    (fun h9 => exclude20 h h0 h3 h9 h20)

theorem exclude115 (h : Valid col a b c)
    (h16 : col 16 = b) (h17 : col 17 = a) (h20 : col 20 = c) (h22 : col 22 = c) : False :=
  splitColor h 9
    (fun h9 => edge9_17 h h9 h17)
    (fun h9 => exclude89 h h9 h16 h20 h22)
    (fun h9 => edge9_20 h h9 h20)

theorem exclude116 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h17 : col 17 = a) (h22 : col 22 = c) : False :=
  splitColor h 20
    (fun h20 => edge11_20 h h11 h20)
    (fun h20 => exclude114 h h0 h3 h17 h20)
    (fun h20 => exclude115 h h16 h17 h20 h22)

theorem exclude117 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h7 : col 7 = b) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = c) : False :=
  splitColor h 17
    (fun h17 => exclude116 h h0 h3 h11 h16 h17 h22)
    (fun h17 => edge7_17 h h7 h17)
    (fun h17 => edge17_22 h h17 h22)

theorem exclude118 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h18 : col 18 = a) (h22 : col 22 = c) : False :=
  splitColor h 7
    (fun h7 => edge7_18 h h7 h18)
    (fun h7 => exclude117 h h0 h3 h7 h11 h16 h22)
    (fun h7 => edge6_7 h h6 h7)

theorem exclude119 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) (h18 : col 18 = a) : False :=
  splitColor h 22
    (fun h22 => edge18_22 h h18 h22)
    (fun h22 => edge13_22 h h13 h22)
    (fun h22 => exclude118 h h0 h3 h6 h11 h16 h18 h22)

theorem exclude120 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) (h21 : col 21 = c) : False :=
  splitColor h 18
    (fun h18 => exclude119 h h0 h3 h6 h11 h13 h16 h18)
    (fun h18 => edge16_18 h h16 h18)
    (fun h18 => edge18_21 h h18 h21)

theorem exclude121 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h21 : col 21 = c) : False :=
  splitColor h 13
    (fun h13 => edge4_13 h h4 h13)
    (fun h13 => exclude120 h h0 h3 h6 h11 h13 h16 h21)
    (fun h13 => edge13_21 h h13 h21)

theorem exclude122 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h12 : col 12 = b) (h16 : col 16 = b) : False :=
  splitColor h 21
    (fun h21 => edge11_21 h h11 h21)
    (fun h21 => edge12_21 h h12 h21)
    (fun h21 => exclude121 h h0 h3 h4 h6 h11 h16 h21)

theorem exclude123 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = a) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 12
    (fun h12 => edge4_12 h h4 h12)
    (fun h12 => exclude122 h h0 h3 h4 h6 h11 h12 h16)
    (fun h12 => edge3_12 h h3 h12)

theorem exclude124 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h20 : col 20 = b) (h22 : col 22 = b) (h24 : col 24 = c) : False :=
  splitColor h 19
    (fun h19 => exclude21 h h0 h3 h19 h20)
    (fun h19 => edge19_22 h h19 h22)
    (fun h19 => edge19_24 h h19 h24)

theorem exclude125 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h11 : col 11 = a) (h22 : col 22 = b) (h24 : col 24 = c) : False :=
  splitColor h 20
    (fun h20 => edge11_20 h h11 h20)
    (fun h20 => exclude124 h h0 h3 h20 h22 h24)
    (fun h20 => edge20_24 h h20 h24)

theorem exclude126 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h11 : col 11 = a) (h15 : col 15 = a) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 24
    (fun h24 => edge15_24 h h15 h24)
    (fun h24 => edge16_24 h h16 h24)
    (fun h24 => exclude125 h h0 h3 h11 h22 h24)

theorem exclude127 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = a) (h16 : col 16 = b) (h22 : col 22 = b) : False :=
  splitColor h 15
    (fun h15 => exclude126 h h0 h3 h11 h15 h16 h22)
    (fun h15 => exclude25 h h0 h3 h11 h13 h15 h16 h22)
    (fun h15 => edge6_15 h h6 h15)

theorem exclude128 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) (h22 : col 22 = c) : False :=
  splitColor h 18
    (fun h18 => exclude118 h h0 h3 h6 h11 h16 h18 h22)
    (fun h18 => edge16_18 h h16 h18)
    (fun h18 => edge18_22 h h18 h22)

theorem exclude129 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = a) (h16 : col 16 = b) : False :=
  splitColor h 22
    (fun h22 => edge13_22 h h13 h22)
    (fun h22 => exclude127 h h0 h3 h6 h11 h13 h16 h22)
    (fun h22 => exclude128 h h0 h3 h6 h11 h16 h22)

theorem exclude130 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h13 : col 13 = b) (h16 : col 16 = b) : False :=
  splitColor h 21
    (fun h21 => edge11_21 h h11 h21)
    (fun h21 => edge13_21 h h13 h21)
    (fun h21 => exclude120 h h0 h3 h6 h11 h13 h16 h21)

theorem exclude131 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h4 : col 4 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 13
    (fun h13 => exclude129 h h0 h3 h6 h11 h13 h16)
    (fun h13 => exclude130 h h0 h3 h6 h11 h13 h16)
    (fun h13 => edge4_13 h h4 h13)

theorem exclude132 (h : Valid col a b c)
    (h0 : col 0 = b) (h3 : col 3 = c) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 4
    (fun h4 => exclude123 h h0 h3 h4 h6 h11 h16)
    (fun h4 => edge0_4 h h0 h4)
    (fun h4 => exclude131 h h0 h3 h4 h6 h11 h16)

theorem exclude133 (h : Valid col a b c)
    (h0 : col 0 = b) (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 3
    (fun h3 => edge3_11 h h3 h11)
    (fun h3 => edge0_3 h h0 h3)
    (fun h3 => exclude132 h h0 h3 h6 h11 h16)

theorem exclude134 (h : Valid col a b c)
    (h6 : col 6 = c) (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 0
    (fun h0 => exclude113 h h0 h6 h11 h16)
    (fun h0 => exclude133 h h0 h6 h11 h16)
    (fun h0 => edge0_6 h h0 h6)

theorem exclude135 (h : Valid col a b c)
    (h11 : col 11 = a) (h16 : col 16 = b) : False :=
  splitColor h 6
    (fun h6 => exclude73 h h6 h11 h16)
    (fun h6 => edge6_16 h h6 h16)
    (fun h6 => exclude134 h h6 h11 h16)

end PEqualNP.Outside.L_lib_26397

open PEqualNP.Outside.L_lib_26397

theorem PEqualNP.Outside.L_lib_26397 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (1, 8), (2, 8), (2, 9), (2, 10), (3, 10), (3, 11), (3, 12), (4, 12), (4, 13), (4, 14), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 17), (7, 18), (8, 17), (9, 17), (9, 19), (9, 20), (10, 20), (11, 16), (11, 20), (11, 21), (12, 21), (13, 21), (13, 22), (13, 23), (14, 23), (15, 23), (15, 24), (16, 18), (16, 24), (17, 22), (18, 21), (18, 22), (19, 22), (19, 23), (19, 24), (20, 24)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst E
  rintro ⟨col, proper⟩
  have distinct : col 11 ≠ col 16 := proper (11, 16) (by decide)
  obtain ⟨third, cover⟩ := thirdColor (col 11) (col 16) distinct
  have valid : Valid col (col 11) (col 16) third := ⟨proper, cover⟩
  exact exclude135 valid rfl rfl
