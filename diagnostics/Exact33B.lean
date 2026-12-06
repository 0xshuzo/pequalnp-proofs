import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_805_aux.Game

open PEqualNP.ReadOnceFormula

variable {P N : Type*} [Fintype P] [Fintype N] (w : P → N → ℤ)
def weight (A : Finset P) (B : Finset N) : ℤ := ∑ a ∈ A, ∑ b ∈ B, w a b

private theorem cutA (A : Finset P) (B : Finset N) (f : P → Bool) :
    weight w (A.filter (fun p => f p = true)) B + weight w (A.filter (fun p => ¬f p = true)) B
      = weight w A B := by
  unfold weight
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem cutB (A : Finset P) (B : Finset N) (f : N → Bool) :
    weight w A (B.filter (fun p => f p = true)) + weight w A (B.filter (fun p => ¬f p = true))
      = weight w A B := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem andT (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
private theorem orF (a b : Bool) : (a || b) = false ↔ a = false ∧ b = false := by cases a <;> cases b <;> decide

theorem price {n : ℕ} (yes : P → Fin n → Bool) (no : N → Fin n → Bool) (cap : ℤ)
    (base : ∀ i : Fin n, ∀ A : Finset P, ∀ B : Finset N,
      (∀ a ∈ A, yes a i = true) → (∀ b ∈ B, no b i = false) → weight w A B ≤ cap)
    (φ : Formula n) (A : Finset P) (B : Finset N)
    (ha : ∀ a ∈ A, φ.eval (yes a) = true)
    (hb : ∀ b ∈ B, φ.eval (no b) = false) :
    weight w A B ≤ cap * (φ.leaves.length : ℤ) := by
  classical
  induction φ generalizing A B with
  | leaf i => simpa [Formula.leaves] using base i A B ha hb
  | node op l r il ir =>
    cases op with
    | and =>
      let f : N → Bool := fun b => l.eval (no b)
      have left := il A (B.filter (fun b => ¬f b = true))
        (fun a h => ((andT _ _).mp (ha a h)).1)
        (fun b h => by simpa [f] using (Finset.mem_filter.mp h).2)
      have right := ir A (B.filter (fun b => f b = true))
        (fun a h => ((andT _ _).mp (ha a h)).2) (fun b h => by
          have h0 := hb b (Finset.mem_filter.mp h).1
          have h1 : l.eval (no b) = true := (Finset.mem_filter.mp h).2
          simpa [Formula.eval,h1] using h0)
      rw [← cutB w A B f]
      simpa [Formula.leaves,mul_add,add_comm] using add_le_add right left
    | or =>
      let f : P → Bool := fun a => l.eval (yes a)
      have left := il (A.filter (fun a => f a = true)) B
        (fun a h => (Finset.mem_filter.mp h).2)
        (fun b h => ((orF _ _).mp (hb b h)).1)
      have right := ir (A.filter (fun a => ¬f a = true)) B (fun a h => by
        have h0 := ha a (Finset.mem_filter.mp h).1
        have h1 : l.eval (yes a) = false := by simpa [f] using (Finset.mem_filter.mp h).2
        simpa [Formula.eval,h1] using h0)
        (fun b h => ((orF _ _).mp (hb b h)).2)
      rw [← cutA w A B f]
      simpa [Formula.leaves,mul_add] using add_le_add left right

end PEqualNP.Outside.L_clb_805_aux.Game

namespace PEqualNP.Outside.L_clb_805_aux.Matrix
open PEqualNP.ReadOnceFormula
private abbrev P := Fin 27
private abbrev N := Fin 108
private abbrev L := Fin 12
private def positives : Array Nat := #[ 585,2185,1289,2129,1169,785,1121,673,2337,2122,1162,778,1106,658,2322,610,2210,1314,1100,652,2316,596,2196,1300,2148,1188,804 ]
private def negatives : Array Nat := #[ 590,625,905,3145,2190,2225,2377,1673,1294,1329,1225,2825,2134,2153,2449,1617,1174,1193,1361,2705,790,809,721,3345,1126,1113,1441,2657,678,665,865,3233,2342,2329,2273,1825,2125,2162,2442,1610,1165,1202,1354,2698,781,818,714,3338,1109,1130,1426,2642,661,682,850,3218,2325,2346,2258,1810,613,602,930,3170,2213,2202,2402,1698,1317,1306,1250,2850,1099,1140,1420,2636,651,692,844,3212,2315,2356,2252,1804,595,620,916,3156,2195,2220,2388,1684,1299,1324,1236,2836,2147,2140,2468,1636,1187,1180,1380,2724,803,796,740,3364 ]
private def row0 : Array Int := #[30,30,30,30,-6,-6,17,17,-6,-6,17,17,-6,17,-6,17,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,17,-6,-6,17,3,-2,3,3,17,-6,17,-6,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,17,-6,-6,17,17,-6,17,-6,3,-2,3,3,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2]
private def row1 : Array Int := #[-6,-6,17,17,30,30,30,30,-6,-6,17,17,-6,17,17,-6,-6,17,-6,17,-2,3,3,3,-2,3,3,3,-6,17,-6,17,-6,17,17,-6,17,-6,17,-6,17,-6,-6,17,3,-2,3,3,-4,-4,-4,-4,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,-2,3,3,17,-6,-6,17,17,-6,17,-6,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,-4,-4,-4,-4]
private def row2 : Array Int := #[-6,-6,17,17,-6,-6,17,17,30,30,30,30,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,-6,17,-6,17,3,-2,3,3,17,-6,17,-6,17,-6,-6,17,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,17,-6,17,-6,3,-2,3,3,17,-6,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3]
private def row3 : Array Int := #[-6,17,-6,17,-6,17,17,-6,-2,3,3,3,30,30,30,30,-6,-6,17,17,-6,-6,17,17,-6,17,-6,17,-2,3,3,3,-6,17,17,-6,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,17,-6,-6,17,3,-2,3,3,17,-6,17,-6,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,17,-6,-6,17,17,-6,17,-6,3,-2,3,3,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4]
private def row4 : Array Int := #[-2,3,3,3,-6,17,-6,17,-6,17,17,-6,-6,-6,17,17,30,30,30,30,-6,-6,17,17,-6,17,17,-6,-6,17,-6,17,-2,3,3,3,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,17,-6,17,-6,17,-6,-6,17,3,-2,3,3,-4,-4,-4,-4,3,3,-2,3,3,3,3,-2,3,3,3,-2,3,3,-2,3,-4,-4,-4,-4,3,-2,3,3,17,-6,-6,17,17,-6,17,-6,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4]
private def row5 : Array Int := #[-6,17,17,-6,-2,3,3,3,-6,17,-6,17,-6,-6,17,17,-6,-6,17,17,30,30,30,30,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,3,-2,3,3,17,-6,17,-6,17,-6,-6,17,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,17,-6,17,-6,3,-2,3,3,17,-6,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6]
private def row6 : Array Int := #[-6,17,-6,17,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,30,30,30,30,-6,-6,17,17,-6,-6,17,17,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,17,-6,-6,17,3,-2,3,3,17,-6,17,-6,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,17,-6,-6,17,17,-6,17,-6,3,-2,3,3]
private def row7 : Array Int := #[-6,17,17,-6,-6,17,-6,17,-2,3,3,3,-2,3,3,3,-6,17,-6,17,-6,17,17,-6,-6,-6,17,17,30,30,30,30,-6,-6,17,17,-4,-4,-4,-4,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,17,-6,17,-6,17,-6,-6,17,3,-2,3,3,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,-4,-4,-4,-4,3,-2,3,3,17,-6,-6,17,17,-6,17,-6]
private def row8 : Array Int := #[-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,-6,17,-6,17,-6,-6,17,17,-6,-6,17,17,30,30,30,30,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,3,-2,3,3,17,-6,17,-6,17,-6,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,17,-6,17,-6,3,-2,3,3,17,-6,-6,17]
private def row9 : Array Int := #[17,-6,-6,17,17,-6,17,-6,3,-2,3,3,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,30,30,30,30,-6,-6,17,17,-6,-6,17,17,-6,17,-6,17,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,17,-6,-6,17,3,-2,3,3,17,-6,17,-6,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4]
private def row10 : Array Int := #[3,-2,3,3,17,-6,-6,17,17,-6,17,-6,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,-4,-4,-4,-4,-6,-6,17,17,30,30,30,30,-6,-6,17,17,-6,17,17,-6,-6,17,-6,17,-2,3,3,3,-2,3,3,3,-6,17,-6,17,-6,17,17,-6,17,-6,17,-6,17,-6,-6,17,3,-2,3,3,-4,-4,-4,-4,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4]
private def row11 : Array Int := #[17,-6,17,-6,3,-2,3,3,17,-6,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,-6,-6,17,17,-6,-6,17,17,30,30,30,30,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,-6,17,-6,17,3,-2,3,3,17,-6,17,-6,17,-6,-6,17,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6]
private def row12 : Array Int := #[3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,17,-6,-6,17,17,-6,17,-6,3,-2,3,3,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,30,30,30,30,-6,-6,17,17,-6,-6,17,17,-6,17,-6,17,-2,3,3,3,-6,17,17,-6,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,17,-6,-6,17,3,-2,3,3,17,-6,17,-6,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4]
private def row13 : Array Int := #[3,3,3,-2,3,3,-2,3,-4,-4,-4,-4,3,-2,3,3,17,-6,-6,17,17,-6,17,-6,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,-2,3,3,3,-6,17,-6,17,-6,17,17,-6,-6,-6,17,17,30,30,30,30,-6,-6,17,17,-6,17,17,-6,-6,17,-6,17,-2,3,3,3,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,17,-6,17,-6,17,-6,-6,17,3,-2,3,3,-4,-4,-4,-4,3,3,-2,3,3,3,3,-2]
private def row14 : Array Int := #[-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,17,-6,17,-6,3,-2,3,3,17,-6,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,-6,17,17,-6,-2,3,3,3,-6,17,-6,17,-6,-6,17,17,-6,-6,17,17,30,30,30,30,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,3,-2,3,3,17,-6,17,-6,17,-6,-6,17,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3]
private def row15 : Array Int := #[17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,17,-6,-6,17,17,-6,17,-6,3,-2,3,3,-6,17,-6,17,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,30,30,30,30,-6,-6,17,17,-6,-6,17,17,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,17,-6,-6,17,3,-2,3,3,17,-6,17,-6]
private def row16 : Array Int := #[-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,-4,-4,-4,-4,3,-2,3,3,17,-6,-6,17,17,-6,17,-6,-6,17,17,-6,-6,17,-6,17,-2,3,3,3,-2,3,3,3,-6,17,-6,17,-6,17,17,-6,-6,-6,17,17,30,30,30,30,-6,-6,17,17,-4,-4,-4,-4,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,17,-6,17,-6,17,-6,-6,17,3,-2,3,3]
private def row17 : Array Int := #[-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,17,-6,17,-6,3,-2,3,3,17,-6,-6,17,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,-6,17,-6,17,-6,-6,17,17,-6,-6,17,17,30,30,30,30,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,3,-2,3,3,17,-6,17,-6,17,-6,-6,17]
private def row18 : Array Int := #[17,-6,-6,17,3,-2,3,3,17,-6,17,-6,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,17,-6,-6,17,17,-6,17,-6,3,-2,3,3,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,30,30,30,30,-6,-6,17,17,-6,-6,17,17,-6,17,-6,17,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3]
private def row19 : Array Int := #[17,-6,17,-6,17,-6,-6,17,3,-2,3,3,-4,-4,-4,-4,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,-2,3,3,17,-6,-6,17,17,-6,17,-6,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,-4,-4,-4,-4,-6,-6,17,17,30,30,30,30,-6,-6,17,17,-6,17,17,-6,-6,17,-6,17,-2,3,3,3,-2,3,3,3,-6,17,-6,17,-6,17,17,-6]
private def row20 : Array Int := #[3,-2,3,3,17,-6,17,-6,17,-6,-6,17,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,17,-6,17,-6,3,-2,3,3,17,-6,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,-6,-6,17,17,-6,-6,17,17,30,30,30,30,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,-6,17,-6,17]
private def row21 : Array Int := #[17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,17,-6,-6,17,3,-2,3,3,17,-6,17,-6,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,17,-6,-6,17,17,-6,17,-6,3,-2,3,3,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,30,30,30,30,-6,-6,17,17,-6,-6,17,17,-6,17,-6,17,-2,3,3,3,-6,17,17,-6]
private def row22 : Array Int := #[-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,17,-6,17,-6,17,-6,-6,17,3,-2,3,3,-4,-4,-4,-4,3,3,-2,3,3,3,3,-2,3,3,3,-2,3,3,-2,3,-4,-4,-4,-4,3,-2,3,3,17,-6,-6,17,17,-6,17,-6,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,-2,3,3,3,-6,17,-6,17,-6,17,17,-6,-6,-6,17,17,30,30,30,30,-6,-6,17,17,-6,17,17,-6,-6,17,-6,17,-2,3,3,3]
private def row23 : Array Int := #[-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,3,-2,3,3,17,-6,17,-6,17,-6,-6,17,3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,17,-6,17,-6,3,-2,3,3,17,-6,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,-6,17,17,-6,-2,3,3,3,-6,17,-6,17,-6,-6,17,17,-6,-6,17,17,30,30,30,30,-2,3,3,3,-6,17,17,-6,-6,17,-6,17]
private def row24 : Array Int := #[3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,17,-6,-6,17,3,-2,3,3,17,-6,17,-6,17,17,-6,-6,-4,-4,-4,-4,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,3,3,3,-2,17,-6,-6,17,17,-6,17,-6,3,-2,3,3,-6,17,-6,17,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,30,30,30,30,-6,-6,17,17,-6,-6,17,17]
private def row25 : Array Int := #[-4,-4,-4,-4,3,3,-2,3,3,3,3,-2,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,17,-6,17,-6,17,-6,-6,17,3,-2,3,3,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,-4,-4,-4,-4,3,-2,3,3,17,-6,-6,17,17,-6,17,-6,-6,17,17,-6,-6,17,-6,17,-2,3,3,3,-2,3,3,3,-6,17,-6,17,-6,17,17,-6,-6,-6,17,17,30,30,30,30,-6,-6,17,17]
private def row26 : Array Int := #[3,3,3,-2,-4,-4,-4,-4,3,3,-2,3,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,3,-2,3,3,17,-6,17,-6,17,-6,-6,17,-4,-4,-4,-4,-4,-4,-4,-4,17,17,-6,-6,-4,-4,-4,-4,3,3,3,-2,3,3,-2,3,17,-6,17,-6,3,-2,3,3,17,-6,-6,17,-2,3,3,3,-6,17,17,-6,-6,17,-6,17,-6,17,17,-6,-2,3,3,3,-6,17,-6,17,-6,-6,17,17,-6,-6,17,17,30,30,30,30]
private def entries : Array (Array Int) := #[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26]
def yes (p : P) (i : L) := (positives[p.val]!).testBit i.val
def no (q : N) (i : L) := (negatives[q.val]!).testBit i.val
def w (p : P) (q : N) := (entries[p.val]!)[q.val]!
private def pr (i : L) := Finset.univ.filter (fun p : P => yes p i = true)
private def nr (i : L) := Finset.univ.filter (fun q : N => no q i = false)
private def col (A : Finset P) (q : N) : ℤ := ∑ p ∈ A, w p q
private def charge (i : L) (A : Finset P) : ℤ := ∑ q ∈ nr i, max 0 (col A q)
private def check (i : L) : Bool :=
  decide (∀ A ∈ (pr i).powerset, charge i A ≤ 288)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell0 : check 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell1 : check 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell2 : check 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell3 : check 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell4 : check 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell5 : check 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell6 : check 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell7 : check 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell8 : check 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell9 : check 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell10 : check 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cell11 : check 11 = true := by decide +kernel

private theorem allChecks (i : L) : check i = true := by
  fin_cases i
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
  · exact cell7
  · exact cell8
  · exact cell9
  · exact cell10
  · exact cell11

private theorem base (i : L) (A : Finset P) (B : Finset N)
    (ha : ∀ a∈A, yes a i = true) (hb : ∀ b∈B, no b i = false) :
    Game.weight w A B ≤ 288 := by
  have asub : A ⊆ pr i := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha p hp⟩
  have bsub : B ⊆ nr i := fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb q hq⟩
  have h : ∀ S ∈ (pr i).powerset, charge i S ≤ 288 := of_decide_eq_true (allChecks i)
  have ch : charge i A ≤ 288 := h A (Finset.mem_powerset.mpr asub)
  calc
    Game.weight w A B = ∑ q ∈ B, col A q := by unfold Game.weight col; rw [Finset.sum_comm]
    _ ≤ ∑ q ∈ B, max 0 (col A q) := Finset.sum_le_sum fun _ _ => le_max_right _ _
    _ ≤ charge i A := Finset.sum_le_sum_of_subset_of_nonneg bsub (fun _ _ _ => le_max_left _ _)
    _ ≤ 288 := ch

private def spec (x : Fin (4*3) → Bool) := ∃ s : Fin 4 → Fin 3,
  (∑ b,(s b:ℕ))%3=0 ∧ ∀ b,x (finProdFinEquiv (b,s b))=true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem yesOK : ∀ p, (∑ i,((yes p i).toNat))∈Finset.Icc 4 6 ∧ spec (yes p) := by
  unfold spec
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem noOK : ∀ q, (∑ i,((no q i).toNat))∈Finset.Icc 4 6 ∧ ¬ spec (no q) := by
  unfold spec
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem total : Game.weight w (Finset.univ : Finset P) (Finset.univ : Finset N) = 9288 := by decide +kernel

theorem floor (ψ : Formula (4*3))
    (ok : ∀ x : Fin (4*3) → Bool, (∑ i,(x i).toNat) ∈ Finset.Icc 4 6 →
      (ψ.eval x = true ↔ ∃ s : Fin 4 → Fin 3, (∑ b,(s b:ℕ))%3=0 ∧
        ∀ b,x (finProdFinEquiv (b,s b))=true)) : 33 ≤ ψ.leaves.length := by
  have z := Game.price w yes no 288 base ψ Finset.univ Finset.univ
    (fun p _ => (ok _ (yesOK p).1).mpr (yesOK p).2)
    (fun q _ => by
      cases h : ψ.eval (no q) with
      | false => rfl
      | true => exact False.elim ((noOK q).2 ((ok _ (noOK q).1).mp h)))
  rw [total] at z
  omega

end PEqualNP.Outside.L_clb_805_aux.Matrix
