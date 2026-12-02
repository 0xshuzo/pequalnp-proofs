import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_135.MixedPrice
-- S-- A tag a+3*b records the low and high bit separately; trits are unknown, zero, one.
def ins (t : Nat) : List Nat → List Nat
  | [] => [t]
  | h :: z => if t ≤ h then t :: h :: z else h :: ins t z

def canon : List Nat → List Nat
  | [] => []
  | t :: ts => ins t (canon ts)

def options (t : Nat) : List (Nat × Nat) :=
  (if t%3 = 0 then [(t+1,t+2)] else []) ++
  (if t/3 = 0 then [(t+3,t+6)] else [])
def moves : List Nat → List (List Nat × List Nat)
  | [] => []
  | t :: ts =>
    (options t).map (fun ab => (ab.1 :: ts, ab.2 :: ts)) ++
    (moves ts).map (fun ab => (t :: ab.1, t :: ab.2))

def rank : List Nat → Nat
  | [a,b,c,d,e] => a + b*(b+1)/2 + c*(c+1)*(c+2)/6 +
      d*(d+1)*(d+2)*(d+3)/24 + e*(e+1)*(e+2)*(e+3)*(e+4)/120
  | _ => 0

def entries : Array Nat := #[1308,648,240,60,0,0,648,396,192,60,0,240,192,132,60,60,60,60,0,0,0,648,336,144,30,0,336,192,102,30,144,102,60,30,30,0,240,144,54,0,144,108,54,54,54,0,60,30,0,30,30,0,0,0,0,0,336,114,24,0,0,210,90,24,0,108,66,24,30,30,0,114,81,15,0,81,54,15,27,27,0,24,15,0,15,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,336,210,108,30,0,114,90,66,30,24,24,24,0,0,0,114,81,27,0,81,54,27,15,15,0,24,15,0,15,15,0,0,0,0,0,102,69,15,0,69,42,15,15,15,0,12,10,0,10,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,648,336,144,30,0,336,192,102,30,144,102,60,30,30,0,396,192,108,30,192,134,66,108,66,30,192,102,54,102,66,54,60,30,30,0,210,81,15,0,154,61,15,81,39,30,90,54,15,61,44,27,24,15,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,210,154,81,30,81,61,39,15,15,0,90,61,27,54,44,15,24,15,15,0,78,49,15,49,32,15,12,10,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,144,54,0,144,108,54,54,54,0,192,102,54,102,66,54,132,60,60,60,108,27,0,81,27,54,66,27,39,24,0,0,0,0,0,108,81,54,27,27,0,66,39,27,24,54,27,27,12,0,0,0,0,0,0,0,60,30,0,30,30,0,60,30,30,60,30,0,30,30,0,30,30,0,30,30,0,0,0,0,0,0,0,0,336,114,24,0,0,210,90,24,0,108,66,24,30,30,0,210,81,15,0,154,61,15,81,39,30,108,27,0,81,27,54,30,0,30,0,102,12,0,0,78,12,0,54,12,30,69,10,0,49,10,27,15,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,150,69,15,0,69,42,15,15,15,0,69,22,0,49,22,15,15,0,15,0,59,10,0,37,10,15,10,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,114,81,15,0,81,54,15,27,27,0,90,54,15,61,44,27,66,27,39,30,69,10,0,49,10,27,42,10,32,15,0,0,0,0,0,69,49,15,22,22,0,42,22,22,15,37,10,22,10,0,0,0,0,0,0,0,24,15,0,15,15,0,24,15,15,24,15,0,15,15,0,15,15,0,15,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,336,210,108,30,0,114,90,66,30,24,24,24,0,0,0,210,154,81,30,81,61,39,15,15,0,108,81,54,27,27,0,30,30,0,0,150,69,15,0,69,42,15,15,15,0,69,49,15,22,22,0,15,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102,78,54,30,12,12,12,0,0,0,69,49,27,10,10,0,15,15,0,0,59,37,15,10,10,0,10,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,114,81,27,0,81,54,27,15,15,0,90,61,27,54,44,15,66,39,27,30,69,22,0,49,22,15,42,22,22,15,0,0,0,0,0,69,49,27,10,10,0,42,32,10,15,37,22,10,10,0,0,0,0,0,0,0,24,15,0,15,15,0,24,15,15,24,15,0,15,15,0,15,15,0,15,15,0,0,0,0,0,0,0,0,102,69,15,0,69,42,15,15,15,0,78,49,15,49,32,15,54,27,27,30,59,10,0,37,10,15,37,10,22,15,0,0,0,0,0,59,37,15,10,10,0,37,22,10,15,32,10,10,10,0,0,0,0,0,0,0,12,10,0,10,10,0,12,10,10,12,10,0,10,10,0,10,10,0,10,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def priceSorted (s : List Nat) : Nat := entries[rank s]?.getD 0
def price (s : List Nat) : Nat := priceSorted (canon s)

def terminal : List Nat → Bool
  | [] => false
  | i :: ts => (i%3 != 0 && i/3 != 0 && ts.contains i) || terminal ts

def triple (s : List Nat) : Bool :=
  [1,2].any fun b => (3 ≤ (s.filter (fun t => t%3 == b)).length) ||
                      (3 ≤ (s.filter (fun t => t/3 == b)).length)

def permits (t h : Nat) : Bool :=
  (t%3 == 0 || t%3 == 1+h%2) && (t/3 == 0 || t/3 == 1+h/2)

-- Count completions with exactly one repeated word. A second repetition
-- creates a second colliding pair and cannot contribute to the price.
def countCritical : List Nat → List Nat → Bool → Nat
  | [], _, dup => if dup then 1 else 0
  | t :: ts, seen, dup => ([0,1,2,3] : List Nat).foldl (fun n h =>
      if permits t h then
        if seen.contains h then
          if dup then n else n + countCritical ts seen true
        else n + countCritical ts (h::seen) dup
      else n) 0

def check (s : List Nat) : Bool :=
  let p := priceSorted s
  ((if terminal s then p == 0 else true) &&
   (if triple s then decide (p ≤ 5 * countCritical s [] false) else true)) &&
  (moves s).all (fun ab => decide (p ≤ 12 + price ab.1 + price ab.2))
def row (e d : Nat) : Bool :=
  (List.range (d+1)).all fun c => (List.range (c+1)).all fun b =>
    (List.range (b+1)).all fun a => check [a,b,c,d,e]

theorem rowSound {a b c d e : Nat} (h : row e d = true)
    (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) : check [a,b,c,d,e] = true := by
  have hc := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp hc b (List.mem_range.mpr (by omega))
  exact List.all_eq_true.mp hb a (List.mem_range.mpr (by omega))

def Valid (s : List Nat) : Prop := ∃ a b c d e : Nat,
  a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e ∧ e < 9 ∧ s = [a,b,c,d,e]


inductive Tree : List Nat → Nat → Prop where
  | collision {s} (v : Valid s) (raw : terminal s = true) : Tree s 0
  | group {s} (v : Valid s) (g : triple s = true) : Tree s (5 * countCritical s [] false)
  | split {s l r m n} (v : Valid s) (mv : (l,r) ∈ moves s)
      (lc : Tree (canon l) m) (rc : Tree (canon r) n) : Tree s (12+m+n)

theorem lower (verified : ∀ s, Valid s → check s = true) {s n} (t : Tree s n) :
    priceSorted s ≤ n := by
  induction t with
  | collision v h =>
    have hv := verified _ v
    simp only [check,Bool.and_eq_true] at hv
    have z := hv.1.1
    simpa [h] using z
  | group v h =>
    have hv := verified _ v
    simp only [check,Bool.and_eq_true] at hv
    have z := hv.1.2
    simpa [h] using z
  | @split s l r m n v mv L R il ir =>
    have hv := verified _ v
    simp only [check,Bool.and_eq_true] at hv
    have hb : decide (priceSorted s ≤ 12 + price l + price r) = true :=
      List.all_eq_true.mp hv.2 (l,r) mv
    exact (of_decide_eq_true hb).trans (Nat.add_le_add (Nat.add_le_add_left il 12) ir)

set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem row0_0 : row 0 0 = true := by decide +kernel
theorem row1_0 : row 1 0 = true := by decide +kernel
theorem row1_1 : row 1 1 = true := by decide +kernel
theorem row2_0 : row 2 0 = true := by decide +kernel
theorem row2_1 : row 2 1 = true := by decide +kernel
theorem row2_2 : row 2 2 = true := by decide +kernel
theorem row3_0 : row 3 0 = true := by decide +kernel
theorem row3_1 : row 3 1 = true := by decide +kernel
theorem row3_2 : row 3 2 = true := by decide +kernel
theorem row3_3 : row 3 3 = true := by decide +kernel
theorem row4_0 : row 4 0 = true := by decide +kernel
theorem row4_1 : row 4 1 = true := by decide +kernel
theorem row4_2 : row 4 2 = true := by decide +kernel
theorem row4_3 : row 4 3 = true := by decide +kernel
theorem row4_4 : row 4 4 = true := by decide +kernel
theorem row5_0 : row 5 0 = true := by decide +kernel
theorem row5_1 : row 5 1 = true := by decide +kernel
theorem row5_2 : row 5 2 = true := by decide +kernel
theorem row5_3 : row 5 3 = true := by decide +kernel
theorem row5_4 : row 5 4 = true := by decide +kernel
theorem row5_5 : row 5 5 = true := by decide +kernel
theorem row6_0 : row 6 0 = true := by decide +kernel
theorem row6_1 : row 6 1 = true := by decide +kernel
theorem row6_2 : row 6 2 = true := by decide +kernel
theorem row6_3 : row 6 3 = true := by decide +kernel
theorem row6_4 : row 6 4 = true := by decide +kernel
theorem row6_5 : row 6 5 = true := by decide +kernel
theorem row6_6 : row 6 6 = true := by decide +kernel
theorem row7_0 : row 7 0 = true := by decide +kernel
theorem row7_1 : row 7 1 = true := by decide +kernel
theorem row7_2 : row 7 2 = true := by decide +kernel
theorem row7_3 : row 7 3 = true := by decide +kernel
theorem row7_4 : row 7 4 = true := by decide +kernel
theorem row7_5 : row 7 5 = true := by decide +kernel
theorem row7_6 : row 7 6 = true := by decide +kernel
theorem row7_7 : row 7 7 = true := by decide +kernel
theorem row8_0 : row 8 0 = true := by decide +kernel
theorem row8_1 : row 8 1 = true := by decide +kernel
theorem row8_2 : row 8 2 = true := by decide +kernel
theorem row8_3 : row 8 3 = true := by decide +kernel
theorem row8_4 : row 8 4 = true := by decide +kernel
theorem row8_5 : row 8 5 = true := by decide +kernel
theorem row8_6 : row 8 6 = true := by decide +kernel
theorem row8_7 : row 8 7 = true := by decide +kernel
theorem row8_8 : row 8 8 = true := by decide +kernel
theorem allRows (s : List Nat) (hs : Valid s) : check s = true := by
  obtain ⟨a,b,c,d,e,ab,bc,cd,de,he,rfl⟩ := hs
  apply rowSound (h := ?_) ab bc cd
  interval_cases e <;> interval_cases d <;> first
    | exact row0_0
    | exact row1_0
    | exact row1_1
    | exact row2_0
    | exact row2_1
    | exact row2_2
    | exact row3_0
    | exact row3_1
    | exact row3_2
    | exact row3_3
    | exact row4_0
    | exact row4_1
    | exact row4_2
    | exact row4_3
    | exact row4_4
    | exact row5_0
    | exact row5_1
    | exact row5_2
    | exact row5_3
    | exact row5_4
    | exact row5_5
    | exact row6_0
    | exact row6_1
    | exact row6_2
    | exact row6_3
    | exact row6_4
    | exact row6_5
    | exact row6_6
    | exact row7_0
    | exact row7_1
    | exact row7_2
    | exact row7_3
    | exact row7_4
    | exact row7_5
    | exact row7_6
    | exact row7_7
    | exact row8_0
    | exact row8_1
    | exact row8_2
    | exact row8_3
    | exact row8_4
    | exact row8_5
    | exact row8_6
    | exact row8_7
    | exact row8_8

theorem tree1308 {n : Nat} (t : Tree [0,0,0,0,0] n) : 1308 ≤ n := by
  have lo := lower allRows t
  have level : priceSorted [0,0,0,0,0] = 1308 := by decide +kernel
  omega

end PEqualNP.Outside.L_pcx_135.MixedPrice
