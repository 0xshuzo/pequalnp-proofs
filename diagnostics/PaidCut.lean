import PEqualNP.Defs
namespace PaidCut9743
abbrev Port := Nat × Nat
def edge (edges : List Port) (x : Nat) : Bool :=
  edges.any fun e => x.testBit e.1 && x.testBit e.2
def board : List Port := [(0, 26), (0, 28), (0, 38), (0, 41), (1, 21), (1, 22), (1, 27), (1, 29), (1, 39), (2, 22), (2, 23), (2, 28), (2, 30), (2, 40), (3, 23), (3, 24), (3, 29), (3, 31), (3, 41), (4, 21), (4, 24), (4, 25), (4, 30), (4, 32), (5, 22), (5, 25), (5, 26), (5, 31), (5, 33), (6, 23), (6, 26), (6, 27), (6, 32), (6, 34), (7, 24), (7, 27), (7, 28), (7, 33), (7, 35), (8, 25), (8, 28), (8, 29), (8, 34), (8, 36), (9, 26), (9, 29), (9, 30), (9, 35), (9, 37), (10, 27), (10, 30), (10, 31), (10, 36), (10, 38), (11, 28), (11, 31), (11, 32), (11, 37), (11, 39), (12, 29), (12, 32), (12, 33), (12, 38), (12, 40), (13, 30), (13, 33), (13, 34), (13, 39), (13, 41), (14, 21), (14, 31), (14, 34), (14, 35), (14, 40), (15, 22), (15, 32), (15, 35), (15, 36), (15, 41), (16, 21), (16, 23), (16, 33), (16, 36), (16, 37), (17, 22), (17, 24), (17, 34), (17, 37), (17, 38), (18, 23), (18, 25), (18, 35), (18, 38), (18, 39), (19, 24), (19, 26), (19, 36), (19, 39), (19, 40), (20, 25), (20, 27), (20, 37), (20, 40), (20, 41)]
def sample : Array Nat := #[4398044413952, 4376359862336, 3297178025988, 3275501862980, 961903853568, 940353519680, 960549093380, 939007148100, 4398044413952, 134217792, 3297178025988, 134217792, 135266304, 134217792, 135266304, 134217792, 4398044413952, 4376359862336, 3297178025988, 3275501862980, 34603008, 34603008, 34603008, 34603008, 4398044413952, 134217792, 3297178025988, 134217792, 34603008, 134217792, 34603008, 134217792, 4398044413952, 8388672, 8388612, 8388612, 961903853568, 8388672, 8388612, 8388612, 4398044413952, 8388672, 8388612, 8388612, 135266304, 8388672, 8388612, 8388612, 4398044413952, 8388672, 8388612, 8388612, 34603008, 8388672, 8388612, 8388612, 4398044413952, 8388672, 8388612, 8388612, 34603008, 8388672, 8388612, 8388612]
def frame : List Port := [(0, 3), (0, 5), (1, 5), (2, 3), (2, 4)]
def gates : List (Bool × Nat × Nat) := [(true,21,22),(true,23,24),(true,27,34),(true,26,32),(true,44,45),(true,23,46),(false,6,47),(true,34,39),(true,33,41),(true,49,50),(true,30,51),(false,13,52),(true,26,33),(true,25,31),(true,54,55),(true,22,56),(false,5,57),(true,25,41),(true,37,40),(true,59,60),(true,27,61),(false,20,62),(true,25,36),(true,29,34),(true,64,65),(true,28,66),(false,8,67),(true,29,31),(true,41,69),(true,43,70),(false,3,71),(true,31,38),(true,27,36),(true,73,74),(true,30,75),(false,10,76),(true,26,29),(true,35,37),(true,78,79),(true,30,80),(false,9,81),(true,35,39),(true,25,38),(true,83,84),(true,23,85),(false,18,86),(true,33,35),(true,27,28),(true,88,89),(true,24,90),(false,7,91),(true,35,36),(true,32,41),(true,93,94),(true,22,95),(false,15,96),(true,25,30),(true,32,98),(true,24,99),(true,21,100),(false,4,101),(true,34,38),(true,37,103),(true,22,104),(true,24,105),(false,17,106),(true,33,37),(true,36,108),(true,21,23),(true,109,110),(false,16,111),(true,26,39),(true,36,40),(true,113,114),(true,24,115),(false,19,116),(true,26,28),(true,38,41),(true,118,119),(false,0,120),(true,33,40),(true,29,32),(true,122,123),(true,38,124),(false,12,125),(true,32,37),(true,31,39),(true,127,128),(true,28,129),(false,11,130),(true,30,40),(true,28,132),(true,23,133),(true,22,134),(false,2,135),(true,29,39),(true,27,137),(true,42,138),(false,1,139),(true,31,34),(true,35,40),(true,141,142),(true,21,143),(false,14,144),(true,87,145),(true,77,112),(true,72,97),(true,58,117),(true,82,131),(true,53,102),(true,68,140),(true,107,126),(true,92,121),(true,63,136),(true,146,147),(true,148,149),(true,150,151),(true,152,153),(true,154,155),(true,156,157),(true,158,159),(true,48,160),(true,161,162),(true,163,164)]
def runGate (st : Nat × Nat) (g : Bool × Nat × Nat) : Nat × Nat :=
  let x := st.2.testBit g.2.1
  let y := st.2.testBit g.2.2
  let z := if g.1 then x || y else x && y
  (st.1+1, if z then st.2 ||| 2^st.1 else st.2)
def bits (ids : List Nat) (x : Nat) : Nat :=
  ids.foldr (fun i k => 2*k+(if x.testBit i then 1 else 0)) 0
def feature (x : Nat) : Nat :=
  bits [154, 164, 6, 2, 20, 27, 61, 23, 22, 133, 34, 45] (gates.foldl runGate (42,x)).2
def embed (y : Nat) : Nat := 0 + (if y.testBit 0 then 4 else 0) + (if y.testBit 1 then 8 else 0) + (if y.testBit 2 then 16 else 0) + (if y.testBit 3 then 32 else 0) + (if y.testBit 4 then 64 else 0) + (if y.testBit 5 then 128 else 0)
def audit (y : Nat) : Prop :=
  let x := (sample[y]?).getD 0
  x < 2^42 ∧ edge board x = edge frame y ∧
    (edge frame y = true → feature x &&& embed y = feature x) ∧
    (edge frame y = false → embed y &&& feature x = embed y)
instance (y : Nat) : Decidable (audit y) := by unfold audit; infer_instance
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem row0 : ∀ u : Fin 8, audit (0 + u.val) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem row1 : ∀ u : Fin 8, audit (8 + u.val) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem row2 : ∀ u : Fin 8, audit (16 + u.val) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem row3 : ∀ u : Fin 8, audit (24 + u.val) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem row4 : ∀ u : Fin 8, audit (32 + u.val) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem row5 : ∀ u : Fin 8, audit (40 + u.val) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem row6 : ∀ u : Fin 8, audit (48 + u.val) := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem row7 : ∀ u : Fin 8, audit (56 + u.val) := by decide +kernel

theorem physical (D : Nat → Bool)
    (step : ∀ a b, a &&& b = a → D a = true → D b = true)
    (correct : ∀ x, x < 2^42 → D (feature x) = edge board x)
    (y : Fin 64) : D (embed y.val) = edge frame y.val := by
  have hy : audit y.val := by
    have bound := y.isLt
    by_cases hit0 : y.val < 8
    · have hz := row0 ⟨y.val - 0, by omega⟩
      change audit (0 + (y.val - 0)) at hz
      rwa [show 0 + (y.val - 0) = y.val by omega] at hz
    by_cases hit1 : y.val < 16
    · have hz := row1 ⟨y.val - 8, by omega⟩
      change audit (8 + (y.val - 8)) at hz
      rwa [show 8 + (y.val - 8) = y.val by omega] at hz
    by_cases hit2 : y.val < 24
    · have hz := row2 ⟨y.val - 16, by omega⟩
      change audit (16 + (y.val - 16)) at hz
      rwa [show 16 + (y.val - 16) = y.val by omega] at hz
    by_cases hit3 : y.val < 32
    · have hz := row3 ⟨y.val - 24, by omega⟩
      change audit (24 + (y.val - 24)) at hz
      rwa [show 24 + (y.val - 24) = y.val by omega] at hz
    by_cases hit4 : y.val < 40
    · have hz := row4 ⟨y.val - 32, by omega⟩
      change audit (32 + (y.val - 32)) at hz
      rwa [show 32 + (y.val - 32) = y.val by omega] at hz
    by_cases hit5 : y.val < 48
    · have hz := row5 ⟨y.val - 40, by omega⟩
      change audit (40 + (y.val - 40)) at hz
      rwa [show 40 + (y.val - 40) = y.val by omega] at hz
    by_cases hit6 : y.val < 56
    · have hz := row6 ⟨y.val - 48, by omega⟩
      change audit (48 + (y.val - 48)) at hz
      rwa [show 48 + (y.val - 48) = y.val by omega] at hz
    by_cases hit7 : y.val < 64
    · have hz := row7 ⟨y.val - 56, by omega⟩
      change audit (56 + (y.val - 56)) at hz
      rwa [show 56 + (y.val - 56) = y.val by omega] at hz
    omega
  obtain ⟨small, actual, hp, hn⟩ := hy
  have hc := correct ((sample[y.val]?).getD 0) small
  rw [actual] at hc
  cases h : edge frame y.val with
  | true => exact step _ _ (hp h) (hc.trans h)
  | false =>
    cases v : D (embed y.val) with
    | false => rfl
    | true =>
      have bad := step _ _ (hn h) v
      rw [hc,h] at bad
      contradiction
end PaidCut9743
