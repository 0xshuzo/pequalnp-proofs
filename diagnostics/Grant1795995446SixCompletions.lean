import PEqualNP.Defs
namespace Grant9341.FourWords
abbrev K := Fin 13
abbrev V := Fin 16
def get (a : Array Nat) (k : K) (v : V) := (a[k.val]?.getD 0).testBit v.val
def hit (fixed free : Array Nat) (line point : Nat) (k : K) (v : V) : Bool :=
  let row := fixed[k.val]?.getD 0 ||| free[v.val]?.getD 0
  row.testBit point && ((row &&& line) == 0)
theorem narrow {D E H : K → V → Bool} (focus : K)
    (unique : ∀ k v, D k v = true → H k v = true → k = focus)
    (next : ∀ k v, D k v = true → (k = focus → H k v = true) → E k v = true)
    (w : K → V) (dom : ∀ k, D k (w k) = true) (can : ∃ k, H k (w k) = true) :
    ∀ k, E k (w k) = true := by
  obtain ⟨j,hj⟩ := can
  have eq := unique j (w j) (dom j) hj
  subst j
  intro k
  apply next k (w k) (dom k)
  intro e
  subst k
  exact hj
theorem dead {D H : K → V → Bool}
    (check : ∀ k v, D k v = true → H k v = true → False)
    (w : K → V) (dom : ∀ k, D k (w k) = true) (can : ∃ k, H k (w k) = true) : False := by
  obtain ⟨k,hk⟩ := can
  exact check k (w k) (dom k) hk

namespace C0
def fixed : Array Nat := #[2056,16526,65554,102917,131744,282624,294979,430080,573488,657476,6179,16984,852097]
def free : Array Nat := #[0,256,1024,1280,8192,8448,9216,9472,1048576,1048832,1049600,1049856,1056768,1057024,1057792,1058048]
def lines : Finset Nat := {1474,8980,18728,38992,41993,77984,81939,163878,200192,311936,327756,397569,524897,545796,655512,796674,1050757,1053194,1204288,1311792,1671424}
def ad0 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535]
def ad1 : Array Nat := #[4369,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535]
def ad2 : Array Nat := #[4369,65535,65535,65535,65535,65535,65535,4369,65535,65535,65535,65535,65535]
def ad3 : Array Nat := #[4369,65535,65535,65535,65535,65535,65535,4369,65535,771,65535,65535,65535]
def ad4 : Array Nat := #[4369,65535,65535,65535,771,65535,65535,4369,65535,771,65535,65535,65535]
theorem obstruction (w : K → V)
    (covers : ∀ l ∈ lines, ∀ i : Fin 21, l.testBit i.val = false →
      ∃ k, hit fixed free l i.val k (w k) = true) : False := by
  have h0 : ∀ k, get ad0 k (w k) = true := fun k => (by decide +kernel : ∀ j v, get ad0 j v = true) k (w k)
  have h1 := narrow (D := (get ad0)) (E := get ad1) (H := (hit fixed free 1474 3)) 0 (by decide +kernel) (by decide +kernel) w h0 (covers 1474 (by decide +kernel) (3 : Fin 21) (by decide +kernel))
  have h2 := narrow (D := (get ad1)) (E := get ad2) (H := (hit fixed free 1474 17)) 7 (by decide +kernel) (by decide +kernel) w h1 (covers 1474 (by decide +kernel) (17 : Fin 21) (by decide +kernel))
  have h3 := narrow (D := (get ad2)) (E := get ad3) (H := (hit fixed free 41993 2)) 9 (by decide +kernel) (by decide +kernel) w h2 (covers 41993 (by decide +kernel) (2 : Fin 21) (by decide +kernel))
  have h4 := narrow (D := (get ad3)) (E := get ad4) (H := (hit fixed free 41993 5)) 4 (by decide +kernel) (by decide +kernel) w h3 (covers 41993 (by decide +kernel) (5 : Fin 21) (by decide +kernel))
  exact dead (D := (get ad4)) (H := (hit fixed free 81939 10)) (by decide +kernel) w h4 (covers 81939 (by decide +kernel) (10 : Fin 21) (by decide +kernel))
end C0
namespace C1
def fixed : Array Nat := #[10496,8326,65554,70149,133024,267264,262467,397312,532528,658500,6179,592,852097]
def free : Array Nat := #[0,8,16384,16392,32768,32776,49152,49160,1048576,1048584,1064960,1064968,1081344,1081352,1097728,1097736]
def lines : Finset Nat := {1070,2437,6232,21250,42304,77984,98323,139796,182304,295560,344132,398337,524897,541840,721160,796674,1073161,1117696,1179842,1311024,1609732}
def ad0 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535]
def ad1 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,3855,65535,65535,65535,65535,65535]
def ad2 : Array Nat := #[3855,65535,65535,65535,65535,65535,65535,3855,65535,65535,65535,65535,65535]
def ad3 : Array Nat := #[3855,65535,65535,65535,65535,771,65535,3855,65535,65535,65535,65535,65535]
def ad4 : Array Nat := #[3855,771,65535,65535,65535,771,65535,3855,65535,65535,65535,65535,65535]
def ad5 : Array Nat := #[3855,771,1285,65535,65535,771,65535,3855,65535,65535,65535,65535,65535]
theorem obstruction (w : K → V)
    (covers : ∀ l ∈ lines, ∀ i : Fin 21, l.testBit i.val = false →
      ∃ k, hit fixed free l i.val k (w k) = true) : False := by
  have h0 : ∀ k, get ad0 k (w k) = true := fun k => (by decide +kernel : ∀ j v, get ad0 j v = true) k (w k)
  have h1 := narrow (D := (get ad0)) (E := get ad1) (H := (hit fixed free 42304 17)) 7 (by decide +kernel) (by decide +kernel) w h0 (covers 42304 (by decide +kernel) (17 : Fin 21) (by decide +kernel))
  have h2 := narrow (D := (get ad1)) (E := get ad2) (H := (hit fixed free 98323 13)) 0 (by decide +kernel) (by decide +kernel) w h1 (covers 98323 (by decide +kernel) (13 : Fin 21) (by decide +kernel))
  have h3 := narrow (D := (get ad2)) (E := get ad3) (H := (hit fixed free 182304 10)) 5 (by decide +kernel) (by decide +kernel) w h2 (covers 182304 (by decide +kernel) (10 : Fin 21) (by decide +kernel))
  have h4 := narrow (D := (get ad3)) (E := get ad4) (H := (hit fixed free 182304 13)) 1 (by decide +kernel) (by decide +kernel) w h3 (covers 182304 (by decide +kernel) (13 : Fin 21) (by decide +kernel))
  have h5 := narrow (D := (get ad4)) (E := get ad5) (H := (hit fixed free 295560 16)) 2 (by decide +kernel) (by decide +kernel) w h4 (covers 295560 (by decide +kernel) (16 : Fin 21) (by decide +kernel))
  exact dead (D := (get ad5)) (H := (hit fixed free 524897 15)) (by decide +kernel) w h5 (covers 524897 (by decide +kernel) (15 : Fin 21) (by decide +kernel))
end C1
namespace C2
def fixed : Array Nat := #[10496,8326,65554,70149,133024,267264,262467,397312,532528,658500,6179,592,852097]
def free : Array Nat := #[0,8,16384,16392,32768,32776,49152,49160,1048576,1048584,1064960,1064968,1081344,1081352,1097728,1097736]
def lines : Finset Nat := {1226,2437,9748,21250,38992,57353,77984,163878,199176,262456,344132,398337,524897,623872,671888,796674,1068064,1114131,1188160,1344128,1576972}
def ad0 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535]
def ad1 : Array Nat := #[21845,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535]
def ad2 : Array Nat := #[21845,65535,65535,65535,65535,65535,65535,21845,65535,65535,65535,65535,65535]
def ad3 : Array Nat := #[21845,65535,257,65535,65535,65535,65535,21845,65535,65535,65535,65535,65535]
def ad4 : Array Nat := #[21845,21845,257,65535,65535,65535,65535,21845,65535,65535,65535,65535,65535]
def ad5 : Array Nat := #[21845,21845,257,65535,65535,21845,65535,21845,65535,65535,65535,65535,65535]
theorem obstruction (w : K → V)
    (covers : ∀ l ∈ lines, ∀ i : Fin 21, l.testBit i.val = false →
      ∃ k, hit fixed free l i.val k (w k) = true) : False := by
  have h0 : ∀ k, get ad0 k (w k) = true := fun k => (by decide +kernel : ∀ j v, get ad0 j v = true) k (w k)
  have h1 := narrow (D := (get ad0)) (E := get ad1) (H := (hit fixed free 1226 8)) 0 (by decide +kernel) (by decide +kernel) w h0 (covers 1226 (by decide +kernel) (8 : Fin 21) (by decide +kernel))
  have h2 := narrow (D := (get ad1)) (E := get ad2) (H := (hit fixed free 1226 17)) 7 (by decide +kernel) (by decide +kernel) w h1 (covers 1226 (by decide +kernel) (17 : Fin 21) (by decide +kernel))
  have h3 := narrow (D := (get ad2)) (E := get ad3) (H := (hit fixed free 57353 1)) 2 (by decide +kernel) (by decide +kernel) w h2 (covers 57353 (by decide +kernel) (1 : Fin 21) (by decide +kernel))
  have h4 := narrow (D := (get ad3)) (E := get ad4) (H := (hit fixed free 199176 2)) 1 (by decide +kernel) (by decide +kernel) w h3 (covers 199176 (by decide +kernel) (2 : Fin 21) (by decide +kernel))
  have h5 := narrow (D := (get ad4)) (E := get ad5) (H := (hit fixed free 199176 10)) 5 (by decide +kernel) (by decide +kernel) w h4 (covers 199176 (by decide +kernel) (10 : Fin 21) (by decide +kernel))
  exact dead (D := (get ad5)) (H := (hit fixed free 524897 3)) (by decide +kernel) w h5 (covers 524897 (by decide +kernel) (3 : Fin 21) (by decide +kernel))
end C2
namespace C3
def fixed : Array Nat := #[2312,142,65554,70149,133024,267264,262467,397312,524336,658500,6179,600,852097]
def free : Array Nat := #[0,8192,16384,24576,32768,40960,49152,57344,1048576,1056768,1064960,1073152,1081344,1089536,1097728,1105920]
def lines : Finset Nat := {2437,4874,9254,14416,50496,81939,102560,149544,164372,287360,327756,398337,524897,525464,729344,821250,1089545,1117696,1179842,1311024,1593348}
def ad0 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535]
def ad1 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,771,65535,65535]
def ad2 : Array Nat := #[13107,65535,65535,65535,65535,65535,65535,65535,65535,65535,771,65535,65535]
def ad3 : Array Nat := #[13107,65535,65535,65535,65535,65535,13107,65535,65535,65535,771,65535,65535]
def ad4 : Array Nat := #[13107,65535,65535,65535,65535,65535,13107,65535,65535,65535,771,65535,13107]
def ad5 : Array Nat := #[13107,65535,65535,65535,65535,13107,13107,65535,65535,65535,771,65535,13107]
theorem obstruction (w : K → V)
    (covers : ∀ l ∈ lines, ∀ i : Fin 21, l.testBit i.val = false →
      ∃ k, hit fixed free l i.val k (w k) = true) : False := by
  have h0 : ∀ k, get ad0 k (w k) = true := fun k => (by decide +kernel : ∀ j v, get ad0 j v = true) k (w k)
  have h1 := narrow (D := (get ad0)) (E := get ad1) (H := (hit fixed free 50496 11)) 10 (by decide +kernel) (by decide +kernel) w h0 (covers 50496 (by decide +kernel) (11 : Fin 21) (by decide +kernel))
  have h2 := narrow (D := (get ad1)) (E := get ad2) (H := (hit fixed free 81939 3)) 0 (by decide +kernel) (by decide +kernel) w h1 (covers 81939 (by decide +kernel) (3 : Fin 21) (by decide +kernel))
  have h3 := narrow (D := (get ad2)) (E := get ad3) (H := (hit fixed free 149544 6)) 6 (by decide +kernel) (by decide +kernel) w h2 (covers 149544 (by decide +kernel) (6 : Fin 21) (by decide +kernel))
  have h4 := narrow (D := (get ad3)) (E := get ad4) (H := (hit fixed free 149544 7)) 12 (by decide +kernel) (by decide +kernel) w h3 (covers 149544 (by decide +kernel) (7 : Fin 21) (by decide +kernel))
  have h5 := narrow (D := (get ad4)) (E := get ad5) (H := (hit fixed free 149544 10)) 5 (by decide +kernel) (by decide +kernel) w h4 (covers 149544 (by decide +kernel) (10 : Fin 21) (by decide +kernel))
  exact dead (D := (get ad5)) (H := (hit fixed free 164372 14)) (by decide +kernel) w h5 (covers 164372 (by decide +kernel) (14 : Fin 21) (by decide +kernel))
end C3
namespace C4
def fixed : Array Nat := #[2312,142,65554,70149,133024,267264,262467,397312,524336,658500,6179,600,852097]
def free : Array Nat := #[0,8192,16384,24576,32768,40960,49152,57344,1048576,1056768,1064960,1073152,1081344,1089536,1097728,1105920]
def lines : Finset Nat := {2437,4874,9410,17940,35880,86176,98323,180544,207360,270640,327756,398337,524897,569348,655512,804866,1054800,1073161,1179686,1344128,1639680}
def ad0 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535]
def ad1 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,13107,65535,65535,65535]
def ad2 : Array Nat := #[65535,771,65535,65535,65535,65535,65535,65535,65535,13107,65535,65535,65535]
def ad3 : Array Nat := #[65535,771,65535,771,65535,65535,65535,65535,65535,13107,65535,65535,65535]
theorem obstruction (w : K → V)
    (covers : ∀ l ∈ lines, ∀ i : Fin 21, l.testBit i.val = false →
      ∃ k, hit fixed free l i.val k (w k) = true) : False := by
  have h0 : ∀ k, get ad0 k (w k) = true := fun k => (by decide +kernel : ∀ j v, get ad0 j v = true) k (w k)
  have h1 := narrow (D := (get ad0)) (E := get ad1) (H := (hit fixed free 86176 2)) 9 (by decide +kernel) (by decide +kernel) w h0 (covers 86176 (by decide +kernel) (2 : Fin 21) (by decide +kernel))
  have h2 := narrow (D := (get ad1)) (E := get ad2) (H := (hit fixed free 180544 3)) 1 (by decide +kernel) (by decide +kernel) w h1 (covers 180544 (by decide +kernel) (3 : Fin 21) (by decide +kernel))
  have h3 := narrow (D := (get ad2)) (E := get ad3) (H := (hit fixed free 180544 9)) 3 (by decide +kernel) (by decide +kernel) w h2 (covers 180544 (by decide +kernel) (9 : Fin 21) (by decide +kernel))
  exact dead (D := (get ad3)) (H := (hit fixed free 270640 14)) (by decide +kernel) w h3 (covers 270640 (by decide +kernel) (14 : Fin 21) (by decide +kernel))
end C4
namespace C5
def fixed : Array Nat := #[671779,198704,1721504,263192,1837061,1114282,594952,1185,196996,1069329,16396,397442,3330]
def free : Array Nat := #[0,64,512,576,8192,8256,8704,8768,32768,32832,33280,33344,40960,41024,41472,41536]
def lines : Finset Nat := {976,5170,10265,34916,53384,70149,90400,173568,196682,295171,330880,409620,532614,541761,661760,786984,1049868,1067522,1179809,1323072,1671184}
def ad0 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535]
def ad1 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,65535,3855,65535]
def ad2 : Array Nat := #[65535,65535,65535,65535,65535,65535,65535,65535,3855,65535,65535,3855,65535]
def ad3 : Array Nat := #[65535,65535,65535,65535,65535,3,65535,65535,3855,65535,65535,3855,65535]
def ad4 : Array Nat := #[65535,3855,65535,65535,65535,3,65535,65535,3855,65535,65535,3855,65535]
theorem obstruction (w : K → V)
    (covers : ∀ l ∈ lines, ∀ i : Fin 21, l.testBit i.val = false →
      ∃ k, hit fixed free l i.val k (w k) = true) : False := by
  have h0 : ∀ k, get ad0 k (w k) = true := fun k => (by decide +kernel : ∀ j v, get ad0 j v = true) k (w k)
  have h1 := narrow (D := (get ad0)) (E := get ad1) (H := (hit fixed free 10265 1)) 11 (by decide +kernel) (by decide +kernel) w h0 (covers 10265 (by decide +kernel) (1 : Fin 21) (by decide +kernel))
  have h2 := narrow (D := (get ad1)) (E := get ad2) (H := (hit fixed free 10265 2)) 8 (by decide +kernel) (by decide +kernel) w h1 (covers 10265 (by decide +kernel) (2 : Fin 21) (by decide +kernel))
  have h3 := narrow (D := (get ad2)) (E := get ad3) (H := (hit fixed free 173568 1)) 5 (by decide +kernel) (by decide +kernel) w h2 (covers 173568 (by decide +kernel) (1 : Fin 21) (by decide +kernel))
  have h4 := narrow (D := (get ad3)) (E := get ad4) (H := (hit fixed free 532614 5)) 1 (by decide +kernel) (by decide +kernel) w h3 (covers 532614 (by decide +kernel) (5 : Fin 21) (by decide +kernel))
  exact dead (D := (get ad4)) (H := (hit fixed free 541761 13)) (by decide +kernel) w h4 (covers 541761 (by decide +kernel) (13 : Fin 21) (by decide +kernel))
end C5
end Grant9341.FourWords
