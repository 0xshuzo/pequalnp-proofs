import PEqualNP.Defs

-- Rational certificates for the trinomials of exponent width five.
namespace PEqualNP.Outside.L_gct_236.Width
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def exponents : Array (Array Nat) := #[#[0, 1, 2, 2, 3, 4, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 3, 5, 7, 9], #[0, 1, 4, 2, 5, 8, 3, 6, 9, 12], #[0, 1, 5, 2, 6, 10, 3, 7, 11, 15], #[0, 2, 3, 4, 5, 6, 6, 7, 8, 9], #[0, 2, 4, 4, 6, 8, 6, 8, 10, 12], #[0, 2, 5, 4, 7, 10, 6, 9, 12, 15], #[0, 3, 4, 6, 7, 8, 9, 10, 11, 12], #[0, 3, 5, 6, 8, 10, 9, 11, 13, 15], #[0, 4, 5, 8, 9, 10, 12, 13, 14, 15], #[3, 4, 5, 5, 6, 7, 6, 7, 8, 9], #[3, 4, 6, 5, 7, 9, 6, 8, 10, 12], #[3, 4, 7, 5, 8, 11, 6, 9, 12, 15], #[3, 5, 6, 7, 8, 9, 9, 10, 11, 12], #[3, 5, 7, 7, 9, 11, 9, 11, 13, 15], #[3, 6, 7, 9, 10, 11, 12, 13, 14, 15], #[6, 7, 8, 8, 9, 10, 9, 10, 11, 12], #[6, 7, 9, 8, 10, 12, 9, 11, 13, 15], #[6, 8, 9, 10, 11, 12, 12, 13, 14, 15], #[9, 10, 11, 11, 12, 13, 12, 13, 14, 15]]
def weights : Array Nat := #[1, 3, 3, 3, 6, 3, 1, 3, 3, 1]
def desired : Array ℝ := #[(-1), 15, (-105), 455, (-1365), 3003, (-5005), 6435, (-6435), 5005, (-3003), 1365, (-455), 105, (-15), 1]
def rels : Array (Nat × Nat × Nat × Nat) := #[(0, 3, 1, 1), (0, 4, 1, 2), (0, 5, 2, 2), (0, 6, 1, 3), (0, 7, 1, 4), (0, 7, 2, 3), (0, 8, 1, 5), (0, 8, 2, 4), (0, 9, 2, 5), (1, 6, 3, 3), (1, 7, 2, 6), (1, 7, 3, 4), (1, 8, 2, 7), (1, 8, 3, 5), (1, 8, 4, 4), (1, 9, 2, 8), (1, 9, 4, 5), (2, 9, 5, 5), (3, 7, 4, 6), (3, 8, 4, 7), (3, 8, 5, 6), (3, 9, 4, 8), (3, 9, 5, 7), (4, 9, 5, 8), (6, 8, 7, 7), (6, 9, 7, 8), (7, 9, 8, 8), (10, 13, 11, 11), (10, 14, 11, 12), (10, 15, 12, 12), (10, 16, 11, 13), (10, 17, 11, 14), (10, 17, 12, 13), (10, 18, 11, 15), (10, 18, 12, 14), (10, 19, 12, 15), (11, 16, 13, 13), (11, 17, 12, 16), (11, 17, 13, 14), (11, 18, 12, 17), (11, 18, 13, 15), (11, 18, 14, 14), (11, 19, 12, 18), (11, 19, 14, 15), (12, 19, 15, 15), (13, 17, 14, 16), (13, 18, 14, 17), (13, 18, 15, 16), (13, 19, 14, 18), (13, 19, 15, 17), (14, 19, 15, 18), (16, 18, 17, 17), (16, 19, 17, 18), (17, 19, 18, 18), (20, 23, 21, 21), (20, 24, 21, 22), (20, 25, 22, 22), (20, 26, 21, 23), (20, 27, 21, 24), (20, 27, 22, 23), (20, 28, 21, 25), (20, 28, 22, 24), (20, 29, 22, 25), (21, 26, 23, 23), (21, 27, 22, 26), (21, 27, 23, 24), (21, 28, 22, 27), (21, 28, 23, 25), (21, 28, 24, 24), (21, 29, 22, 28), (21, 29, 24, 25), (22, 29, 25, 25), (23, 27, 24, 26), (23, 28, 24, 27), (23, 28, 25, 26), (23, 29, 24, 28), (23, 29, 25, 27), (24, 29, 25, 28), (26, 28, 27, 27), (26, 29, 27, 28), (27, 29, 28, 28)]
def shore (a b c k : Nat) := if k<10 then a else if k<20 then b else c
def degree (a b c k : Nat) : Nat := (exponents[shore a b c k]!)[k%10]!
def termRow (a b c e : Nat) : List (Nat × Nat) := (List.range 30).filterMap fun k =>
  if degree a b c k = e then some (k,weights[k%10]!) else none
def weighted (v : Nat → ℝ) : List (Nat × Nat) → ℝ
  | [] => 0
  | (i,n)::tail => (n:ℝ)*v i + weighted v tail
def Agrees (a b c : Nat) (v : Nat → ℝ) : Prop :=
  ∀ e : Fin 16, weighted v (termRow a b c e.val) = desired[e.val]!
def Cubical (v : Nat → ℝ) : Prop := ∀ j : Fin 81,
  let r := rels[j.val]!
  v r.1 * v r.2.1 - v r.2.2.1 * v r.2.2.2 = 0

theorem block_89 (v : Nat → ℝ) (s : Agrees 0 4 19 v) (q : Cubical v) : False := by
  have L12 : v 24 = (((-455 : ℝ) / 6) + ((-1 : ℝ) / 6)*v 26) := by
    have h := s 12
    change (6 : ℝ)*v 24 + ((1 : ℝ)*v 26 + (0)) = (-455) at h
    linarith only [h]
  have L13 : v 25 = (35 + (-1)*v 27) := by
    have h := s 13
    change (3 : ℝ)*v 25 + ((3 : ℝ)*v 27 + (0)) = 105 at h
    linarith only [h]
  have L14 : v 28 = ((-5)) := by
    have h := s 14
    change (3 : ℝ)*v 28 + (0) = (-15) at h
    linarith only [h]
  have L15 : v 29 = (1) := by
    have h := s 15
    change (1 : ℝ)*v 29 + (0) = 1 at h
    linarith only [h]
  have q77 := q 77
  change v 24 * v 29 - v 25 * v 28 = 0 at q77
  rw [L12, L15, L13, L14] at q77
  have q79 := q 79
  change v 26 * v 29 - v 27 * v 28 = 0 at q79
  rw [L15, L14] at q79
  have q80 := q 80
  change v 27 * v 29 - v 28 * v 28 = 0 at q80
  rw [L15, L14] at q80
  have absurd : (1 : ℝ) = 0 := by
    linear_combination ((-1 : ℝ) / 5) * q77 + ((-1 : ℝ) / 30) * q79 + ((-5 : ℝ) / 6) * q80
  norm_num at absurd

theorem block_323 (v : Nat → ℝ) (s : Agrees 1 8 9 v) (q : Cubical v) : False := by
  have L0 : v 0 = ((-1) + (-1)*v 10 + (-1)*v 20) := by
    have h := s 0
    change (1 : ℝ)*v 0 + ((1 : ℝ)*v 10 + ((1 : ℝ)*v 20 + (0))) = (-1) at h
    linarith only [h]
  have L1 : v 1 = (5) := by
    have h := s 1
    change (3 : ℝ)*v 1 + (0) = 15 at h
    linarith only [h]
  have L2 : v 3 = ((-35)) := by
    have h := s 2
    change (3 : ℝ)*v 3 + (0) = (-105) at h
    linarith only [h]
  have L3 : v 2 = (((455 : ℝ) / 3) + ((-1 : ℝ) / 3)*v 6 + (-1)*v 11) := by
    have h := s 3
    change (3 : ℝ)*v 2 + ((1 : ℝ)*v 6 + ((3 : ℝ)*v 11 + (0))) = 455 at h
    linarith only [h]
  have L4 : v 4 = (((-455 : ℝ) / 2) + ((-1 : ℝ) / 2)*v 21) := by
    have h := s 4
    change (6 : ℝ)*v 4 + ((3 : ℝ)*v 21 + (0)) = (-1365) at h
    linarith only [h]
  have L5 : v 7 = (1001 + (-1)*v 12 + (-1)*v 22) := by
    have h := s 5
    change (3 : ℝ)*v 7 + ((3 : ℝ)*v 12 + ((3 : ℝ)*v 22 + (0))) = 3003 at h
    linarith only [h]
  have L6 : v 5 = (((-5005 : ℝ) / 3) + (-1)*v 13) := by
    have h := s 6
    change (3 : ℝ)*v 5 + ((3 : ℝ)*v 13 + (0)) = (-5005) at h
    linarith only [h]
  have L7 : v 8 = (2145) := by
    have h := s 7
    change (3 : ℝ)*v 8 + (0) = 6435 at h
    linarith only [h]
  have L8 : v 14 = (((-2145 : ℝ) / 2) + ((-1 : ℝ) / 2)*v 23) := by
    have h := s 8
    change (6 : ℝ)*v 14 + ((3 : ℝ)*v 23 + (0)) = (-6435) at h
    linarith only [h]
  have L9 : v 9 = (5005 + (-1)*v 16 + (-6)*v 24) := by
    have h := s 9
    change (1 : ℝ)*v 9 + ((1 : ℝ)*v 16 + ((6 : ℝ)*v 24 + (0))) = 5005 at h
    linarith only [h]
  have L10 : v 15 = ((-1001) + (-1)*v 25) := by
    have h := s 10
    change (3 : ℝ)*v 15 + ((3 : ℝ)*v 25 + (0)) = (-3003) at h
    linarith only [h]
  have L11 : v 17 = (455) := by
    have h := s 11
    change (3 : ℝ)*v 17 + (0) = 1365 at h
    linarith only [h]
  have L12 : v 26 = ((-455)) := by
    have h := s 12
    change (1 : ℝ)*v 26 + (0) = (-455) at h
    linarith only [h]
  have L13 : v 18 = (35 + (-1)*v 27) := by
    have h := s 13
    change (3 : ℝ)*v 18 + ((3 : ℝ)*v 27 + (0)) = 105 at h
    linarith only [h]
  have L14 : v 28 = ((-5)) := by
    have h := s 14
    change (3 : ℝ)*v 28 + (0) = (-15) at h
    linarith only [h]
  have L15 : v 19 = (1 + (-1)*v 29) := by
    have h := s 15
    change (1 : ℝ)*v 19 + ((1 : ℝ)*v 29 + (0)) = 1 at h
    linarith only [h]
  have q6 := q 6
  change v 0 * v 8 - v 1 * v 5 = 0 at q6
  rw [L0, L7, L1, L6] at q6
  have q9 := q 9
  change v 1 * v 6 - v 3 * v 3 = 0 at q9
  rw [L1, L2] at q9
  have q11 := q 11
  change v 1 * v 7 - v 3 * v 4 = 0 at q11
  rw [L1, L5, L2, L4] at q11
  have q13 := q 13
  change v 1 * v 8 - v 3 * v 5 = 0 at q13
  rw [L1, L7, L2, L6] at q13
  have q15 := q 15
  change v 1 * v 9 - v 2 * v 8 = 0 at q15
  rw [L1, L9, L3, L7] at q15
  have q21 := q 21
  change v 3 * v 9 - v 4 * v 8 = 0 at q21
  rw [L2, L9, L4, L7] at q21
  have q39 := q 39
  change v 11 * v 18 - v 12 * v 17 = 0 at q39
  rw [L13, L11] at q39
  have q41 := q 41
  change v 11 * v 18 - v 14 * v 14 = 0 at q41
  rw [L13, L8] at q41
  have q48 := q 48
  change v 13 * v 19 - v 14 * v 18 = 0 at q48
  rw [L15, L8, L13] at q48
  have q49 := q 49
  change v 13 * v 19 - v 15 * v 17 = 0 at q49
  rw [L15, L10, L11] at q49
  have q50 := q 50
  change v 14 * v 19 - v 15 * v 18 = 0 at q50
  rw [L8, L15, L10, L13] at q50
  have q53 := q 53
  change v 17 * v 19 - v 18 * v 18 = 0 at q53
  rw [L11, L15, L13] at q53
  have q63 := q 63
  change v 21 * v 26 - v 23 * v 23 = 0 at q63
  rw [L12] at q63
  have q72 := q 72
  change v 23 * v 27 - v 24 * v 26 = 0 at q72
  rw [L12] at q72
  have q74 := q 74
  change v 23 * v 28 - v 25 * v 26 = 0 at q74
  rw [L14, L12] at q74
  have q75 := q 75
  change v 23 * v 29 - v 24 * v 28 = 0 at q75
  rw [L14] at q75
  have q76 := q 76
  change v 23 * v 29 - v 25 * v 27 = 0 at q76
  have q78 := q 78
  change v 26 * v 28 - v 27 * v 27 = 0 at q78
  rw [L12, L14] at q78
  have q79 := q 79
  change v 26 * v 29 - v 27 * v 28 = 0 at q79
  rw [L12, L14] at q79
  have q80 := q 80
  change v 27 * v 29 - v 28 * v 28 = 0 at q80
  rw [L14] at q80
  have V0_0 : v 10 = (((-2 : ℝ) / 7) + (-1)*v 20) := by
    linear_combination ((-1 : ℝ) / 2145) * q6 + ((-1 : ℝ) / 15015) * q13
  have V0_1 : v 6 = (245) := by
    linear_combination ((1 : ℝ) / 5) * q9
  have V0_2 : v 11 = (((1272311 : ℝ) / 11661) + ((1 : ℝ) / 429)*v 16) := by
    linear_combination ((-1 : ℝ) / 15) * q9 + ((1 : ℝ) / 2145) * q15 + ((6 : ℝ) / 213785) * q48 + ((-6 : ℝ) / 213785) * q49 + ((10 : ℝ) / 3289) * q50 + ((6358 : ℝ) / 136045) * q53 + ((3 : ℝ) / 213785) * q72 + ((-4 : ℝ) / 19435) * q74 + ((5 : ℝ) / 3289) * q75 + ((-10 : ℝ) / 3289) * q76 + ((-6358 : ℝ) / 136045) * q78 + ((-769 : ℝ) / 19435) * q79
  have V0_3 : v 21 = (((-11690329 : ℝ) / 11661) + ((-14 : ℝ) / 429)*v 16) := by
    linear_combination ((2 : ℝ) / 2145) * q21 + ((-84 : ℝ) / 213785) * q48 + ((84 : ℝ) / 213785) * q49 + ((-140 : ℝ) / 3289) * q50 + ((-12716 : ℝ) / 19435) * q53 + ((-42 : ℝ) / 213785) * q72 + ((56 : ℝ) / 19435) * q74 + ((-70 : ℝ) / 3289) * q75 + ((140 : ℝ) / 3289) * q76 + ((12716 : ℝ) / 19435) * q78 + ((10766 : ℝ) / 19435) * q79
  have V0_4 : v 12 = (((-10559937469 : ℝ) / 163254) + ((7 : ℝ) / 858)*v 16) := by
    linear_combination ((-1 : ℝ) / 4290) * q21 + ((-1 : ℝ) / 455) * q39 + ((1 : ℝ) / 455) * q41 + ((307029 : ℝ) / 2992990) * q48 + ((-307029 : ℝ) / 2992990) * q49 + ((-61277 : ℝ) / 6578) * q50 + ((-19056664 : ℝ) / 136045) * q53 + ((-1 : ℝ) / 1820) * q63 + ((307029 : ℝ) / 5985980) * q72 + ((111442 : ℝ) / 136045) * q74 + ((-61277 : ℝ) / 13156) * q75 + ((61277 : ℝ) / 6578) * q76 + ((19056664 : ℝ) / 136045) * q78 + ((64277641 : ℝ) / 544180) * q79
  have V0_5 : v 22 = (((848938373 : ℝ) / 12558) + ((7 : ℝ) / 66)*v 16) := by
    linear_combination ((-1 : ℝ) / 5) * q11 + ((-1 : ℝ) / 330) * q21 + ((1 : ℝ) / 455) * q39 + ((-1 : ℝ) / 455) * q41 + ((-23301 : ℝ) / 230230) * q48 + ((23301 : ℝ) / 230230) * q49 + ((4789 : ℝ) / 506) * q50 + ((1489862 : ℝ) / 10465) * q53 + ((1 : ℝ) / 1820) * q63 + ((-23301 : ℝ) / 460460) * q72 + ((-8678 : ℝ) / 10465) * q74 + ((4789 : ℝ) / 1012) * q75 + ((-4789 : ℝ) / 506) * q76 + ((-1489862 : ℝ) / 10465) * q78 + ((-5025593 : ℝ) / 41860) * q79
  have V0_6 : v 13 = (((-28600 : ℝ) / 21)) := by
    linear_combination ((-1 : ℝ) / 35) * q13
  have V0_7 : v 23 = (((-658273 : ℝ) / 23)) := by
    linear_combination ((1 : ℝ) / 23) * q48 + ((-1 : ℝ) / 23) * q49 + ((-91 : ℝ) / 23) * q50 + ((-6842 : ℝ) / 115) * q53 + ((1 : ℝ) / 46) * q72 + ((8 : ℝ) / 23) * q74 + ((-91 : ℝ) / 46) * q75 + ((91 : ℝ) / 23) * q76 + ((6842 : ℝ) / 115) * q78 + ((11539 : ℝ) / 230) * q79
  have V0_8 : v 24 = (((1085491 : ℝ) / 299)) := by
    linear_combination ((3 : ℝ) / 1495) * q48 + ((-3 : ℝ) / 1495) * q49 + ((5 : ℝ) / 23) * q50 + ((34969 : ℝ) / 10465) * q53 + ((3 : ℝ) / 2990) * q72 + ((-22 : ℝ) / 1495) * q74 + ((5 : ℝ) / 46) * q75 + ((-5 : ℝ) / 23) * q76 + ((-34969 : ℝ) / 10465) * q78 + ((-8459 : ℝ) / 2990) * q79
  have V0_9 : v 25 = (((-94039 : ℝ) / 299)) := by
    linear_combination ((1 : ℝ) / 2093) * q48 + ((-1 : ℝ) / 2093) * q49 + ((-1 : ℝ) / 23) * q50 + ((-6842 : ℝ) / 10465) * q53 + ((1 : ℝ) / 4186) * q72 + ((9 : ℝ) / 1495) * q74 + ((-1 : ℝ) / 46) * q75 + ((1 : ℝ) / 23) * q76 + ((6842 : ℝ) / 10465) * q78 + ((11539 : ℝ) / 20930) * q79
  have V0_10 : v 27 = (((609 : ℝ) / 13)) := by
    linear_combination ((1 : ℝ) / 65) * q53 + ((-1 : ℝ) / 65) * q78 + ((-1 : ℝ) / 65) * q79
  have V0_11 : v 29 = (((87 : ℝ) / 169)) := by
    linear_combination ((1 : ℝ) / 5915) * q53 + ((-1 : ℝ) / 5915) * q78 + ((-2 : ℝ) / 845) * q79
  try rw [V0_0] at q80
  try rw [V0_1] at q80
  try rw [V0_2] at q80
  try rw [V0_3] at q80
  try rw [V0_4] at q80
  try rw [V0_5] at q80
  try rw [V0_6] at q80
  try rw [V0_7] at q80
  try rw [V0_8] at q80
  try rw [V0_9] at q80
  try rw [V0_10] at q80
  try rw [V0_11] at q80
  have absurd : (1 : ℝ) = 0 := by
    linear_combination ((-2197 : ℝ) / 1942) * q80
  norm_num at absurd

end PEqualNP.Outside.L_gct_236.Width
