import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27552

lemma palette (a b : Fin 3) (hab : a ≠ b) :
    ∃ c : Fin 3, ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma force {α : Type} {a b c x : α} (h : x = a ∨ x = b ∨ x = c)
    (ha : x ≠ a) (hb : x ≠ b) : x = c := by
  rcases h with h | h | h
  · exact (ha h).elim
  · exact (hb h).elim
  · exact h

end PEqualNP.Outside.L_lib_27552

open PEqualNP.Outside.L_lib_27552

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in

theorem PEqualNP.Outside.L_lib_27552 : (
∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 13), (0, 27), (0, 42), (1, 4), (1, 5), (1, 37), (1, 41), (2, 5), (2, 10), (2, 12), (2, 31), (3, 11), (3, 18), (3, 19), (3, 34), (4, 16), (4, 20), (4, 33), (4, 36), (4, 45), (5, 14), (5, 29), (6, 40), (6, 41), (7, 10), (7, 21), (7, 31), (7, 32), (8, 15), (8, 16), (8, 39), (9, 15), (9, 24), (9, 36), (10, 29), (10, 43), (11, 14), (11, 21), (11, 38), (12, 15), (12, 39), (13, 26), (13, 28), (13, 30), (14, 19), (14, 37), (15, 33), (15, 44), (16, 24), (16, 44), (17, 22), (17, 32), (17, 40), (18, 21), (18, 22), (18, 32), (19, 28), (19, 29), (20, 40), (20, 41), (21, 43), (22, 25), (22, 34), (23, 31), (23, 32), (23, 40), (24, 33), (24, 39), (25, 26), (25, 40), (26, 27), (26, 34), (27, 40), (28, 34), (28, 35), (29, 35), (30, 35), (30, 38), (30, 42), (31, 45), (35, 43), (36, 39), (36, 44), (37, 38), (37, 42), (38, 43), (40, 45), (41, 42)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
) := by
  intro E hE
  subst E
  rintro ⟨col, hcol⟩
  have e0 : col 0 ≠ col 6 := hcol (0, 6) (by decide)
  have e1 : col 0 ≠ col 13 := hcol (0, 13) (by decide)
  have e2 : col 0 ≠ col 27 := hcol (0, 27) (by decide)
  have e3 : col 0 ≠ col 42 := hcol (0, 42) (by decide)
  have e4 : col 1 ≠ col 4 := hcol (1, 4) (by decide)
  have e5 : col 1 ≠ col 5 := hcol (1, 5) (by decide)
  have e6 : col 1 ≠ col 37 := hcol (1, 37) (by decide)
  have e7 : col 1 ≠ col 41 := hcol (1, 41) (by decide)
  have e8 : col 2 ≠ col 5 := hcol (2, 5) (by decide)
  have e9 : col 2 ≠ col 10 := hcol (2, 10) (by decide)
  have e10 : col 2 ≠ col 12 := hcol (2, 12) (by decide)
  have e11 : col 2 ≠ col 31 := hcol (2, 31) (by decide)
  have e12 : col 3 ≠ col 11 := hcol (3, 11) (by decide)
  have e13 : col 3 ≠ col 18 := hcol (3, 18) (by decide)
  have e14 : col 3 ≠ col 19 := hcol (3, 19) (by decide)
  have e15 : col 3 ≠ col 34 := hcol (3, 34) (by decide)
  have e16 : col 4 ≠ col 16 := hcol (4, 16) (by decide)
  have e17 : col 4 ≠ col 20 := hcol (4, 20) (by decide)
  have e18 : col 4 ≠ col 33 := hcol (4, 33) (by decide)
  have e19 : col 4 ≠ col 36 := hcol (4, 36) (by decide)
  have e20 : col 4 ≠ col 45 := hcol (4, 45) (by decide)
  have e21 : col 5 ≠ col 14 := hcol (5, 14) (by decide)
  have e22 : col 5 ≠ col 29 := hcol (5, 29) (by decide)
  have e23 : col 6 ≠ col 40 := hcol (6, 40) (by decide)
  have e24 : col 6 ≠ col 41 := hcol (6, 41) (by decide)
  have e25 : col 7 ≠ col 10 := hcol (7, 10) (by decide)
  have e26 : col 7 ≠ col 21 := hcol (7, 21) (by decide)
  have e27 : col 7 ≠ col 31 := hcol (7, 31) (by decide)
  have e28 : col 7 ≠ col 32 := hcol (7, 32) (by decide)
  have e29 : col 8 ≠ col 15 := hcol (8, 15) (by decide)
  have e30 : col 8 ≠ col 16 := hcol (8, 16) (by decide)
  have e31 : col 8 ≠ col 39 := hcol (8, 39) (by decide)
  have e32 : col 9 ≠ col 15 := hcol (9, 15) (by decide)
  have e33 : col 9 ≠ col 24 := hcol (9, 24) (by decide)
  have e34 : col 9 ≠ col 36 := hcol (9, 36) (by decide)
  have e35 : col 10 ≠ col 29 := hcol (10, 29) (by decide)
  have e36 : col 10 ≠ col 43 := hcol (10, 43) (by decide)
  have e37 : col 11 ≠ col 14 := hcol (11, 14) (by decide)
  have e38 : col 11 ≠ col 21 := hcol (11, 21) (by decide)
  have e39 : col 11 ≠ col 38 := hcol (11, 38) (by decide)
  have e40 : col 12 ≠ col 15 := hcol (12, 15) (by decide)
  have e41 : col 12 ≠ col 39 := hcol (12, 39) (by decide)
  have e42 : col 13 ≠ col 26 := hcol (13, 26) (by decide)
  have e43 : col 13 ≠ col 28 := hcol (13, 28) (by decide)
  have e44 : col 13 ≠ col 30 := hcol (13, 30) (by decide)
  have e45 : col 14 ≠ col 19 := hcol (14, 19) (by decide)
  have e46 : col 14 ≠ col 37 := hcol (14, 37) (by decide)
  have e47 : col 15 ≠ col 33 := hcol (15, 33) (by decide)
  have e48 : col 15 ≠ col 44 := hcol (15, 44) (by decide)
  have e49 : col 16 ≠ col 24 := hcol (16, 24) (by decide)
  have e50 : col 16 ≠ col 44 := hcol (16, 44) (by decide)
  have e51 : col 17 ≠ col 22 := hcol (17, 22) (by decide)
  have e52 : col 17 ≠ col 32 := hcol (17, 32) (by decide)
  have e53 : col 17 ≠ col 40 := hcol (17, 40) (by decide)
  have e54 : col 18 ≠ col 21 := hcol (18, 21) (by decide)
  have e55 : col 18 ≠ col 22 := hcol (18, 22) (by decide)
  have e56 : col 18 ≠ col 32 := hcol (18, 32) (by decide)
  have e57 : col 19 ≠ col 28 := hcol (19, 28) (by decide)
  have e58 : col 19 ≠ col 29 := hcol (19, 29) (by decide)
  have e59 : col 20 ≠ col 40 := hcol (20, 40) (by decide)
  have e60 : col 20 ≠ col 41 := hcol (20, 41) (by decide)
  have e61 : col 21 ≠ col 43 := hcol (21, 43) (by decide)
  have e62 : col 22 ≠ col 25 := hcol (22, 25) (by decide)
  have e63 : col 22 ≠ col 34 := hcol (22, 34) (by decide)
  have e64 : col 23 ≠ col 31 := hcol (23, 31) (by decide)
  have e65 : col 23 ≠ col 32 := hcol (23, 32) (by decide)
  have e66 : col 23 ≠ col 40 := hcol (23, 40) (by decide)
  have e67 : col 24 ≠ col 33 := hcol (24, 33) (by decide)
  have e68 : col 24 ≠ col 39 := hcol (24, 39) (by decide)
  have e69 : col 25 ≠ col 26 := hcol (25, 26) (by decide)
  have e70 : col 25 ≠ col 40 := hcol (25, 40) (by decide)
  have e71 : col 26 ≠ col 27 := hcol (26, 27) (by decide)
  have e72 : col 26 ≠ col 34 := hcol (26, 34) (by decide)
  have e73 : col 27 ≠ col 40 := hcol (27, 40) (by decide)
  have e74 : col 28 ≠ col 34 := hcol (28, 34) (by decide)
  have e75 : col 28 ≠ col 35 := hcol (28, 35) (by decide)
  have e76 : col 29 ≠ col 35 := hcol (29, 35) (by decide)
  have e77 : col 30 ≠ col 35 := hcol (30, 35) (by decide)
  have e78 : col 30 ≠ col 38 := hcol (30, 38) (by decide)
  have e79 : col 30 ≠ col 42 := hcol (30, 42) (by decide)
  have e80 : col 31 ≠ col 45 := hcol (31, 45) (by decide)
  have e81 : col 35 ≠ col 43 := hcol (35, 43) (by decide)
  have e82 : col 36 ≠ col 39 := hcol (36, 39) (by decide)
  have e83 : col 36 ≠ col 44 := hcol (36, 44) (by decide)
  have e84 : col 37 ≠ col 38 := hcol (37, 38) (by decide)
  have e85 : col 37 ≠ col 42 := hcol (37, 42) (by decide)
  have e86 : col 38 ≠ col 43 := hcol (38, 43) (by decide)
  have e87 : col 40 ≠ col 45 := hcol (40, 45) (by decide)
  have e88 : col 41 ≠ col 42 := hcol (41, 42) (by decide)
  obtain ⟨third, hp⟩ := palette (col 40) (col 6) (Ne.symm e23)
  let p1 : Prop := col 0 = col 40
  let p2 : Prop := col 0 = col 6
  let p3 : Prop := col 0 = third
  let p4 : Prop := col 1 = col 40
  let p5 : Prop := col 1 = col 6
  let p6 : Prop := col 1 = third
  let p7 : Prop := col 2 = col 40
  let p8 : Prop := col 2 = col 6
  let p9 : Prop := col 2 = third
  let p10 : Prop := col 3 = col 40
  let p11 : Prop := col 3 = col 6
  let p12 : Prop := col 3 = third
  let p13 : Prop := col 4 = col 40
  let p14 : Prop := col 4 = col 6
  let p15 : Prop := col 4 = third
  let p16 : Prop := col 5 = col 40
  let p17 : Prop := col 5 = col 6
  let p18 : Prop := col 5 = third
  let p19 : Prop := col 6 = col 40
  let p20 : Prop := col 6 = col 6
  let p21 : Prop := col 6 = third
  let p22 : Prop := col 7 = col 40
  let p23 : Prop := col 7 = col 6
  let p24 : Prop := col 7 = third
  let p25 : Prop := col 8 = col 40
  let p26 : Prop := col 8 = col 6
  let p27 : Prop := col 8 = third
  let p28 : Prop := col 9 = col 40
  let p29 : Prop := col 9 = col 6
  let p30 : Prop := col 9 = third
  let p31 : Prop := col 10 = col 40
  let p32 : Prop := col 10 = col 6
  let p33 : Prop := col 10 = third
  let p34 : Prop := col 11 = col 40
  let p35 : Prop := col 11 = col 6
  let p36 : Prop := col 11 = third
  let p37 : Prop := col 12 = col 40
  let p38 : Prop := col 12 = col 6
  let p39 : Prop := col 12 = third
  let p40 : Prop := col 13 = col 40
  let p41 : Prop := col 13 = col 6
  let p42 : Prop := col 13 = third
  let p43 : Prop := col 14 = col 40
  let p44 : Prop := col 14 = col 6
  let p45 : Prop := col 14 = third
  let p46 : Prop := col 15 = col 40
  let p47 : Prop := col 15 = col 6
  let p48 : Prop := col 15 = third
  let p49 : Prop := col 16 = col 40
  let p50 : Prop := col 16 = col 6
  let p51 : Prop := col 16 = third
  let p52 : Prop := col 17 = col 40
  let p53 : Prop := col 17 = col 6
  let p54 : Prop := col 17 = third
  let p55 : Prop := col 18 = col 40
  let p56 : Prop := col 18 = col 6
  let p57 : Prop := col 18 = third
  let p58 : Prop := col 19 = col 40
  let p59 : Prop := col 19 = col 6
  let p60 : Prop := col 19 = third
  let p61 : Prop := col 20 = col 40
  let p62 : Prop := col 20 = col 6
  let p63 : Prop := col 20 = third
  let p64 : Prop := col 21 = col 40
  let p65 : Prop := col 21 = col 6
  let p66 : Prop := col 21 = third
  let p67 : Prop := col 22 = col 40
  let p68 : Prop := col 22 = col 6
  let p69 : Prop := col 22 = third
  let p70 : Prop := col 23 = col 40
  let p71 : Prop := col 23 = col 6
  let p72 : Prop := col 23 = third
  let p73 : Prop := col 24 = col 40
  let p74 : Prop := col 24 = col 6
  let p75 : Prop := col 24 = third
  let p76 : Prop := col 25 = col 40
  let p77 : Prop := col 25 = col 6
  let p78 : Prop := col 25 = third
  let p79 : Prop := col 26 = col 40
  let p80 : Prop := col 26 = col 6
  let p81 : Prop := col 26 = third
  let p82 : Prop := col 27 = col 40
  let p83 : Prop := col 27 = col 6
  let p84 : Prop := col 27 = third
  let p85 : Prop := col 28 = col 40
  let p86 : Prop := col 28 = col 6
  let p87 : Prop := col 28 = third
  let p88 : Prop := col 29 = col 40
  let p89 : Prop := col 29 = col 6
  let p90 : Prop := col 29 = third
  let p91 : Prop := col 30 = col 40
  let p92 : Prop := col 30 = col 6
  let p93 : Prop := col 30 = third
  let p94 : Prop := col 31 = col 40
  let p95 : Prop := col 31 = col 6
  let p96 : Prop := col 31 = third
  let p97 : Prop := col 32 = col 40
  let p98 : Prop := col 32 = col 6
  let p99 : Prop := col 32 = third
  let p100 : Prop := col 33 = col 40
  let p101 : Prop := col 33 = col 6
  let p102 : Prop := col 33 = third
  let p103 : Prop := col 34 = col 40
  let p104 : Prop := col 34 = col 6
  let p105 : Prop := col 34 = third
  let p106 : Prop := col 35 = col 40
  let p107 : Prop := col 35 = col 6
  let p108 : Prop := col 35 = third
  let p109 : Prop := col 36 = col 40
  let p110 : Prop := col 36 = col 6
  let p111 : Prop := col 36 = third
  let p112 : Prop := col 37 = col 40
  let p113 : Prop := col 37 = col 6
  let p114 : Prop := col 37 = third
  let p115 : Prop := col 38 = col 40
  let p116 : Prop := col 38 = col 6
  let p117 : Prop := col 38 = third
  let p118 : Prop := col 39 = col 40
  let p119 : Prop := col 39 = col 6
  let p120 : Prop := col 39 = third
  let p121 : Prop := col 40 = col 40
  let p122 : Prop := col 40 = col 6
  let p123 : Prop := col 40 = third
  let p124 : Prop := col 41 = col 40
  let p125 : Prop := col 41 = col 6
  let p126 : Prop := col 41 = third
  let p127 : Prop := col 42 = col 40
  let p128 : Prop := col 42 = col 6
  let p129 : Prop := col 42 = third
  let p130 : Prop := col 43 = col 40
  let p131 : Prop := col 43 = col 6
  let p132 : Prop := col 43 = third
  let p133 : Prop := col 44 = col 40
  let p134 : Prop := col 44 = col 6
  let p135 : Prop := col 44 = third
  let p136 : Prop := col 45 = col 40
  let p137 : Prop := col 45 = col 6
  let p138 : Prop := col 45 = third
  have b0 : (¬ p1) → (¬ p2) → (¬ p3) → False := fun h0 h1 h2 => h2 (force (hp (col 0)) h0 h1)
  have b1 : (¬ p4) → (¬ p5) → (¬ p6) → False := fun h0 h1 h2 => h2 (force (hp (col 1)) h0 h1)
  have b2 : (¬ p7) → (¬ p8) → (¬ p9) → False := fun h0 h1 h2 => h2 (force (hp (col 2)) h0 h1)
  have b3 : (¬ p10) → (¬ p11) → (¬ p12) → False := fun h0 h1 h2 => h2 (force (hp (col 3)) h0 h1)
  have b4 : (¬ p13) → (¬ p14) → (¬ p15) → False := fun h0 h1 h2 => h2 (force (hp (col 4)) h0 h1)
  have b5 : (¬ p16) → (¬ p17) → (¬ p18) → False := fun h0 h1 h2 => h2 (force (hp (col 5)) h0 h1)
  have b6 : (¬ p19) → (¬ p20) → (¬ p21) → False := fun h0 h1 h2 => h2 (force (hp (col 6)) h0 h1)
  have b7 : (¬ p22) → (¬ p23) → (¬ p24) → False := fun h0 h1 h2 => h2 (force (hp (col 7)) h0 h1)
  have b8 : (¬ p25) → (¬ p26) → (¬ p27) → False := fun h0 h1 h2 => h2 (force (hp (col 8)) h0 h1)
  have b9 : (¬ p28) → (¬ p29) → (¬ p30) → False := fun h0 h1 h2 => h2 (force (hp (col 9)) h0 h1)
  have b10 : (¬ p31) → (¬ p32) → (¬ p33) → False := fun h0 h1 h2 => h2 (force (hp (col 10)) h0 h1)
  have b11 : (¬ p34) → (¬ p35) → (¬ p36) → False := fun h0 h1 h2 => h2 (force (hp (col 11)) h0 h1)
  have b12 : (¬ p37) → (¬ p38) → (¬ p39) → False := fun h0 h1 h2 => h2 (force (hp (col 12)) h0 h1)
  have b13 : (¬ p40) → (¬ p41) → (¬ p42) → False := fun h0 h1 h2 => h2 (force (hp (col 13)) h0 h1)
  have b14 : (¬ p43) → (¬ p44) → (¬ p45) → False := fun h0 h1 h2 => h2 (force (hp (col 14)) h0 h1)
  have b15 : (¬ p46) → (¬ p47) → (¬ p48) → False := fun h0 h1 h2 => h2 (force (hp (col 15)) h0 h1)
  have b16 : (¬ p49) → (¬ p50) → (¬ p51) → False := fun h0 h1 h2 => h2 (force (hp (col 16)) h0 h1)
  have b17 : (¬ p52) → (¬ p53) → (¬ p54) → False := fun h0 h1 h2 => h2 (force (hp (col 17)) h0 h1)
  have b18 : (¬ p55) → (¬ p56) → (¬ p57) → False := fun h0 h1 h2 => h2 (force (hp (col 18)) h0 h1)
  have b19 : (¬ p58) → (¬ p59) → (¬ p60) → False := fun h0 h1 h2 => h2 (force (hp (col 19)) h0 h1)
  have b20 : (¬ p61) → (¬ p62) → (¬ p63) → False := fun h0 h1 h2 => h2 (force (hp (col 20)) h0 h1)
  have b21 : (¬ p64) → (¬ p65) → (¬ p66) → False := fun h0 h1 h2 => h2 (force (hp (col 21)) h0 h1)
  have b22 : (¬ p67) → (¬ p68) → (¬ p69) → False := fun h0 h1 h2 => h2 (force (hp (col 22)) h0 h1)
  have b23 : (¬ p70) → (¬ p71) → (¬ p72) → False := fun h0 h1 h2 => h2 (force (hp (col 23)) h0 h1)
  have b24 : (¬ p73) → (¬ p74) → (¬ p75) → False := fun h0 h1 h2 => h2 (force (hp (col 24)) h0 h1)
  have b25 : (¬ p76) → (¬ p77) → (¬ p78) → False := fun h0 h1 h2 => h2 (force (hp (col 25)) h0 h1)
  have b26 : (¬ p79) → (¬ p80) → (¬ p81) → False := fun h0 h1 h2 => h2 (force (hp (col 26)) h0 h1)
  have b27 : (¬ p82) → (¬ p83) → (¬ p84) → False := fun h0 h1 h2 => h2 (force (hp (col 27)) h0 h1)
  have b28 : (¬ p85) → (¬ p86) → (¬ p87) → False := fun h0 h1 h2 => h2 (force (hp (col 28)) h0 h1)
  have b29 : (¬ p88) → (¬ p89) → (¬ p90) → False := fun h0 h1 h2 => h2 (force (hp (col 29)) h0 h1)
  have b30 : (¬ p91) → (¬ p92) → (¬ p93) → False := fun h0 h1 h2 => h2 (force (hp (col 30)) h0 h1)
  have b31 : (¬ p94) → (¬ p95) → (¬ p96) → False := fun h0 h1 h2 => h2 (force (hp (col 31)) h0 h1)
  have b32 : (¬ p97) → (¬ p98) → (¬ p99) → False := fun h0 h1 h2 => h2 (force (hp (col 32)) h0 h1)
  have b33 : (¬ p100) → (¬ p101) → (¬ p102) → False := fun h0 h1 h2 => h2 (force (hp (col 33)) h0 h1)
  have b34 : (¬ p103) → (¬ p104) → (¬ p105) → False := fun h0 h1 h2 => h2 (force (hp (col 34)) h0 h1)
  have b35 : (¬ p106) → (¬ p107) → (¬ p108) → False := fun h0 h1 h2 => h2 (force (hp (col 35)) h0 h1)
  have b36 : (¬ p109) → (¬ p110) → (¬ p111) → False := fun h0 h1 h2 => h2 (force (hp (col 36)) h0 h1)
  have b37 : (¬ p112) → (¬ p113) → (¬ p114) → False := fun h0 h1 h2 => h2 (force (hp (col 37)) h0 h1)
  have b38 : (¬ p115) → (¬ p116) → (¬ p117) → False := fun h0 h1 h2 => h2 (force (hp (col 38)) h0 h1)
  have b39 : (¬ p118) → (¬ p119) → (¬ p120) → False := fun h0 h1 h2 => h2 (force (hp (col 39)) h0 h1)
  have b40 : (¬ p121) → (¬ p122) → (¬ p123) → False := fun h0 h1 h2 => h2 (force (hp (col 40)) h0 h1)
  have b41 : (¬ p124) → (¬ p125) → (¬ p126) → False := fun h0 h1 h2 => h2 (force (hp (col 41)) h0 h1)
  have b42 : (¬ p127) → (¬ p128) → (¬ p129) → False := fun h0 h1 h2 => h2 (force (hp (col 42)) h0 h1)
  have b43 : (¬ p130) → (¬ p131) → (¬ p132) → False := fun h0 h1 h2 => h2 (force (hp (col 43)) h0 h1)
  have b44 : (¬ p133) → (¬ p134) → (¬ p135) → False := fun h0 h1 h2 => h2 (force (hp (col 44)) h0 h1)
  have b45 : (¬ p136) → (¬ p137) → (¬ p138) → False := fun h0 h1 h2 => h2 (force (hp (col 45)) h0 h1)
  have b46 : p1 → p19 → False := fun h0 h1 => e0 (h0.trans h1.symm)
  have b47 : p2 → p20 → False := fun h0 h1 => e0 (h0.trans h1.symm)
  have b48 : p3 → p21 → False := fun h0 h1 => e0 (h0.trans h1.symm)
  have b49 : p1 → p40 → False := fun h0 h1 => e1 (h0.trans h1.symm)
  have b50 : p2 → p41 → False := fun h0 h1 => e1 (h0.trans h1.symm)
  have b51 : p3 → p42 → False := fun h0 h1 => e1 (h0.trans h1.symm)
  have b52 : p1 → p82 → False := fun h0 h1 => e2 (h0.trans h1.symm)
  have b53 : p2 → p83 → False := fun h0 h1 => e2 (h0.trans h1.symm)
  have b54 : p3 → p84 → False := fun h0 h1 => e2 (h0.trans h1.symm)
  have b55 : p1 → p127 → False := fun h0 h1 => e3 (h0.trans h1.symm)
  have b56 : p2 → p128 → False := fun h0 h1 => e3 (h0.trans h1.symm)
  have b57 : p3 → p129 → False := fun h0 h1 => e3 (h0.trans h1.symm)
  have b58 : p4 → p13 → False := fun h0 h1 => e4 (h0.trans h1.symm)
  have b59 : p5 → p14 → False := fun h0 h1 => e4 (h0.trans h1.symm)
  have b60 : p6 → p15 → False := fun h0 h1 => e4 (h0.trans h1.symm)
  have b61 : p4 → p16 → False := fun h0 h1 => e5 (h0.trans h1.symm)
  have b62 : p5 → p17 → False := fun h0 h1 => e5 (h0.trans h1.symm)
  have b63 : p6 → p18 → False := fun h0 h1 => e5 (h0.trans h1.symm)
  have b64 : p4 → p112 → False := fun h0 h1 => e6 (h0.trans h1.symm)
  have b65 : p5 → p113 → False := fun h0 h1 => e6 (h0.trans h1.symm)
  have b66 : p6 → p114 → False := fun h0 h1 => e6 (h0.trans h1.symm)
  have b67 : p4 → p124 → False := fun h0 h1 => e7 (h0.trans h1.symm)
  have b68 : p5 → p125 → False := fun h0 h1 => e7 (h0.trans h1.symm)
  have b69 : p6 → p126 → False := fun h0 h1 => e7 (h0.trans h1.symm)
  have b70 : p7 → p16 → False := fun h0 h1 => e8 (h0.trans h1.symm)
  have b71 : p8 → p17 → False := fun h0 h1 => e8 (h0.trans h1.symm)
  have b72 : p9 → p18 → False := fun h0 h1 => e8 (h0.trans h1.symm)
  have b73 : p7 → p31 → False := fun h0 h1 => e9 (h0.trans h1.symm)
  have b74 : p8 → p32 → False := fun h0 h1 => e9 (h0.trans h1.symm)
  have b75 : p9 → p33 → False := fun h0 h1 => e9 (h0.trans h1.symm)
  have b76 : p7 → p37 → False := fun h0 h1 => e10 (h0.trans h1.symm)
  have b77 : p8 → p38 → False := fun h0 h1 => e10 (h0.trans h1.symm)
  have b78 : p9 → p39 → False := fun h0 h1 => e10 (h0.trans h1.symm)
  have b79 : p7 → p94 → False := fun h0 h1 => e11 (h0.trans h1.symm)
  have b80 : p8 → p95 → False := fun h0 h1 => e11 (h0.trans h1.symm)
  have b81 : p9 → p96 → False := fun h0 h1 => e11 (h0.trans h1.symm)
  have b82 : p10 → p34 → False := fun h0 h1 => e12 (h0.trans h1.symm)
  have b83 : p11 → p35 → False := fun h0 h1 => e12 (h0.trans h1.symm)
  have b84 : p12 → p36 → False := fun h0 h1 => e12 (h0.trans h1.symm)
  have b85 : p10 → p55 → False := fun h0 h1 => e13 (h0.trans h1.symm)
  have b86 : p11 → p56 → False := fun h0 h1 => e13 (h0.trans h1.symm)
  have b87 : p12 → p57 → False := fun h0 h1 => e13 (h0.trans h1.symm)
  have b88 : p10 → p58 → False := fun h0 h1 => e14 (h0.trans h1.symm)
  have b89 : p11 → p59 → False := fun h0 h1 => e14 (h0.trans h1.symm)
  have b90 : p12 → p60 → False := fun h0 h1 => e14 (h0.trans h1.symm)
  have b91 : p10 → p103 → False := fun h0 h1 => e15 (h0.trans h1.symm)
  have b92 : p11 → p104 → False := fun h0 h1 => e15 (h0.trans h1.symm)
  have b93 : p12 → p105 → False := fun h0 h1 => e15 (h0.trans h1.symm)
  have b94 : p13 → p49 → False := fun h0 h1 => e16 (h0.trans h1.symm)
  have b95 : p14 → p50 → False := fun h0 h1 => e16 (h0.trans h1.symm)
  have b96 : p15 → p51 → False := fun h0 h1 => e16 (h0.trans h1.symm)
  have b97 : p13 → p61 → False := fun h0 h1 => e17 (h0.trans h1.symm)
  have b98 : p14 → p62 → False := fun h0 h1 => e17 (h0.trans h1.symm)
  have b99 : p15 → p63 → False := fun h0 h1 => e17 (h0.trans h1.symm)
  have b100 : p13 → p100 → False := fun h0 h1 => e18 (h0.trans h1.symm)
  have b101 : p14 → p101 → False := fun h0 h1 => e18 (h0.trans h1.symm)
  have b102 : p15 → p102 → False := fun h0 h1 => e18 (h0.trans h1.symm)
  have b103 : p13 → p109 → False := fun h0 h1 => e19 (h0.trans h1.symm)
  have b104 : p14 → p110 → False := fun h0 h1 => e19 (h0.trans h1.symm)
  have b105 : p15 → p111 → False := fun h0 h1 => e19 (h0.trans h1.symm)
  have b106 : p13 → p136 → False := fun h0 h1 => e20 (h0.trans h1.symm)
  have b107 : p14 → p137 → False := fun h0 h1 => e20 (h0.trans h1.symm)
  have b108 : p15 → p138 → False := fun h0 h1 => e20 (h0.trans h1.symm)
  have b109 : p16 → p43 → False := fun h0 h1 => e21 (h0.trans h1.symm)
  have b110 : p17 → p44 → False := fun h0 h1 => e21 (h0.trans h1.symm)
  have b111 : p18 → p45 → False := fun h0 h1 => e21 (h0.trans h1.symm)
  have b112 : p16 → p88 → False := fun h0 h1 => e22 (h0.trans h1.symm)
  have b113 : p17 → p89 → False := fun h0 h1 => e22 (h0.trans h1.symm)
  have b114 : p18 → p90 → False := fun h0 h1 => e22 (h0.trans h1.symm)
  have b115 : p19 → p121 → False := fun h0 h1 => e23 (h0.trans h1.symm)
  have b116 : p20 → p122 → False := fun h0 h1 => e23 (h0.trans h1.symm)
  have b117 : p21 → p123 → False := fun h0 h1 => e23 (h0.trans h1.symm)
  have b118 : p19 → p124 → False := fun h0 h1 => e24 (h0.trans h1.symm)
  have b119 : p20 → p125 → False := fun h0 h1 => e24 (h0.trans h1.symm)
  have b120 : p21 → p126 → False := fun h0 h1 => e24 (h0.trans h1.symm)
  have b121 : p22 → p31 → False := fun h0 h1 => e25 (h0.trans h1.symm)
  have b122 : p23 → p32 → False := fun h0 h1 => e25 (h0.trans h1.symm)
  have b123 : p24 → p33 → False := fun h0 h1 => e25 (h0.trans h1.symm)
  have b124 : p22 → p64 → False := fun h0 h1 => e26 (h0.trans h1.symm)
  have b125 : p23 → p65 → False := fun h0 h1 => e26 (h0.trans h1.symm)
  have b126 : p24 → p66 → False := fun h0 h1 => e26 (h0.trans h1.symm)
  have b127 : p22 → p94 → False := fun h0 h1 => e27 (h0.trans h1.symm)
  have b128 : p23 → p95 → False := fun h0 h1 => e27 (h0.trans h1.symm)
  have b129 : p24 → p96 → False := fun h0 h1 => e27 (h0.trans h1.symm)
  have b130 : p22 → p97 → False := fun h0 h1 => e28 (h0.trans h1.symm)
  have b131 : p23 → p98 → False := fun h0 h1 => e28 (h0.trans h1.symm)
  have b132 : p24 → p99 → False := fun h0 h1 => e28 (h0.trans h1.symm)
  have b133 : p25 → p46 → False := fun h0 h1 => e29 (h0.trans h1.symm)
  have b134 : p26 → p47 → False := fun h0 h1 => e29 (h0.trans h1.symm)
  have b135 : p27 → p48 → False := fun h0 h1 => e29 (h0.trans h1.symm)
  have b136 : p25 → p49 → False := fun h0 h1 => e30 (h0.trans h1.symm)
  have b137 : p26 → p50 → False := fun h0 h1 => e30 (h0.trans h1.symm)
  have b138 : p27 → p51 → False := fun h0 h1 => e30 (h0.trans h1.symm)
  have b139 : p25 → p118 → False := fun h0 h1 => e31 (h0.trans h1.symm)
  have b140 : p26 → p119 → False := fun h0 h1 => e31 (h0.trans h1.symm)
  have b141 : p27 → p120 → False := fun h0 h1 => e31 (h0.trans h1.symm)
  have b142 : p28 → p46 → False := fun h0 h1 => e32 (h0.trans h1.symm)
  have b143 : p29 → p47 → False := fun h0 h1 => e32 (h0.trans h1.symm)
  have b144 : p30 → p48 → False := fun h0 h1 => e32 (h0.trans h1.symm)
  have b145 : p28 → p73 → False := fun h0 h1 => e33 (h0.trans h1.symm)
  have b146 : p29 → p74 → False := fun h0 h1 => e33 (h0.trans h1.symm)
  have b147 : p30 → p75 → False := fun h0 h1 => e33 (h0.trans h1.symm)
  have b148 : p28 → p109 → False := fun h0 h1 => e34 (h0.trans h1.symm)
  have b149 : p29 → p110 → False := fun h0 h1 => e34 (h0.trans h1.symm)
  have b150 : p30 → p111 → False := fun h0 h1 => e34 (h0.trans h1.symm)
  have b151 : p31 → p88 → False := fun h0 h1 => e35 (h0.trans h1.symm)
  have b152 : p32 → p89 → False := fun h0 h1 => e35 (h0.trans h1.symm)
  have b153 : p33 → p90 → False := fun h0 h1 => e35 (h0.trans h1.symm)
  have b154 : p31 → p130 → False := fun h0 h1 => e36 (h0.trans h1.symm)
  have b155 : p32 → p131 → False := fun h0 h1 => e36 (h0.trans h1.symm)
  have b156 : p33 → p132 → False := fun h0 h1 => e36 (h0.trans h1.symm)
  have b157 : p34 → p43 → False := fun h0 h1 => e37 (h0.trans h1.symm)
  have b158 : p35 → p44 → False := fun h0 h1 => e37 (h0.trans h1.symm)
  have b159 : p36 → p45 → False := fun h0 h1 => e37 (h0.trans h1.symm)
  have b160 : p34 → p64 → False := fun h0 h1 => e38 (h0.trans h1.symm)
  have b161 : p35 → p65 → False := fun h0 h1 => e38 (h0.trans h1.symm)
  have b162 : p36 → p66 → False := fun h0 h1 => e38 (h0.trans h1.symm)
  have b163 : p34 → p115 → False := fun h0 h1 => e39 (h0.trans h1.symm)
  have b164 : p35 → p116 → False := fun h0 h1 => e39 (h0.trans h1.symm)
  have b165 : p36 → p117 → False := fun h0 h1 => e39 (h0.trans h1.symm)
  have b166 : p37 → p46 → False := fun h0 h1 => e40 (h0.trans h1.symm)
  have b167 : p38 → p47 → False := fun h0 h1 => e40 (h0.trans h1.symm)
  have b168 : p39 → p48 → False := fun h0 h1 => e40 (h0.trans h1.symm)
  have b169 : p37 → p118 → False := fun h0 h1 => e41 (h0.trans h1.symm)
  have b170 : p38 → p119 → False := fun h0 h1 => e41 (h0.trans h1.symm)
  have b171 : p39 → p120 → False := fun h0 h1 => e41 (h0.trans h1.symm)
  have b172 : p40 → p79 → False := fun h0 h1 => e42 (h0.trans h1.symm)
  have b173 : p41 → p80 → False := fun h0 h1 => e42 (h0.trans h1.symm)
  have b174 : p42 → p81 → False := fun h0 h1 => e42 (h0.trans h1.symm)
  have b175 : p40 → p85 → False := fun h0 h1 => e43 (h0.trans h1.symm)
  have b176 : p41 → p86 → False := fun h0 h1 => e43 (h0.trans h1.symm)
  have b177 : p42 → p87 → False := fun h0 h1 => e43 (h0.trans h1.symm)
  have b178 : p40 → p91 → False := fun h0 h1 => e44 (h0.trans h1.symm)
  have b179 : p41 → p92 → False := fun h0 h1 => e44 (h0.trans h1.symm)
  have b180 : p42 → p93 → False := fun h0 h1 => e44 (h0.trans h1.symm)
  have b181 : p43 → p58 → False := fun h0 h1 => e45 (h0.trans h1.symm)
  have b182 : p44 → p59 → False := fun h0 h1 => e45 (h0.trans h1.symm)
  have b183 : p45 → p60 → False := fun h0 h1 => e45 (h0.trans h1.symm)
  have b184 : p43 → p112 → False := fun h0 h1 => e46 (h0.trans h1.symm)
  have b185 : p44 → p113 → False := fun h0 h1 => e46 (h0.trans h1.symm)
  have b186 : p45 → p114 → False := fun h0 h1 => e46 (h0.trans h1.symm)
  have b187 : p46 → p100 → False := fun h0 h1 => e47 (h0.trans h1.symm)
  have b188 : p47 → p101 → False := fun h0 h1 => e47 (h0.trans h1.symm)
  have b189 : p48 → p102 → False := fun h0 h1 => e47 (h0.trans h1.symm)
  have b190 : p46 → p133 → False := fun h0 h1 => e48 (h0.trans h1.symm)
  have b191 : p47 → p134 → False := fun h0 h1 => e48 (h0.trans h1.symm)
  have b192 : p48 → p135 → False := fun h0 h1 => e48 (h0.trans h1.symm)
  have b193 : p49 → p73 → False := fun h0 h1 => e49 (h0.trans h1.symm)
  have b194 : p50 → p74 → False := fun h0 h1 => e49 (h0.trans h1.symm)
  have b195 : p51 → p75 → False := fun h0 h1 => e49 (h0.trans h1.symm)
  have b196 : p49 → p133 → False := fun h0 h1 => e50 (h0.trans h1.symm)
  have b197 : p50 → p134 → False := fun h0 h1 => e50 (h0.trans h1.symm)
  have b198 : p51 → p135 → False := fun h0 h1 => e50 (h0.trans h1.symm)
  have b199 : p52 → p67 → False := fun h0 h1 => e51 (h0.trans h1.symm)
  have b200 : p53 → p68 → False := fun h0 h1 => e51 (h0.trans h1.symm)
  have b201 : p54 → p69 → False := fun h0 h1 => e51 (h0.trans h1.symm)
  have b202 : p52 → p97 → False := fun h0 h1 => e52 (h0.trans h1.symm)
  have b203 : p53 → p98 → False := fun h0 h1 => e52 (h0.trans h1.symm)
  have b204 : p54 → p99 → False := fun h0 h1 => e52 (h0.trans h1.symm)
  have b205 : p52 → p121 → False := fun h0 h1 => e53 (h0.trans h1.symm)
  have b206 : p53 → p122 → False := fun h0 h1 => e53 (h0.trans h1.symm)
  have b207 : p54 → p123 → False := fun h0 h1 => e53 (h0.trans h1.symm)
  have b208 : p55 → p64 → False := fun h0 h1 => e54 (h0.trans h1.symm)
  have b209 : p56 → p65 → False := fun h0 h1 => e54 (h0.trans h1.symm)
  have b210 : p57 → p66 → False := fun h0 h1 => e54 (h0.trans h1.symm)
  have b211 : p55 → p67 → False := fun h0 h1 => e55 (h0.trans h1.symm)
  have b212 : p56 → p68 → False := fun h0 h1 => e55 (h0.trans h1.symm)
  have b213 : p57 → p69 → False := fun h0 h1 => e55 (h0.trans h1.symm)
  have b214 : p55 → p97 → False := fun h0 h1 => e56 (h0.trans h1.symm)
  have b215 : p56 → p98 → False := fun h0 h1 => e56 (h0.trans h1.symm)
  have b216 : p57 → p99 → False := fun h0 h1 => e56 (h0.trans h1.symm)
  have b217 : p58 → p85 → False := fun h0 h1 => e57 (h0.trans h1.symm)
  have b218 : p59 → p86 → False := fun h0 h1 => e57 (h0.trans h1.symm)
  have b219 : p60 → p87 → False := fun h0 h1 => e57 (h0.trans h1.symm)
  have b220 : p58 → p88 → False := fun h0 h1 => e58 (h0.trans h1.symm)
  have b221 : p59 → p89 → False := fun h0 h1 => e58 (h0.trans h1.symm)
  have b222 : p60 → p90 → False := fun h0 h1 => e58 (h0.trans h1.symm)
  have b223 : p61 → p121 → False := fun h0 h1 => e59 (h0.trans h1.symm)
  have b224 : p62 → p122 → False := fun h0 h1 => e59 (h0.trans h1.symm)
  have b225 : p63 → p123 → False := fun h0 h1 => e59 (h0.trans h1.symm)
  have b226 : p61 → p124 → False := fun h0 h1 => e60 (h0.trans h1.symm)
  have b227 : p62 → p125 → False := fun h0 h1 => e60 (h0.trans h1.symm)
  have b228 : p63 → p126 → False := fun h0 h1 => e60 (h0.trans h1.symm)
  have b229 : p64 → p130 → False := fun h0 h1 => e61 (h0.trans h1.symm)
  have b230 : p65 → p131 → False := fun h0 h1 => e61 (h0.trans h1.symm)
  have b231 : p66 → p132 → False := fun h0 h1 => e61 (h0.trans h1.symm)
  have b232 : p67 → p76 → False := fun h0 h1 => e62 (h0.trans h1.symm)
  have b233 : p68 → p77 → False := fun h0 h1 => e62 (h0.trans h1.symm)
  have b234 : p69 → p78 → False := fun h0 h1 => e62 (h0.trans h1.symm)
  have b235 : p67 → p103 → False := fun h0 h1 => e63 (h0.trans h1.symm)
  have b236 : p68 → p104 → False := fun h0 h1 => e63 (h0.trans h1.symm)
  have b237 : p69 → p105 → False := fun h0 h1 => e63 (h0.trans h1.symm)
  have b238 : p70 → p94 → False := fun h0 h1 => e64 (h0.trans h1.symm)
  have b239 : p71 → p95 → False := fun h0 h1 => e64 (h0.trans h1.symm)
  have b240 : p72 → p96 → False := fun h0 h1 => e64 (h0.trans h1.symm)
  have b241 : p70 → p97 → False := fun h0 h1 => e65 (h0.trans h1.symm)
  have b242 : p71 → p98 → False := fun h0 h1 => e65 (h0.trans h1.symm)
  have b243 : p72 → p99 → False := fun h0 h1 => e65 (h0.trans h1.symm)
  have b244 : p70 → p121 → False := fun h0 h1 => e66 (h0.trans h1.symm)
  have b245 : p71 → p122 → False := fun h0 h1 => e66 (h0.trans h1.symm)
  have b246 : p72 → p123 → False := fun h0 h1 => e66 (h0.trans h1.symm)
  have b247 : p73 → p100 → False := fun h0 h1 => e67 (h0.trans h1.symm)
  have b248 : p74 → p101 → False := fun h0 h1 => e67 (h0.trans h1.symm)
  have b249 : p75 → p102 → False := fun h0 h1 => e67 (h0.trans h1.symm)
  have b250 : p73 → p118 → False := fun h0 h1 => e68 (h0.trans h1.symm)
  have b251 : p74 → p119 → False := fun h0 h1 => e68 (h0.trans h1.symm)
  have b252 : p75 → p120 → False := fun h0 h1 => e68 (h0.trans h1.symm)
  have b253 : p76 → p79 → False := fun h0 h1 => e69 (h0.trans h1.symm)
  have b254 : p77 → p80 → False := fun h0 h1 => e69 (h0.trans h1.symm)
  have b255 : p78 → p81 → False := fun h0 h1 => e69 (h0.trans h1.symm)
  have b256 : p76 → p121 → False := fun h0 h1 => e70 (h0.trans h1.symm)
  have b257 : p77 → p122 → False := fun h0 h1 => e70 (h0.trans h1.symm)
  have b258 : p78 → p123 → False := fun h0 h1 => e70 (h0.trans h1.symm)
  have b259 : p79 → p82 → False := fun h0 h1 => e71 (h0.trans h1.symm)
  have b260 : p80 → p83 → False := fun h0 h1 => e71 (h0.trans h1.symm)
  have b261 : p81 → p84 → False := fun h0 h1 => e71 (h0.trans h1.symm)
  have b262 : p79 → p103 → False := fun h0 h1 => e72 (h0.trans h1.symm)
  have b263 : p80 → p104 → False := fun h0 h1 => e72 (h0.trans h1.symm)
  have b264 : p81 → p105 → False := fun h0 h1 => e72 (h0.trans h1.symm)
  have b265 : p82 → p121 → False := fun h0 h1 => e73 (h0.trans h1.symm)
  have b266 : p83 → p122 → False := fun h0 h1 => e73 (h0.trans h1.symm)
  have b267 : p84 → p123 → False := fun h0 h1 => e73 (h0.trans h1.symm)
  have b268 : p85 → p103 → False := fun h0 h1 => e74 (h0.trans h1.symm)
  have b269 : p86 → p104 → False := fun h0 h1 => e74 (h0.trans h1.symm)
  have b270 : p87 → p105 → False := fun h0 h1 => e74 (h0.trans h1.symm)
  have b271 : p85 → p106 → False := fun h0 h1 => e75 (h0.trans h1.symm)
  have b272 : p86 → p107 → False := fun h0 h1 => e75 (h0.trans h1.symm)
  have b273 : p87 → p108 → False := fun h0 h1 => e75 (h0.trans h1.symm)
  have b274 : p88 → p106 → False := fun h0 h1 => e76 (h0.trans h1.symm)
  have b275 : p89 → p107 → False := fun h0 h1 => e76 (h0.trans h1.symm)
  have b276 : p90 → p108 → False := fun h0 h1 => e76 (h0.trans h1.symm)
  have b277 : p91 → p106 → False := fun h0 h1 => e77 (h0.trans h1.symm)
  have b278 : p92 → p107 → False := fun h0 h1 => e77 (h0.trans h1.symm)
  have b279 : p93 → p108 → False := fun h0 h1 => e77 (h0.trans h1.symm)
  have b280 : p91 → p115 → False := fun h0 h1 => e78 (h0.trans h1.symm)
  have b281 : p92 → p116 → False := fun h0 h1 => e78 (h0.trans h1.symm)
  have b282 : p93 → p117 → False := fun h0 h1 => e78 (h0.trans h1.symm)
  have b283 : p91 → p127 → False := fun h0 h1 => e79 (h0.trans h1.symm)
  have b284 : p92 → p128 → False := fun h0 h1 => e79 (h0.trans h1.symm)
  have b285 : p93 → p129 → False := fun h0 h1 => e79 (h0.trans h1.symm)
  have b286 : p94 → p136 → False := fun h0 h1 => e80 (h0.trans h1.symm)
  have b287 : p95 → p137 → False := fun h0 h1 => e80 (h0.trans h1.symm)
  have b288 : p96 → p138 → False := fun h0 h1 => e80 (h0.trans h1.symm)
  have b289 : p106 → p130 → False := fun h0 h1 => e81 (h0.trans h1.symm)
  have b290 : p107 → p131 → False := fun h0 h1 => e81 (h0.trans h1.symm)
  have b291 : p108 → p132 → False := fun h0 h1 => e81 (h0.trans h1.symm)
  have b292 : p109 → p118 → False := fun h0 h1 => e82 (h0.trans h1.symm)
  have b293 : p110 → p119 → False := fun h0 h1 => e82 (h0.trans h1.symm)
  have b294 : p111 → p120 → False := fun h0 h1 => e82 (h0.trans h1.symm)
  have b295 : p109 → p133 → False := fun h0 h1 => e83 (h0.trans h1.symm)
  have b296 : p110 → p134 → False := fun h0 h1 => e83 (h0.trans h1.symm)
  have b297 : p111 → p135 → False := fun h0 h1 => e83 (h0.trans h1.symm)
  have b298 : p112 → p115 → False := fun h0 h1 => e84 (h0.trans h1.symm)
  have b299 : p113 → p116 → False := fun h0 h1 => e84 (h0.trans h1.symm)
  have b300 : p114 → p117 → False := fun h0 h1 => e84 (h0.trans h1.symm)
  have b301 : p112 → p127 → False := fun h0 h1 => e85 (h0.trans h1.symm)
  have b302 : p113 → p128 → False := fun h0 h1 => e85 (h0.trans h1.symm)
  have b303 : p114 → p129 → False := fun h0 h1 => e85 (h0.trans h1.symm)
  have b304 : p115 → p130 → False := fun h0 h1 => e86 (h0.trans h1.symm)
  have b305 : p116 → p131 → False := fun h0 h1 => e86 (h0.trans h1.symm)
  have b306 : p117 → p132 → False := fun h0 h1 => e86 (h0.trans h1.symm)
  have b307 : p121 → p136 → False := fun h0 h1 => e87 (h0.trans h1.symm)
  have b308 : p122 → p137 → False := fun h0 h1 => e87 (h0.trans h1.symm)
  have b309 : p123 → p138 → False := fun h0 h1 => e87 (h0.trans h1.symm)
  have b310 : p124 → p127 → False := fun h0 h1 => e88 (h0.trans h1.symm)
  have b311 : p125 → p128 → False := fun h0 h1 => e88 (h0.trans h1.symm)
  have b312 : p126 → p129 → False := fun h0 h1 => e88 (h0.trans h1.symm)
  have b313 : (¬ p121) → False := fun h => h rfl
  have b314 : (¬ p20) → False := fun h => h rfl
  have b315 : p7 → (¬ p22) → (¬ p95) → (¬ p33) → False := by
    intro t7 f22 f95 f33
    have f31 : ¬ p31 := fun h => b73 t7 h
    have f94 : ¬ p94 := fun h => b79 t7 h
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f23 : ¬ p23 := fun h => b122 h t32
    have f24 : ¬ p24 := fun h => b129 h t96
    exact b7 f22 f23 f24
  have b316 : p47 → (¬ p119) → (¬ p39) → (¬ p25) → False := by
    intro t47 f119 f39 f25
    have f26 : ¬ p26 := fun h => b134 h t47
    have f38 : ¬ p38 := fun h => b167 h t47
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t37 : p37 := Classical.byContradiction (fun h => b12 h f38 f39)
    have f120 : ¬ p120 := fun h => b141 t27 h
    have f118 : ¬ p118 := fun h => b169 t37 h
    exact b39 f118 f119 f120
  have b317 : p74 → (¬ p111) → (¬ p133) → (¬ p39) → (¬ p25) → (¬ p102) → False := by
    intro t74 f111 f133 f39 f25 f102
    have f29 : ¬ p29 := fun h => b146 h t74
    have f101 : ¬ p101 := fun h => b248 t74 h
    have f119 : ¬ p119 := fun h => b251 t74 h
    have f47 : ¬ p47 := fun h => b316 h f119 f39 f25
    have t100 : p100 := Classical.byContradiction (fun h => b33 h f101 f102)
    have f46 : ¬ p46 := fun h => b187 h t100
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    have f30 : ¬ p30 := fun h => b144 h t48
    have f135 : ¬ p135 := fun h => b192 t48 h
    have t28 : p28 := Classical.byContradiction (fun h => b9 h f29 f30)
    have t134 : p134 := Classical.byContradiction (fun h => b44 f133 h f135)
    have f109 : ¬ p109 := fun h => b148 t28 h
    have f110 : ¬ p110 := fun h => b296 h t134
    exact b36 f109 f110 f111
  have b318 : p119 → (¬ p30) → (¬ p111) → (¬ p39) → (¬ p25) → False := by
    intro t119 f30 f111 f39 f25
    have f26 : ¬ p26 := fun h => b140 h t119
    have f38 : ¬ p38 := fun h => b170 h t119
    have f110 : ¬ p110 := fun h => b293 h t119
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t37 : p37 := Classical.byContradiction (fun h => b12 h f38 f39)
    have t109 : p109 := Classical.byContradiction (fun h => b36 h f110 f111)
    have f48 : ¬ p48 := fun h => b135 t27 h
    have f28 : ¬ p28 := fun h => b148 h t109
    have f46 : ¬ p46 := fun h => b166 t37 h
    have t29 : p29 := Classical.byContradiction (fun h => b9 f28 h f30)
    have t47 : p47 := Classical.byContradiction (fun h => b15 f46 h f48)
    exact b143 t29 t47
  have b319 : p49 → (¬ p111) → (¬ p39) → (¬ p102) → False := by
    intro t49 f111 f39 f102
    have f25 : ¬ p25 := fun h => b136 h t49
    have f73 : ¬ p73 := fun h => b193 t49 h
    have f133 : ¬ p133 := fun h => b196 t49 h
    have f74 : ¬ p74 := fun h => b317 h f111 f133 f39 f25 f102
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f30 : ¬ p30 := fun h => b147 h t75
    have f120 : ¬ p120 := fun h => b252 t75 h
    have f119 : ¬ p119 := fun h => b318 h f30 f111 f39 f25
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f109 : ¬ p109 := fun h => b292 h t118
    have f47 : ¬ p47 := fun h => b316 h f119 f39 f25
    have t110 : p110 := Classical.byContradiction (fun h => b36 f109 h f111)
    have f29 : ¬ p29 := fun h => b149 h t110
    have f134 : ¬ p134 := fun h => b296 t110 h
    have t28 : p28 := Classical.byContradiction (fun h => b9 h f29 f30)
    have t135 : p135 := Classical.byContradiction (fun h => b44 f133 f134 h)
    have f46 : ¬ p46 := fun h => b142 t28 h
    have f48 : ¬ p48 := fun h => b192 h t135
    exact b15 f46 f47 f48
  have b320 : p47 → (¬ p74) → (¬ p102) → (¬ p28) → False := by
    intro t47 f74 f102 f28
    have f29 : ¬ p29 := fun h => b143 h t47
    have f101 : ¬ p101 := fun h => b188 t47 h
    have t30 : p30 := Classical.byContradiction (fun h => b9 f28 f29 h)
    have t100 : p100 := Classical.byContradiction (fun h => b33 h f101 f102)
    have f75 : ¬ p75 := fun h => b147 t30 h
    have f73 : ¬ p73 := fun h => b247 h t100
    exact b24 f73 f74 f75
  have b321 : p109 → (¬ p39) → (¬ p26) → (¬ p74) → (¬ p102) → (¬ p134) → False := by
    intro t109 f39 f26 f74 f102 f134
    have f28 : ¬ p28 := fun h => b148 h t109
    have f118 : ¬ p118 := fun h => b292 t109 h
    have f133 : ¬ p133 := fun h => b295 t109 h
    have f47 : ¬ p47 := fun h => b320 h f74 f102 f28
    have t135 : p135 := Classical.byContradiction (fun h => b44 f133 f134 h)
    have f48 : ¬ p48 := fun h => b192 h t135
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    have f25 : ¬ p25 := fun h => b133 h t46
    have f37 : ¬ p37 := fun h => b166 h t46
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have f120 : ¬ p120 := fun h => b141 t27 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    exact b39 f118 f119 f120
  have b322 : p28 → (¬ p26) → (¬ p119) → (¬ p39) → (¬ p74) → False := by
    intro t28 f26 f119 f39 f74
    have f46 : ¬ p46 := fun h => b142 t28 h
    have f73 : ¬ p73 := fun h => b145 t28 h
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f120 : ¬ p120 := fun h => b252 t75 h
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f47 : ¬ p47 := fun h => b316 h f119 f39 f25
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b323 : p4 → (¬ p8) → (¬ p65) → (¬ p106) → (¬ p92) → (¬ p116) → (¬ p112) → (¬ p127) → False := by
    intro t4 f8 f65 f106 f92 f116 f112 f127
    have f13 : ¬ p13 := fun h => b58 t4 h
    have f124 : ¬ p124 := fun h => b67 t4 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f125 : ¬ p125 := fun h => b119 t20 h
    have f61 : ¬ p61 := fun h => b223 h t121
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t126 : p126 := Classical.byContradiction (fun h => b41 f124 f125 h)
    have f63 : ¬ p63 := fun h => b228 h t126
    have f129 : ¬ p129 := fun h => b312 t126 h
    have t62 : p62 := Classical.byContradiction (fun h => b20 f61 h f63)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have f14 : ¬ p14 := fun h => b98 h t62
    have f113 : ¬ p113 := fun h => b302 h t128
    have t15 : p15 := Classical.byContradiction (fun h => b4 f13 f14 h)
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f51 : ¬ p51 := fun h => b96 t15 h
    have f102 : ¬ p102 := fun h => b102 t15 h
    have f111 : ¬ p111 := fun h => b105 t15 h
    have f138 : ¬ p138 := fun h => b108 t15 h
    have f117 : ¬ p117 := fun h => b300 t114 h
    have t115 : p115 := Classical.byContradiction (fun h => b38 h f116 f117)
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f91 : ¬ p91 := fun h => b280 h t115
    have f95 : ¬ p95 := fun h => b287 h t137
    have f130 : ¬ p130 := fun h => b304 t115 h
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f108 : ¬ p108 := fun h => b279 t93 h
    have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
    have f131 : ¬ p131 := fun h => b290 t107 h
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f33 : ¬ p33 := fun h => b156 h t132
    have f66 : ¬ p66 := fun h => b231 h t132
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f22 : ¬ p22 := fun h => b124 h t64
    have f7 : ¬ p7 := fun h => b315 h f22 f95 f33
    have t9 : p9 := Classical.byContradiction (fun h => b2 f7 f8 h)
    have f39 : ¬ p39 := fun h => b78 t9 h
    have f49 : ¬ p49 := fun h => b319 h f111 f39 f102
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f74 : ¬ p74 := fun h => b194 t50 h
    have f134 : ¬ p134 := fun h => b197 t50 h
    have f109 : ¬ p109 := fun h => b321 h f39 f26 f74 f102 f134
    have t110 : p110 := Classical.byContradiction (fun h => b36 f109 h f111)
    have f29 : ¬ p29 := fun h => b149 h t110
    have f119 : ¬ p119 := fun h => b293 t110 h
    have f28 : ¬ p28 := fun h => b322 h f26 f119 f39 f74
    have t30 : p30 := Classical.byContradiction (fun h => b9 f28 f29 h)
    have f48 : ¬ p48 := fun h => b144 t30 h
    have f75 : ¬ p75 := fun h => b147 t30 h
    have f47 : ¬ p47 := fun h => b320 h f74 f102 f28
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    have t73 : p73 := Classical.byContradiction (fun h => b24 h f74 f75)
    have f25 : ¬ p25 := fun h => b133 h t46
    have f118 : ¬ p118 := fun h => b250 t73 h
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t120 : p120 := Classical.byContradiction (fun h => b39 f118 f119 h)
    exact b141 t27 t120
  have b324 : p75 → (¬ p15) → (¬ p101) → (¬ p49) → False := by
    intro t75 f15 f101 f49
    have f51 : ¬ p51 := fun h => b195 h t75
    have f102 : ¬ p102 := fun h => b249 t75 h
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have t100 : p100 := Classical.byContradiction (fun h => b33 h f101 f102)
    have f14 : ¬ p14 := fun h => b95 h t50
    have f13 : ¬ p13 := fun h => b100 h t100
    exact b4 f13 f14 f15
  have b325 : (¬ p49) → (¬ p134) → (¬ p15) → (¬ p110) → (¬ p29) → (¬ p74) → (¬ p101) → False := by
    intro f49 f134 f15 f110 f29 f74 f101
    have f75 : ¬ p75 := fun h => b324 h f15 f101 f49
    have t73 : p73 := Classical.byContradiction (fun h => b24 h f74 f75)
    have f28 : ¬ p28 := fun h => b145 h t73
    have t30 : p30 := Classical.byContradiction (fun h => b9 f28 f29 h)
    have f111 : ¬ p111 := fun h => b150 t30 h
    have t109 : p109 := Classical.byContradiction (fun h => b36 h f110 f111)
    have f13 : ¬ p13 := fun h => b103 h t109
    have f133 : ¬ p133 := fun h => b295 t109 h
    have t14 : p14 := Classical.byContradiction (fun h => b4 f13 h f15)
    have t135 : p135 := Classical.byContradiction (fun h => b44 f133 f134 h)
    have f50 : ¬ p50 := fun h => b95 t14 h
    have f51 : ¬ p51 := fun h => b198 h t135
    exact b16 f49 f50 f51
  have b326 : p119 → p47 → (¬ p134) → (¬ p15) → (¬ p29) → (¬ p101) → False := by
    intro t119 t47 f134 f15 f29 f101
    have f74 : ¬ p74 := fun h => b251 h t119
    have f110 : ¬ p110 := fun h => b293 h t119
    have t49 : p49 := Classical.byContradiction (fun h => b325 h f134 f15 f110 f29 f74 f101)
    have f73 : ¬ p73 := fun h => b193 t49 h
    have f133 : ¬ p133 := fun h => b196 t49 h
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have t135 : p135 := Classical.byContradiction (fun h => b44 f133 f134 h)
    have f102 : ¬ p102 := fun h => b249 t75 h
    have f111 : ¬ p111 := fun h => b297 h t135
    have t28 : p28 := Classical.byContradiction (fun h => b320 t47 f74 f102 h)
    have t109 : p109 := Classical.byContradiction (fun h => b36 h f110 f111)
    exact b148 t28 t109
  have b327 : p49 → (¬ p109) → (¬ p134) → (¬ p15) → False := by
    intro t49 f109 f134 f15
    have f13 : ¬ p13 := fun h => b94 h t49
    have f133 : ¬ p133 := fun h => b196 t49 h
    have t14 : p14 := Classical.byContradiction (fun h => b4 f13 h f15)
    have t135 : p135 := Classical.byContradiction (fun h => b44 f133 f134 h)
    have f110 : ¬ p110 := fun h => b104 t14 h
    have f111 : ¬ p111 := fun h => b297 h t135
    exact b36 f109 f110 f111
  have b328 : p47 → (¬ p15) → (¬ p120) → False := by
    intro t47 f15 f120
    have f26 : ¬ p26 := fun h => b134 h t47
    have f29 : ¬ p29 := fun h => b143 h t47
    have f101 : ¬ p101 := fun h => b188 t47 h
    have f134 : ¬ p134 := fun h => b191 t47 h
    have f119 : ¬ p119 := fun h => b326 h t47 f134 f15 f29 f101
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have f109 : ¬ p109 := fun h => b292 h t118
    have f49 : ¬ p49 := fun h => b327 h f109 f134 f15
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have f51 : ¬ p51 := fun h => b138 t27 h
    have f75 : ¬ p75 := fun h => b324 h f15 f101 f49
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have t74 : p74 := Classical.byContradiction (fun h => b24 f73 h f75)
    exact b194 t50 t74
  have b329 : p75 → (¬ p133) → (¬ p110) → (¬ p15) → (¬ p100) → False := by
    intro t75 f133 f110 f15 f100
    have f51 : ¬ p51 := fun h => b195 h t75
    have f102 : ¬ p102 := fun h => b249 t75 h
    have t101 : p101 := Classical.byContradiction (fun h => b33 f100 h f102)
    have f14 : ¬ p14 := fun h => b101 h t101
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f134 : ¬ p134 := fun h => b197 t50 h
    have f135 : ¬ p135 := fun h => b297 t111 h
    exact b44 f133 f134 f135
  have b330 : p29 → (¬ p133) → (¬ p15) → (¬ p25) → (¬ p120) → (¬ p100) → False := by
    intro t29 f133 f15 f25 f120 f100
    have f74 : ¬ p74 := fun h => b146 t29 h
    have f110 : ¬ p110 := fun h => b149 t29 h
    have f75 : ¬ p75 := fun h => b329 h f133 f110 f15 f100
    have t73 : p73 := Classical.byContradiction (fun h => b24 h f74 f75)
    have f49 : ¬ p49 := fun h => b193 h t73
    have f118 : ¬ p118 := fun h => b250 t73 h
    have t119 : p119 := Classical.byContradiction (fun h => b39 f118 h f120)
    have f26 : ¬ p26 := fun h => b140 h t119
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have f51 : ¬ p51 := fun h => b138 t27 h
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f14 : ¬ p14 := fun h => b95 h t50
    have f134 : ¬ p134 := fun h => b197 t50 h
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have t135 : p135 := Classical.byContradiction (fun h => b44 f133 f134 h)
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f111 : ¬ p111 := fun h => b297 h t135
    exact b36 f109 f110 f111
  have b331 : p109 → (¬ p75) → (¬ p25) → (¬ p120) → (¬ p15) → False := by
    intro t109 f75 f25 f120 f15
    have f13 : ¬ p13 := fun h => b103 h t109
    have f118 : ¬ p118 := fun h => b292 t109 h
    have t14 : p14 := Classical.byContradiction (fun h => b4 f13 h f15)
    have t119 : p119 := Classical.byContradiction (fun h => b39 f118 h f120)
    have f50 : ¬ p50 := fun h => b95 t14 h
    have f26 : ¬ p26 := fun h => b140 h t119
    have f74 : ¬ p74 := fun h => b251 h t119
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t73 : p73 := Classical.byContradiction (fun h => b24 h f74 f75)
    have f51 : ¬ p51 := fun h => b138 t27 h
    have f49 : ¬ p49 := fun h => b193 h t73
    exact b16 f49 f50 f51
  have b332 : p39 → (¬ p15) → False := by
    intro t39 f15
    have f48 : ¬ p48 := fun h => b168 t39 h
    have f120 : ¬ p120 := fun h => b171 t39 h
    have f47 : ¬ p47 := fun h => b328 h f15 f120
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    have f25 : ¬ p25 := fun h => b133 h t46
    have f28 : ¬ p28 := fun h => b142 h t46
    have f100 : ¬ p100 := fun h => b187 t46 h
    have f133 : ¬ p133 := fun h => b190 t46 h
    have f29 : ¬ p29 := fun h => b330 h f133 f15 f25 f120 f100
    have t30 : p30 := Classical.byContradiction (fun h => b9 f28 f29 h)
    have f75 : ¬ p75 := fun h => b147 t30 h
    have f111 : ¬ p111 := fun h => b150 t30 h
    have f109 : ¬ p109 := fun h => b331 h f75 f25 f120 f15
    have t110 : p110 := Classical.byContradiction (fun h => b36 f109 h f111)
    have f119 : ¬ p119 := fun h => b293 t110 h
    have f134 : ¬ p134 := fun h => b296 t110 h
    have f49 : ¬ p49 := fun h => b327 h f109 f134 f15
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have t135 : p135 := Classical.byContradiction (fun h => b44 f133 f134 h)
    have f51 : ¬ p51 := fun h => b198 h t135
    have f73 : ¬ p73 := fun h => b250 h t118
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have t74 : p74 := Classical.byContradiction (fun h => b24 f73 h f75)
    exact b194 t50 t74
  have b333 : p74 → (¬ p134) → (¬ p47) → (¬ p100) → (¬ p49) → False := by
    intro t74 f134 f47 f100 f49
    have f50 : ¬ p50 := fun h => b194 h t74
    have f101 : ¬ p101 := fun h => b248 t74 h
    have t51 : p51 := Classical.byContradiction (fun h => b16 f49 f50 h)
    have t102 : p102 := Classical.byContradiction (fun h => b33 f100 f101 h)
    have f48 : ¬ p48 := fun h => b189 h t102
    have f135 : ¬ p135 := fun h => b198 t51 h
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    have t133 : p133 := Classical.byContradiction (fun h => b44 h f134 f135)
    exact b190 t46 t133
  have b334 : p118 → (¬ p119) → (¬ p39) → (¬ p49) → (¬ p29) → (¬ p134) → (¬ p100) → False := by
    intro t118 f119 f39 f49 f29 f134 f100
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have f47 : ¬ p47 := fun h => b316 h f119 f39 f25
    have f74 : ¬ p74 := fun h => b333 h f134 f47 f100 f49
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f30 : ¬ p30 := fun h => b147 h t75
    have f51 : ¬ p51 := fun h => b195 h t75
    have t28 : p28 := Classical.byContradiction (fun h => b9 h f29 f30)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    exact b322 t28 f26 f119 f39 f74
  have b335 : p31 → (¬ p106) → (¬ p132) → (¬ p89) → False := by
    intro t31 f106 f132 f89
    have f88 : ¬ p88 := fun h => b151 t31 h
    have f130 : ¬ p130 := fun h => b154 t31 h
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f108 : ¬ p108 := fun h => b276 t90 h
    have f107 : ¬ p107 := fun h => b290 h t131
    exact b35 f106 f107 f108
  have b336 : p110 → (¬ p30) → (¬ p26) → (¬ p39) → (¬ p74) → False := by
    intro t110 f30 f26 f39 f74
    have f29 : ¬ p29 := fun h => b149 h t110
    have f119 : ¬ p119 := fun h => b293 t110 h
    have f28 : ¬ p28 := fun h => b322 h f26 f119 f39 f74
    exact b9 f28 f29 f30
  have b337 : p9 → (¬ p55) → (¬ p65) → (¬ p132) → (¬ p31) → False := by
    intro t9 f55 f65 f132 f31
    have f33 : ¬ p33 := fun h => b75 t9 h
    have f96 : ¬ p96 := fun h => b81 t9 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f23 : ¬ p23 := fun h => b122 h t32
    have f131 : ¬ p131 := fun h => b155 t32 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f64 : ¬ p64 := fun h => b229 h t130
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f24 : ¬ p24 := fun h => b126 h t66
    have f57 : ¬ p57 := fun h => b210 h t66
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f97 : ¬ p97 := fun h => b130 t22 h
    have f98 : ¬ p98 := fun h => b215 t56 h
    have t95 : p95 := Classical.byContradiction (fun h => b31 f94 h f96)
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    have f71 : ¬ p71 := fun h => b239 h t95
    have f72 : ¬ p72 := fun h => b243 h t99
    exact b23 f70 f71 f72
  have b338 : p110 → (¬ p15) → p74 → (¬ p47) → (¬ p109) → False := by
    intro t110 f15 t74 f47 f109
    have f14 : ¬ p14 := fun h => b104 h t110
    have f134 : ¬ p134 := fun h => b296 t110 h
    have f49 : ¬ p49 := fun h => b327 h f109 f134 f15
    have t100 : p100 := Classical.byContradiction (fun h => b333 t74 f134 f47 h f49)
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    exact b100 t13 t100
  have b339 : p66 → (¬ p99) → (¬ p55) → (¬ p23) → False := by
    intro t66 f99 f55 f23
    have f24 : ¬ p24 := fun h => b126 h t66
    have f57 : ¬ p57 := fun h => b210 h t66
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f97 : ¬ p97 := fun h => b130 t22 h
    have f98 : ¬ p98 := fun h => b215 t56 h
    exact b32 f97 f98 f99
  have b340 : p95 → (¬ p31) → (¬ p132) → (¬ p65) → (¬ p55) → False := by
    intro t95 f31 f132 f65 f55
    have f23 : ¬ p23 := fun h => b128 h t95
    have f71 : ¬ p71 := fun h => b239 h t95
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f70 : ¬ p70 := fun h => b244 h t121
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have f99 : ¬ p99 := fun h => b243 t72 h
    have f66 : ¬ p66 := fun h => b339 h f99 f55 f23
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f22 : ¬ p22 := fun h => b124 h t64
    have f130 : ¬ p130 := fun h => b229 t64 h
    have t24 : p24 := Classical.byContradiction (fun h => b7 f22 f23 h)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f33 : ¬ p33 := fun h => b123 t24 h
    have f32 : ¬ p32 := fun h => b155 h t131
    exact b10 f31 f32 f33
  have b341 : p110 → (¬ p49) → (¬ p47) → (¬ p119) → (¬ p39) → (¬ p100) → False := by
    intro t110 f49 f47 f119 f39 f100
    have f29 : ¬ p29 := fun h => b149 h t110
    have f134 : ¬ p134 := fun h => b296 t110 h
    have f74 : ¬ p74 := fun h => b333 h f134 f47 f100 f49
    have f118 : ¬ p118 := fun h => b334 h f119 f39 f49 f29 f134 f100
    have t120 : p120 := Classical.byContradiction (fun h => b39 f118 f119 h)
    have f27 : ¬ p27 := fun h => b141 h t120
    have f75 : ¬ p75 := fun h => b252 h t120
    have t73 : p73 := Classical.byContradiction (fun h => b24 h f74 f75)
    have f28 : ¬ p28 := fun h => b145 h t73
    have t30 : p30 := Classical.byContradiction (fun h => b9 f28 f29 h)
    have f48 : ¬ p48 := fun h => b144 t30 h
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    have f25 : ¬ p25 := fun h => b133 h t46
    have f133 : ¬ p133 := fun h => b190 t46 h
    have t26 : p26 := Classical.byContradiction (fun h => b8 f25 h f27)
    have t135 : p135 := Classical.byContradiction (fun h => b44 f133 f134 h)
    have f50 : ¬ p50 := fun h => b137 t26 h
    have f51 : ¬ p51 := fun h => b198 h t135
    exact b16 f49 f50 f51
  have b342 : p74 → (¬ p47) → (¬ p100) → (¬ p30) → False := by
    intro t74 f47 f100 f30
    have f29 : ¬ p29 := fun h => b146 h t74
    have f101 : ¬ p101 := fun h => b248 t74 h
    have t28 : p28 := Classical.byContradiction (fun h => b9 h f29 f30)
    have t102 : p102 := Classical.byContradiction (fun h => b33 f100 f101 h)
    have f46 : ¬ p46 := fun h => b142 t28 h
    have f48 : ¬ p48 := fun h => b189 h t102
    exact b15 f46 f47 f48
  have b343 : p17 → (¬ p65) → (¬ p55) → (¬ p106) → (¬ p89) → (¬ p116) → (¬ p92) → (¬ p127) → (¬ p112) → False := by
    intro t17 f65 f55 f106 f89 f116 f92 f127 f112
    have f5 : ¬ p5 := fun h => b62 h t17
    have f8 : ¬ p8 := fun h => b71 h t17
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f4 : ¬ p4 := fun h => b323 h f8 f65 f106 f92 f116 f112 f127
    have t6 : p6 := Classical.byContradiction (fun h => b1 f4 f5 h)
    have f15 : ¬ p15 := fun h => b60 t6 h
    have f114 : ¬ p114 := fun h => b66 t6 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have f39 : ¬ p39 := fun h => b332 h f15
    have t113 : p113 := Classical.byContradiction (fun h => b37 f112 h f114)
    have f128 : ¬ p128 := fun h => b302 t113 h
    have t129 : p129 := Classical.byContradiction (fun h => b42 f127 f128 h)
    have f93 : ¬ p93 := fun h => b285 h t129
    have t91 : p91 := Classical.byContradiction (fun h => b30 h f92 f93)
    have f115 : ¬ p115 := fun h => b280 t91 h
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f132 : ¬ p132 := fun h => b306 t117 h
    have f31 : ¬ p31 := fun h => b335 h f106 f132 f89
    have f9 : ¬ p9 := fun h => b337 h f55 f65 f132 f31
    have f95 : ¬ p95 := fun h => b340 h f31 f132 f65 f55
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f37 : ¬ p37 := fun h => b76 t7 h
    have f94 : ¬ p94 := fun h => b79 t7 h
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have f138 : ¬ p138 := fun h => b288 t96 h
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f14 : ¬ p14 := fun h => b107 h t137
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f30 : ¬ p30 := fun h => b150 h t111
    have f120 : ¬ p120 := fun h => b294 t111 h
    have f74 : ¬ p74 := fun h => b342 h f47 f100 f30
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b344 : p113 → (¬ p127) → (¬ p6) → False := by
    intro t113 f127 f6
    have f5 : ¬ p5 := fun h => b65 h t113
    have f128 : ¬ p128 := fun h => b302 t113 h
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have t4 : p4 := Classical.byContradiction (fun h => b1 h f5 f6)
    have t129 : p129 := Classical.byContradiction (fun h => b42 f127 f128 h)
    have f124 : ¬ p124 := fun h => b67 t4 h
    have f125 : ¬ p125 := fun h => b119 t20 h
    have f126 : ¬ p126 := fun h => b312 h t129
    exact b41 f124 f125 f126
  have b345 : p43 → (¬ p65) → (¬ p106) → (¬ p92) → (¬ p116) → (¬ p127) → (¬ p89) → (¬ p55) → False := by
    intro t43 f65 f106 f92 f116 f127 f89 f55
    have f16 : ¬ p16 := fun h => b109 h t43
    have f112 : ¬ p112 := fun h => b184 t43 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f17 : ¬ p17 := fun h => b343 h f65 f55 f106 f89 f116 f92 f127 f112
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have f6 : ¬ p6 := fun h => b63 h t18
    have f9 : ¬ p9 := fun h => b72 h t18
    have f90 : ¬ p90 := fun h => b114 t18 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have f113 : ¬ p113 := fun h => b344 h f127 f6
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f31 : ¬ p31 := fun h => b151 h t88
    have f117 : ¬ p117 := fun h => b300 t114 h
    have t115 : p115 := Classical.byContradiction (fun h => b38 h f116 f117)
    have f91 : ¬ p91 := fun h => b280 h t115
    have f130 : ¬ p130 := fun h => b304 t115 h
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f108 : ¬ p108 := fun h => b279 t93 h
    have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
    have f131 : ¬ p131 := fun h => b290 t107 h
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f33 : ¬ p33 := fun h => b156 h t132
    have f66 : ¬ p66 := fun h => b231 h t132
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f22 : ¬ p22 := fun h => b124 h t64
    have f4 : ¬ p4 := fun h => b323 h f8 f65 f106 f92 f116 f112 f127
    have t5 : p5 := Classical.byContradiction (fun h => b1 f4 h f6)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f14 : ¬ p14 := fun h => b59 t5 h
    have f37 : ¬ p37 := fun h => b76 t7 h
    have t95 : p95 := Classical.byContradiction (fun h => b315 t7 f22 h f33)
    have f137 : ¬ p137 := fun h => b287 t95 h
    have t138 : p138 := Classical.byContradiction (fun h => b45 f136 f137 h)
    have f15 : ¬ p15 := fun h => b108 h t138
    have f39 : ¬ p39 := fun h => b332 h f15
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f30 : ¬ p30 := fun h => b150 h t111
    have f120 : ¬ p120 := fun h => b294 t111 h
    have f74 : ¬ p74 := fun h => b342 h f47 f100 f30
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b346 : p17 → (¬ p95) → (¬ p9) → (¬ p65) → (¬ p55) → (¬ p106) → (¬ p89) → (¬ p116) → (¬ p92) → (¬ p127) → False := by
    intro t17 f95 f9 f65 f55 f106 f89 f116 f92 f127
    have f5 : ¬ p5 := fun h => b62 h t17
    have f8 : ¬ p8 := fun h => b71 h t17
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t112 : p112 := Classical.byContradiction (fun h => b343 t17 f65 f55 f106 f89 f116 f92 f127 h)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f4 : ¬ p4 := fun h => b64 h t112
    have f37 : ¬ p37 := fun h => b76 t7 h
    have f94 : ¬ p94 := fun h => b79 t7 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t6 : p6 := Classical.byContradiction (fun h => b1 f4 f5 h)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f15 : ¬ p15 := fun h => b60 t6 h
    have f138 : ¬ p138 := fun h => b288 t96 h
    have f39 : ¬ p39 := fun h => b332 h f15
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f14 : ¬ p14 := fun h => b107 h t137
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f30 : ¬ p30 := fun h => b150 h t111
    have f120 : ¬ p120 := fun h => b294 t111 h
    have f74 : ¬ p74 := fun h => b342 h f47 f100 f30
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b347 : (¬ p132) → (¬ p89) → (¬ p18) → (¬ p65) → (¬ p55) → (¬ p106) → (¬ p116) → (¬ p92) → (¬ p127) → False := by
    intro f132 f89 f18 f65 f55 f106 f116 f92 f127
    have f31 : ¬ p31 := fun h => b335 h f106 f132 f89
    have f9 : ¬ p9 := fun h => b337 h f55 f65 f132 f31
    have f95 : ¬ p95 := fun h => b340 h f31 f132 f65 f55
    have f17 : ¬ p17 := fun h => b346 h f95 f9 f65 f55 f106 f89 f116 f92 f127
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have f7 : ¬ p7 := fun h => b70 h t16
    have f88 : ¬ p88 := fun h => b112 t16 h
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f32 : ¬ p32 := fun h => b74 t8 h
    have f33 : ¬ p33 := fun h => b153 h t90
    exact b10 f31 f32 f33
  have b348 : p35 → (¬ p127) → (¬ p92) → (¬ p89) → (¬ p55) → (¬ p106) → (¬ p44) → False := by
    intro t35 f127 f92 f89 f55 f106 f44
    have f65 : ¬ p65 := fun h => b161 t35 h
    have f116 : ¬ p116 := fun h => b164 t35 h
    have f43 : ¬ p43 := fun h => b345 h f65 f106 f92 f116 f127 f89 f55
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    have f18 : ¬ p18 := fun h => b111 h t45
    have f114 : ¬ p114 := fun h => b186 t45 h
    have t132 : p132 := Classical.byContradiction (fun h => b347 h f89 f18 f65 f55 f106 f116 f92 f127)
    have f117 : ¬ p117 := fun h => b306 h t132
    have t115 : p115 := Classical.byContradiction (fun h => b38 h f116 f117)
    have f91 : ¬ p91 := fun h => b280 h t115
    have f112 : ¬ p112 := fun h => b298 h t115
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have t113 : p113 := Classical.byContradiction (fun h => b37 f112 h f114)
    have f129 : ¬ p129 := fun h => b285 t93 h
    have f128 : ¬ p128 := fun h => b302 t113 h
    exact b42 f127 f128 f129
  have b350 : p113 → (¬ p92) → (¬ p127) → (¬ p117) → False := by
    intro t113 f92 f127 f117
    have f116 : ¬ p116 := fun h => b299 t113 h
    have f128 : ¬ p128 := fun h => b302 t113 h
    have t115 : p115 := Classical.byContradiction (fun h => b38 h f116 f117)
    have t129 : p129 := Classical.byContradiction (fun h => b42 f127 f128 h)
    have f91 : ¬ p91 := fun h => b280 h t115
    have f93 : ¬ p93 := fun h => b285 h t129
    exact b30 f91 f92 f93
  have b351 : p31 → (¬ p6) → (¬ p16) → (¬ p89) → False := by
    intro t31 f6 f16 f89
    have f7 : ¬ p7 := fun h => b73 h t31
    have f88 : ¬ p88 := fun h => b151 t31 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f18 : ¬ p18 := fun h => b114 h t90
    have f125 : ¬ p125 := fun h => b119 t20 h
    have f61 : ¬ p61 := fun h => b223 h t121
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have f5 : ¬ p5 := fun h => b62 h t17
    have f8 : ¬ p8 := fun h => b71 h t17
    have t4 : p4 := Classical.byContradiction (fun h => b1 h f5 f6)
    have t9 : p9 := Classical.byContradiction (fun h => b2 f7 f8 h)
    have f13 : ¬ p13 := fun h => b58 t4 h
    have f124 : ¬ p124 := fun h => b67 t4 h
    have f39 : ¬ p39 := fun h => b78 t9 h
    have t126 : p126 := Classical.byContradiction (fun h => b41 f124 f125 h)
    have f63 : ¬ p63 := fun h => b228 h t126
    have t62 : p62 := Classical.byContradiction (fun h => b20 f61 h f63)
    have f14 : ¬ p14 := fun h => b98 h t62
    have t15 : p15 := Classical.byContradiction (fun h => b4 f13 f14 h)
    have f51 : ¬ p51 := fun h => b96 t15 h
    have f102 : ¬ p102 := fun h => b102 t15 h
    have f111 : ¬ p111 := fun h => b105 t15 h
    have f49 : ¬ p49 := fun h => b319 h f111 f39 f102
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f74 : ¬ p74 := fun h => b194 t50 h
    have f134 : ¬ p134 := fun h => b197 t50 h
    have f109 : ¬ p109 := fun h => b321 h f39 f26 f74 f102 f134
    have t110 : p110 := Classical.byContradiction (fun h => b36 f109 h f111)
    have f119 : ¬ p119 := fun h => b293 t110 h
    have f28 : ¬ p28 := fun h => b322 h f26 f119 f39 f74
    have t30 : p30 := Classical.byContradiction (fun h => b336 t110 h f26 f39 f74)
    have f48 : ¬ p48 := fun h => b144 t30 h
    have f47 : ¬ p47 := fun h => b320 h f74 f102 f28
    have t100 : p100 := Classical.byContradiction (fun h => b341 t110 f49 f47 f119 f39 h)
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    exact b187 t46 t100
  have b352 : p65 → (¬ p98) → (¬ p55) → (¬ p24) → False := by
    intro t65 f98 f55 f24
    have f23 : ¬ p23 := fun h => b125 h t65
    have f56 : ¬ p56 := fun h => b209 h t65
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t57 : p57 := Classical.byContradiction (fun h => b18 f55 f56 h)
    have f97 : ¬ p97 := fun h => b130 t22 h
    have f99 : ¬ p99 := fun h => b216 t57 h
    exact b32 f97 f98 f99
  have b353 : (¬ p65) → (¬ p132) → p43 → (¬ p106) → (¬ p92) → (¬ p127) → (¬ p89) → (¬ p55) → (¬ p66) → False := by
    intro f65 f132 t43 f106 f92 f127 f89 f55 f66
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f130 : ¬ p130 := fun h => b229 t64 h
    have t116 : p116 := Classical.byContradiction (fun h => b345 t43 f65 f106 f92 h f127 f89 f55)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    exact b305 t116 t131
  have b354 : p74 → (¬ p109) → (¬ p47) → (¬ p100) → (¬ p15) → False := by
    intro t74 f109 f47 f100 f15
    have f110 : ¬ p110 := fun h => b338 h f15 t74 f47 f109
    have t30 : p30 := Classical.byContradiction (fun h => b342 t74 f47 f100 h)
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    exact b150 t30 t111
  have b356 : p14 → (¬ p6) → False := by
    intro t14 f6
    have f5 : ¬ p5 := fun h => b59 h t14
    have f62 : ¬ p62 := fun h => b98 t14 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have t4 : p4 := Classical.byContradiction (fun h => b1 h f5 f6)
    have f124 : ¬ p124 := fun h => b67 t4 h
    have f125 : ¬ p125 := fun h => b119 t20 h
    have f61 : ¬ p61 := fun h => b223 h t121
    have t63 : p63 := Classical.byContradiction (fun h => b20 f61 f62 h)
    have t126 : p126 := Classical.byContradiction (fun h => b41 f124 f125 h)
    exact b228 t63 t126
  have b357 : p96 → p65 → (¬ p55) → False := by
    intro t96 t65 f55
    have f24 : ¬ p24 := fun h => b129 h t96
    have f72 : ¬ p72 := fun h => b240 h t96
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t98 : p98 := Classical.byContradiction (fun h => b352 t65 h f55 f24)
    have f71 : ¬ p71 := fun h => b242 h t98
    have f70 : ¬ p70 := fun h => b244 h t121
    exact b23 f70 f71 f72
  have b358 : p65 → (¬ p31) → (¬ p9) → (¬ p95) → (¬ p55) → False := by
    intro t65 f31 f9 f95 f55
    have f23 : ¬ p23 := fun h => b125 h t65
    have f96 : ¬ p96 := fun h => b357 h t65 f55
    have t94 : p94 := Classical.byContradiction (fun h => b31 h f95 f96)
    have f7 : ¬ p7 := fun h => b79 h t94
    have f22 : ¬ p22 := fun h => b127 h t94
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have t24 : p24 := Classical.byContradiction (fun h => b7 f22 f23 h)
    have f32 : ¬ p32 := fun h => b74 t8 h
    have f33 : ¬ p33 := fun h => b123 t24 h
    exact b10 f31 f32 f33
  have b359 : (¬ p9) → (¬ p31) → (¬ p95) → p43 → (¬ p106) → (¬ p92) → (¬ p127) → (¬ p89) → (¬ p55) → (¬ p66) → False := by
    intro f9 f31 f95 t43 f106 f92 f127 f89 f55 f66
    have f65 : ¬ p65 := fun h => b358 h f31 f9 f95 f55
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f22 : ¬ p22 := fun h => b124 h t64
    have t132 : p132 := Classical.byContradiction (fun h => b353 f65 h t43 f106 f92 f127 f89 f55 f66)
    have f33 : ¬ p33 := fun h => b156 h t132
    have f7 : ¬ p7 := fun h => b315 h f22 f95 f33
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    exact b74 t8 t32
  have b360 : p15 → (¬ p31) → p43 → (¬ p106) → (¬ p92) → (¬ p127) → (¬ p89) → (¬ p55) → (¬ p66) → False := by
    intro t15 f31 t43 f106 f92 f127 f89 f55 f66
    have f51 : ¬ p51 := fun h => b96 t15 h
    have f102 : ¬ p102 := fun h => b102 t15 h
    have f111 : ¬ p111 := fun h => b105 t15 h
    have f138 : ¬ p138 := fun h => b108 t15 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f95 : ¬ p95 := fun h => b287 h t137
    have t9 : p9 := Classical.byContradiction (fun h => b359 h f31 f95 t43 f106 f92 f127 f89 f55 f66)
    have f39 : ¬ p39 := fun h => b78 t9 h
    have f49 : ¬ p49 := fun h => b319 h f111 f39 f102
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f74 : ¬ p74 := fun h => b194 t50 h
    have f134 : ¬ p134 := fun h => b197 t50 h
    have f109 : ¬ p109 := fun h => b321 h f39 f26 f74 f102 f134
    have t110 : p110 := Classical.byContradiction (fun h => b36 f109 h f111)
    have f119 : ¬ p119 := fun h => b293 t110 h
    have f28 : ¬ p28 := fun h => b322 h f26 f119 f39 f74
    have t30 : p30 := Classical.byContradiction (fun h => b336 t110 h f26 f39 f74)
    have f48 : ¬ p48 := fun h => b144 t30 h
    have f47 : ¬ p47 := fun h => b320 h f74 f102 f28
    have t100 : p100 := Classical.byContradiction (fun h => b341 t110 f49 f47 f119 f39 h)
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    exact b187 t46 t100
  have b361 : p10 → (¬ p106) → (¬ p92) → (¬ p127) → (¬ p89) → (¬ p44) → False := by
    intro t10 f106 f92 f127 f89 f44
    have f34 : ¬ p34 := fun h => b82 t10 h
    have f55 : ¬ p55 := fun h => b85 t10 h
    have f35 : ¬ p35 := fun h => b348 h f127 f92 f89 f55 f106 f44
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have f45 : ¬ p45 := fun h => b159 t36 h
    have f66 : ¬ p66 := fun h => b162 t36 h
    have f117 : ¬ p117 := fun h => b165 t36 h
    have f113 : ¬ p113 := fun h => b350 h f92 f127 f117
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f16 : ¬ p16 := fun h => b109 h t43
    have f112 : ¬ p112 := fun h => b184 t43 h
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f31 : ¬ p31 := fun h => b351 h f6 f16 f89
    have f14 : ¬ p14 := fun h => b356 h f6
    have f15 : ¬ p15 := fun h => b360 h f31 t43 f106 f92 f127 f89 f55 f66
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have f4 : ¬ p4 := fun h => b58 h t13
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f39 : ¬ p39 := fun h => b332 h f15
    have t5 : p5 := Classical.byContradiction (fun h => b1 f4 h f6)
    have f17 : ¬ p17 := fun h => b62 t5 h
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have f9 : ¬ p9 := fun h => b72 h t18
    have t95 : p95 := Classical.byContradiction (fun h => b359 f9 f31 h t43 f106 f92 f127 f89 f55 f66)
    have f8 : ¬ p8 := fun h => b80 h t95
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f37 : ¬ p37 := fun h => b76 t7 h
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have f74 : ¬ p74 := fun h => b354 h f109 f47 f100 f15
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f120 : ¬ p120 := fun h => b294 t111 h
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b362 : p16 → (¬ p31) → (¬ p89) → (¬ p9) → False := by
    intro t16 f31 f89 f9
    have f7 : ¬ p7 := fun h => b70 h t16
    have f88 : ¬ p88 := fun h => b112 t16 h
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f32 : ¬ p32 := fun h => b74 t8 h
    have f33 : ¬ p33 := fun h => b153 h t90
    exact b10 f31 f32 f33
  have b363 : p65 → (¬ p89) → (¬ p113) → (¬ p95) → (¬ p44) → (¬ p36) → (¬ p24) → False := by
    intro t65 f89 f113 f95 f44 f36 f24
    have f23 : ¬ p23 := fun h => b125 h t65
    have f35 : ¬ p35 := fun h => b161 h t65
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f31 : ¬ p31 := fun h => b121 t22 h
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f43 : ¬ p43 := fun h => b157 t34 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f9 : ¬ p9 := fun h => b81 h t96
    have f18 : ¬ p18 := fun h => b111 h t45
    have f114 : ¬ p114 := fun h => b186 t45 h
    have f138 : ¬ p138 := fun h => b288 t96 h
    have f16 : ¬ p16 := fun h => b362 h f31 f89 f9
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have t112 : p112 := Classical.byContradiction (fun h => b37 h f113 f114)
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f5 : ¬ p5 := fun h => b62 h t17
    have f4 : ¬ p4 := fun h => b64 h t112
    have f8 : ¬ p8 := fun h => b71 h t17
    have f14 : ¬ p14 := fun h => b107 h t137
    have t6 : p6 := Classical.byContradiction (fun h => b1 f4 f5 h)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f15 : ¬ p15 := fun h => b60 t6 h
    have f37 : ¬ p37 := fun h => b76 t7 h
    have f39 : ¬ p39 := fun h => b332 h f15
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have f74 : ¬ p74 := fun h => b354 h f109 f47 f100 f15
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f120 : ¬ p120 := fun h => b294 t111 h
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b364 : p115 → (¬ p106) → (¬ p132) → (¬ p92) → False := by
    intro t115 f106 f132 f92
    have f91 : ¬ p91 := fun h => b280 h t115
    have f130 : ¬ p130 := fun h => b304 t115 h
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f108 : ¬ p108 := fun h => b279 t93 h
    have f107 : ¬ p107 := fun h => b290 h t131
    exact b35 f106 f107 f108
  have b365 : p114 → (¬ p36) → (¬ p115) → (¬ p44) → False := by
    intro t114 f36 f115 f44
    have f45 : ¬ p45 := fun h => b186 h t114
    have f117 : ¬ p117 := fun h => b300 t114 h
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f34 : ¬ p34 := fun h => b157 h t43
    have f35 : ¬ p35 := fun h => b164 h t116
    exact b11 f34 f35 f36
  have b366 : (¬ p9) → (¬ p95) → (¬ p4) → (¬ p18) → (¬ p31) → (¬ p89) → False := by
    intro f9 f95 f4 f18 f31 f89
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f16 : ¬ p16 := fun h => b362 h f31 f89 f9
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have f5 : ¬ p5 := fun h => b62 h t17
    have f8 : ¬ p8 := fun h => b71 h t17
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t6 : p6 := Classical.byContradiction (fun h => b1 f4 f5 h)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f15 : ¬ p15 := fun h => b60 t6 h
    have f37 : ¬ p37 := fun h => b76 t7 h
    have f94 : ¬ p94 := fun h => b79 t7 h
    have f39 : ¬ p39 := fun h => b332 h f15
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have f138 : ¬ p138 := fun h => b288 t96 h
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f14 : ¬ p14 := fun h => b107 h t137
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have f74 : ¬ p74 := fun h => b354 h f109 f47 f100 f15
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f120 : ¬ p120 := fun h => b294 t111 h
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b367 : p55 → (¬ p89) → (¬ p44) → (¬ p113) → (¬ p36) → (¬ p106) → (¬ p92) → (¬ p68) → False := by
    intro t55 f89 f44 f113 f36 f106 f92 f68
    have f64 : ¬ p64 := fun h => b208 t55 h
    have f67 : ¬ p67 := fun h => b211 t55 h
    have f97 : ¬ p97 := fun h => b214 t55 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t69 : p69 := Classical.byContradiction (fun h => b22 f67 f68 h)
    have f54 : ¬ p54 := fun h => b201 h t69
    have f52 : ¬ p52 := fun h => b205 h t121
    have f70 : ¬ p70 := fun h => b244 h t121
    have t53 : p53 := Classical.byContradiction (fun h => b17 f52 h f54)
    have f98 : ¬ p98 := fun h => b203 t53 h
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    have f24 : ¬ p24 := fun h => b132 h t99
    have f72 : ¬ p72 := fun h => b243 h t99
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f95 : ¬ p95 := fun h => b239 t71 h
    have f65 : ¬ p65 := fun h => b363 h f89 f113 f95 f44 f36 f24
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f132 : ¬ p132 := fun h => b231 t66 h
    have f31 : ¬ p31 := fun h => b335 h f106 f132 f89
    have f115 : ¬ p115 := fun h => b364 h f106 f132 f92
    have f114 : ¬ p114 := fun h => b365 h f36 f115 f44
    have t112 : p112 := Classical.byContradiction (fun h => b37 h f113 f114)
    have f4 : ¬ p4 := fun h => b64 h t112
    have f43 : ¬ p43 := fun h => b184 h t112
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    have f18 : ¬ p18 := fun h => b111 h t45
    have t9 : p9 := Classical.byContradiction (fun h => b366 h f95 f4 f18 f31 f89)
    have f33 : ¬ p33 := fun h => b75 t9 h
    have f96 : ¬ p96 := fun h => b81 t9 h
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have t94 : p94 := Classical.byContradiction (fun h => b31 h f95 f96)
    have f23 : ¬ p23 := fun h => b122 h t32
    have f22 : ¬ p22 := fun h => b127 h t94
    exact b7 f22 f23 f24
  have b368 : (¬ p113) → (¬ p89) → (¬ p106) → (¬ p44) → (¬ p36) → (¬ p127) → (¬ p92) → (¬ p57) → (¬ p68) → False := by
    intro f113 f89 f106 f44 f36 f127 f92 f57 f68
    have f55 : ¬ p55 := fun h => b367 h f89 f44 f113 f36 f106 f92 f68
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f65 : ¬ p65 := fun h => b209 t56 h
    have f35 : ¬ p35 := fun h => b348 h f127 f92 f89 f55 f106 f44
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f43 : ¬ p43 := fun h => b157 t34 h
    have f64 : ¬ p64 := fun h => b160 t34 h
    have f115 : ¬ p115 := fun h => b163 t34 h
    have f114 : ¬ p114 := fun h => b365 h f36 f115 f44
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have t112 : p112 := Classical.byContradiction (fun h => b37 h f113 f114)
    have f4 : ¬ p4 := fun h => b64 h t112
    have f18 : ¬ p18 := fun h => b111 h t45
    have f132 : ¬ p132 := fun h => b231 t66 h
    have f31 : ¬ p31 := fun h => b335 h f106 f132 f89
    have f9 : ¬ p9 := fun h => b337 h f55 f65 f132 f31
    have f95 : ¬ p95 := fun h => b340 h f31 f132 f65 f55
    exact b366 f9 f95 f4 f18 f31 f89
  have b369 : p99 → (¬ p96) → (¬ p23) → False := by
    intro t99 f96 f23
    have f24 : ¬ p24 := fun h => b132 h t99
    have f72 : ¬ p72 := fun h => b243 h t99
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have t95 : p95 := Classical.byContradiction (fun h => b31 f94 h f96)
    exact b239 t71 t95
  have b370 : p55 → (¬ p99) → (¬ p68) → False := by
    intro t55 f99 f68
    have f67 : ¬ p67 := fun h => b211 t55 h
    have f97 : ¬ p97 := fun h => b214 t55 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t69 : p69 := Classical.byContradiction (fun h => b22 f67 f68 h)
    have t98 : p98 := Classical.byContradiction (fun h => b32 f97 h f99)
    have f54 : ¬ p54 := fun h => b201 h t69
    have f53 : ¬ p53 := fun h => b203 h t98
    have f52 : ¬ p52 := fun h => b205 h t121
    exact b17 f52 f53 f54
  have b371 : p9 → (¬ p132) → (¬ p31) → (¬ p57) → (¬ p68) → (¬ p96) → False := by
    intro t9 f132 f31 f57 f68 f96
    have f33 : ¬ p33 := fun h => b75 t9 h
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f23 : ¬ p23 := fun h => b122 h t32
    have f99 : ¬ p99 := fun h => b369 h f96 f23
    have f55 : ¬ p55 := fun h => b370 h f99 f68
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f65 : ¬ p65 := fun h => b209 t56 h
    exact b337 t9 f55 f65 f132 f31
  have b372 : (¬ p96) → (¬ p31) → (¬ p132) → (¬ p57) → (¬ p68) → (¬ p4) → (¬ p18) → (¬ p89) → False := by
    intro f96 f31 f132 f57 f68 f4 f18 f89
    have f9 : ¬ p9 := fun h => b371 h f132 f31 f57 f68 f96
    have t95 : p95 := Classical.byContradiction (fun h => b366 f9 h f4 f18 f31 f89)
    have f23 : ¬ p23 := fun h => b128 h t95
    have f99 : ¬ p99 := fun h => b369 h f96 f23
    have f55 : ¬ p55 := fun h => b370 h f99 f68
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f65 : ¬ p65 := fun h => b209 t56 h
    exact b340 t95 f31 f132 f65 f55
  have b373 : p59 → (¬ p106) → (¬ p92) → (¬ p127) → (¬ p103) → False := by
    intro t59 f106 f92 f127 f103
    have f11 : ¬ p11 := fun h => b89 h t59
    have f44 : ¬ p44 := fun h => b182 h t59
    have f89 : ¬ p89 := fun h => b221 t59 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f10 : ¬ p10 := fun h => b361 h f106 f92 f127 f89 f44
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have f57 : ¬ p57 := fun h => b87 t12 h
    have f105 : ¬ p105 := fun h => b93 t12 h
    have f125 : ¬ p125 := fun h => b119 t20 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have t104 : p104 := Classical.byContradiction (fun h => b34 f103 h f105)
    have f68 : ¬ p68 := fun h => b236 h t104
    have t113 : p113 := Classical.byContradiction (fun h => b368 h f89 f106 f44 f36 f127 f92 f57 f68)
    have t6 : p6 := Classical.byContradiction (fun h => b344 t113 f127 h)
    have t117 : p117 := Classical.byContradiction (fun h => b350 t113 f92 f127 h)
    have f18 : ¬ p18 := fun h => b63 t6 h
    have f126 : ¬ p126 := fun h => b69 t6 h
    have f132 : ¬ p132 := fun h => b306 t117 h
    have f31 : ¬ p31 := fun h => b335 h f106 f132 f89
    have t124 : p124 := Classical.byContradiction (fun h => b41 h f125 f126)
    have f4 : ¬ p4 := fun h => b67 h t124
    have t96 : p96 := Classical.byContradiction (fun h => b372 h f31 f132 f57 f68 f4 f18 f89)
    have f9 : ¬ p9 := fun h => b81 h t96
    have f72 : ¬ p72 := fun h => b240 h t96
    have t95 : p95 := Classical.byContradiction (fun h => b366 f9 h f4 f18 f31 f89)
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    exact b239 t71 t95
  have b374 : p34 → (¬ p103) → (¬ p22) → (¬ p65) → (¬ p12) → False := by
    intro t34 f103 f22 f65 f12
    have f10 : ¬ p10 := fun h => b82 h t34
    have f64 : ¬ p64 := fun h => b160 t34 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f56 : ¬ p56 := fun h => b86 t11 h
    have f104 : ¬ p104 := fun h => b92 t11 h
    have f24 : ¬ p24 := fun h => b126 h t66
    have f52 : ¬ p52 := fun h => b205 h t121
    have f57 : ¬ p57 := fun h => b210 h t66
    have t23 : p23 := Classical.byContradiction (fun h => b7 f22 h f24)
    have t55 : p55 := Classical.byContradiction (fun h => b18 h f56 f57)
    have t105 : p105 := Classical.byContradiction (fun h => b34 f103 f104 h)
    have f98 : ¬ p98 := fun h => b131 t23 h
    have f67 : ¬ p67 := fun h => b211 t55 h
    have f97 : ¬ p97 := fun h => b214 t55 h
    have f69 : ¬ p69 := fun h => b237 h t105
    have t68 : p68 := Classical.byContradiction (fun h => b22 f67 h f69)
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    have f53 : ¬ p53 := fun h => b200 h t68
    have f54 : ¬ p54 := fun h => b204 h t99
    exact b17 f52 f53 f54
  have b375 : p31 → (¬ p127) → (¬ p17) → (¬ p45) → (¬ p103) → (¬ p12) → (¬ p115) → (¬ p132) → False := by
    intro t31 f127 f17 f45 f103 f12 f115 f132
    have f22 : ¬ p22 := fun h => b121 h t31
    have f130 : ¬ p130 := fun h => b154 t31 h
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f65 : ¬ p65 := fun h => b230 h t131
    have f116 : ¬ p116 := fun h => b305 h t131
    have f34 : ¬ p34 := fun h => b374 h f103 f22 f65 f12
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f36 : ¬ p36 := fun h => b165 h t117
    have f114 : ¬ p114 := fun h => b300 h t117
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f44 : ¬ p44 := fun h => b158 t35 h
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f16 : ¬ p16 := fun h => b109 h t43
    have f112 : ¬ p112 := fun h => b184 t43 h
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have t113 : p113 := Classical.byContradiction (fun h => b37 f112 h f114)
    have f6 : ¬ p6 := fun h => b63 h t18
    exact b344 t113 f127 f6
  have b376 : p55 → (¬ p103) → (¬ p68) → (¬ p12) → False := by
    intro t55 f103 f68 f12
    have f10 : ¬ p10 := fun h => b85 h t55
    have f67 : ¬ p67 := fun h => b211 t55 h
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t69 : p69 := Classical.byContradiction (fun h => b22 f67 f68 h)
    have f104 : ¬ p104 := fun h => b92 t11 h
    have f105 : ¬ p105 := fun h => b237 t69 h
    exact b34 f103 f104 f105
  have b377 : p22 → (¬ p113) → (¬ p45) → (¬ p115) → (¬ p12) → (¬ p103) → (¬ p98) → False := by
    intro t22 f113 f45 f115 f12 f103 f98
    have f64 : ¬ p64 := fun h => b124 t22 h
    have f97 : ¬ p97 := fun h => b130 t22 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    have f54 : ¬ p54 := fun h => b204 h t99
    have f52 : ¬ p52 := fun h => b205 h t121
    have f57 : ¬ p57 := fun h => b216 h t99
    have t53 : p53 := Classical.byContradiction (fun h => b17 f52 h f54)
    have f68 : ¬ p68 := fun h => b200 t53 h
    have f55 : ¬ p55 := fun h => b376 h f103 f68 f12
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f11 : ¬ p11 := fun h => b86 h t56
    have f65 : ¬ p65 := fun h => b209 t56 h
    have t10 : p10 := Classical.byContradiction (fun h => b3 h f11 f12)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f34 : ¬ p34 := fun h => b82 t10 h
    have f36 : ¬ p36 := fun h => b162 h t66
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f44 : ¬ p44 := fun h => b158 t35 h
    have f114 : ¬ p114 := fun h => b365 h f36 f115 f44
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have t112 : p112 := Classical.byContradiction (fun h => b37 h f113 f114)
    exact b184 t43 t112
  have b378 : (¬ p36) → (¬ p113) → (¬ p45) → (¬ p115) → (¬ p34) → False := by
    intro f36 f113 f45 f115 f34
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f44 : ¬ p44 := fun h => b158 t35 h
    have f114 : ¬ p114 := fun h => b365 h f36 f115 f44
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have t112 : p112 := Classical.byContradiction (fun h => b37 h f113 f114)
    exact b184 t43 t112
  have b379 : (¬ p22) → (¬ p132) → (¬ p115) → (¬ p113) → (¬ p45) → (¬ p103) → (¬ p12) → (¬ p24) → False := by
    intro f22 f132 f115 f113 f45 f103 f12 f24
    have t23 : p23 := Classical.byContradiction (fun h => b7 f22 h f24)
    have f65 : ¬ p65 := fun h => b125 t23 h
    have f34 : ¬ p34 := fun h => b374 h f103 f22 f65 f12
    have t36 : p36 := Classical.byContradiction (fun h => b378 h f113 f45 f115 f34)
    have f66 : ¬ p66 := fun h => b162 t36 h
    have f117 : ¬ p117 := fun h => b165 t36 h
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f130 : ¬ p130 := fun h => b229 t64 h
    have f131 : ¬ p131 := fun h => b305 t116 h
    exact b43 f130 f131 f132
  have b380 : p7 → (¬ p45) → (¬ p115) → (¬ p12) → (¬ p103) → (¬ p132) → (¬ p24) → (¬ p127) → (¬ p17) → False := by
    intro t7 f45 f115 f12 f103 f132 f24 f127 f17
    have f16 : ¬ p16 := fun h => b70 t7 h
    have f37 : ¬ p37 := fun h => b76 t7 h
    have f94 : ¬ p94 := fun h => b79 t7 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have f6 : ¬ p6 := fun h => b63 h t18
    have f70 : ¬ p70 := fun h => b244 h t121
    have f136 : ¬ p136 := fun h => b307 t121 h
    have f113 : ¬ p113 := fun h => b344 h f127 f6
    have f14 : ¬ p14 := fun h => b356 h f6
    have t22 : p22 := Classical.byContradiction (fun h => b379 h f132 f115 f113 f45 f103 f12 f24)
    have t98 : p98 := Classical.byContradiction (fun h => b377 t22 f113 f45 f115 f12 f103 h)
    have f71 : ¬ p71 := fun h => b242 h t98
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have f96 : ¬ p96 := fun h => b240 t72 h
    have t95 : p95 := Classical.byContradiction (fun h => b31 f94 h f96)
    have f137 : ¬ p137 := fun h => b287 t95 h
    have t138 : p138 := Classical.byContradiction (fun h => b45 f136 f137 h)
    have f15 : ¬ p15 := fun h => b108 h t138
    have f39 : ¬ p39 := fun h => b332 h f15
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have f74 : ¬ p74 := fun h => b354 h f109 f47 f100 f15
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f120 : ¬ p120 := fun h => b294 t111 h
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b381 : (¬ p113) → (¬ p132) → (¬ p115) → (¬ p45) → (¬ p103) → (¬ p12) → (¬ p24) → (¬ p98) → False := by
    intro f113 f132 f115 f45 f103 f12 f24 f98
    have f22 : ¬ p22 := fun h => b377 h f113 f45 f115 f12 f103 f98
    exact b379 f22 f132 f115 f113 f45 f103 f12 f24
  have b382 : p113 → (¬ p17) → (¬ p45) → (¬ p127) → False := by
    intro t113 f17 f45 f127
    have f44 : ¬ p44 := fun h => b185 h t113
    have t6 : p6 := Classical.byContradiction (fun h => b344 t113 f127 h)
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f18 : ¬ p18 := fun h => b63 t6 h
    have f16 : ¬ p16 := fun h => b109 h t43
    exact b5 f16 f17 f18
  have b383 : p89 → (¬ p45) → (¬ p103) → (¬ p12) → (¬ p127) → (¬ p106) → (¬ p92) → False := by
    intro t89 f45 f103 f12 f127 f106 f92
    have f17 : ¬ p17 := fun h => b113 h t89
    have f32 : ¬ p32 := fun h => b152 h t89
    have f107 : ¬ p107 := fun h => b275 t89 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f113 : ¬ p113 := fun h => b382 h f17 f45 f127
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f70 : ¬ p70 := fun h => b244 h t121
    have f132 : ¬ p132 := fun h => b291 t108 h
    have f115 : ¬ p115 := fun h => b364 h f106 f132 f92
    have f31 : ¬ p31 := fun h => b375 h f127 f17 f45 f103 f12 f115 f132
    have t33 : p33 := Classical.byContradiction (fun h => b10 f31 f32 h)
    have f9 : ¬ p9 := fun h => b75 h t33
    have f24 : ¬ p24 := fun h => b123 h t33
    have t22 : p22 := Classical.byContradiction (fun h => b379 h f132 f115 f113 f45 f103 f12 f24)
    have f7 : ¬ p7 := fun h => b380 h f45 f115 f12 f103 f132 f24 f127 f17
    have t98 : p98 := Classical.byContradiction (fun h => b381 f113 f132 f115 f45 f103 f12 f24 h)
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have f95 : ¬ p95 := fun h => b80 t8 h
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f71 : ¬ p71 := fun h => b242 h t98
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    exact b240 t72 t96
  have b384 : p7 → (¬ p132) → (¬ p115) → (¬ p45) → (¬ p103) → (¬ p12) → (¬ p24) → (¬ p92) → (¬ p127) → (¬ p106) → (¬ p89) → False := by
    intro t7 f132 f115 f45 f103 f12 f24 f92 f127 f106 f89
    have f94 : ¬ p94 := fun h => b79 t7 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t17 : p17 := Classical.byContradiction (fun h => b380 t7 f45 f115 f12 f103 f132 f24 f127 h)
    have f5 : ¬ p5 := fun h => b62 h t17
    have f44 : ¬ p44 := fun h => b110 t17 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have f136 : ¬ p136 := fun h => b307 t121 h
    have f10 : ¬ p10 := fun h => b361 h f106 f92 f127 f89 f44
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f35 : ¬ p35 := fun h => b83 t11 h
    have f34 : ¬ p34 := fun h => b157 h t43
    have f112 : ¬ p112 := fun h => b184 t43 h
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have f117 : ¬ p117 := fun h => b165 t36 h
    have f113 : ¬ p113 := fun h => b350 h f92 f127 f117
    have t98 : p98 := Classical.byContradiction (fun h => b381 f113 f132 f115 f45 f103 f12 f24 h)
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f71 : ¬ p71 := fun h => b242 h t98
    have f14 : ¬ p14 := fun h => b356 h f6
    have t4 : p4 := Classical.byContradiction (fun h => b1 h f5 f6)
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have f13 : ¬ p13 := fun h => b58 t4 h
    have f96 : ¬ p96 := fun h => b240 t72 h
    have t15 : p15 := Classical.byContradiction (fun h => b4 f13 f14 h)
    have t95 : p95 := Classical.byContradiction (fun h => b31 f94 h f96)
    have f138 : ¬ p138 := fun h => b108 t15 h
    have f137 : ¬ p137 := fun h => b287 t95 h
    exact b45 f136 f137 f138
  have b385 : p33 → (¬ p45) → (¬ p103) → (¬ p12) → (¬ p127) → (¬ p92) → (¬ p106) → (¬ p89) → False := by
    intro t33 f45 f103 f12 f127 f92 f106 f89
    have f9 : ¬ p9 := fun h => b75 h t33
    have f24 : ¬ p24 := fun h => b123 h t33
    have f132 : ¬ p132 := fun h => b156 t33 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f115 : ¬ p115 := fun h => b364 h f106 f132 f92
    have f7 : ¬ p7 := fun h => b384 h f132 f115 f45 f103 f12 f24 f92 f127 f106 f89
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have f17 : ¬ p17 := fun h => b71 t8 h
    have f95 : ¬ p95 := fun h => b80 t8 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have f113 : ¬ p113 := fun h => b382 h f17 f45 f127
    have t22 : p22 := Classical.byContradiction (fun h => b379 h f132 f115 f113 f45 f103 f12 f24)
    have t98 : p98 := Classical.byContradiction (fun h => b381 f113 f132 f115 f45 f103 f12 f24 h)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f71 : ¬ p71 := fun h => b242 h t98
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    exact b240 t72 t96
  have b386 : p9 → (¬ p92) → (¬ p127) → (¬ p45) → (¬ p12) → (¬ p106) → (¬ p89) → (¬ p16) → False := by
    intro t9 f92 f127 f45 f12 f106 f89 f16
    have f18 : ¬ p18 := fun h => b72 t9 h
    have f39 : ¬ p39 := fun h => b78 t9 h
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have f5 : ¬ p5 := fun h => b62 h t17
    have f44 : ¬ p44 := fun h => b110 t17 h
    have f10 : ¬ p10 := fun h => b361 h f106 f92 f127 f89 f44
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f35 : ¬ p35 := fun h => b83 t11 h
    have f34 : ¬ p34 := fun h => b157 h t43
    have f112 : ¬ p112 := fun h => b184 t43 h
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have f117 : ¬ p117 := fun h => b165 t36 h
    have f113 : ¬ p113 := fun h => b350 h f92 f127 f117
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f14 : ¬ p14 := fun h => b356 h f6
    have t4 : p4 := Classical.byContradiction (fun h => b1 h f5 f6)
    have f13 : ¬ p13 := fun h => b58 t4 h
    have t15 : p15 := Classical.byContradiction (fun h => b4 f13 f14 h)
    have f51 : ¬ p51 := fun h => b96 t15 h
    have f102 : ¬ p102 := fun h => b102 t15 h
    have f111 : ¬ p111 := fun h => b105 t15 h
    have f49 : ¬ p49 := fun h => b319 h f111 f39 f102
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f74 : ¬ p74 := fun h => b194 t50 h
    have f134 : ¬ p134 := fun h => b197 t50 h
    have f109 : ¬ p109 := fun h => b321 h f39 f26 f74 f102 f134
    have t110 : p110 := Classical.byContradiction (fun h => b36 f109 h f111)
    have f119 : ¬ p119 := fun h => b293 t110 h
    have f28 : ¬ p28 := fun h => b322 h f26 f119 f39 f74
    have t30 : p30 := Classical.byContradiction (fun h => b336 t110 h f26 f39 f74)
    have f48 : ¬ p48 := fun h => b144 t30 h
    have f47 : ¬ p47 := fun h => b320 h f74 f102 f28
    have t100 : p100 := Classical.byContradiction (fun h => b341 t110 f49 f47 f119 f39 h)
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    exact b187 t46 t100
  have b387 : p6 → (¬ p92) → (¬ p127) → (¬ p45) → (¬ p12) → (¬ p106) → (¬ p89) → (¬ p16) → False := by
    intro t6 f92 f127 f45 f12 f106 f89 f16
    have f18 : ¬ p18 := fun h => b63 t6 h
    have f114 : ¬ p114 := fun h => b66 t6 h
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have f44 : ¬ p44 := fun h => b110 t17 h
    have f10 : ¬ p10 := fun h => b361 h f106 f92 f127 f89 f44
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f35 : ¬ p35 := fun h => b83 t11 h
    have f34 : ¬ p34 := fun h => b157 h t43
    have f112 : ¬ p112 := fun h => b184 t43 h
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have t113 : p113 := Classical.byContradiction (fun h => b37 f112 h f114)
    have f117 : ¬ p117 := fun h => b165 t36 h
    exact b350 t113 f92 f127 f117
  have b388 : (¬ p95) → (¬ p103) → (¬ p12) → (¬ p106) → (¬ p92) → (¬ p113) → (¬ p45) → (¬ p94) → p7 → (¬ p33) → False := by
    intro f95 f103 f12 f106 f92 f113 f45 f94 t7 f33
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f72 : ¬ p72 := fun h => b240 h t96
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t22 : p22 := Classical.byContradiction (fun h => b315 t7 h f95 f33)
    have f64 : ¬ p64 := fun h => b124 t22 h
    have f97 : ¬ p97 := fun h => b130 t22 h
    have f52 : ¬ p52 := fun h => b205 h t121
    have f70 : ¬ p70 := fun h => b244 h t121
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f98 : ¬ p98 := fun h => b242 t71 h
    have t115 : p115 := Classical.byContradiction (fun h => b377 t22 f113 f45 h f12 f103 f98)
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    have f54 : ¬ p54 := fun h => b204 h t99
    have f57 : ¬ p57 := fun h => b216 h t99
    have t132 : p132 := Classical.byContradiction (fun h => b364 t115 f106 h f92)
    have t53 : p53 := Classical.byContradiction (fun h => b17 f52 h f54)
    have f68 : ¬ p68 := fun h => b200 t53 h
    have f66 : ¬ p66 := fun h => b231 h t132
    have f55 : ¬ p55 := fun h => b376 h f103 f68 f12
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have t65 : p65 := Classical.byContradiction (fun h => b21 f64 h f66)
    exact b209 t56 t65
  have b389 : p85 → (¬ p103) → (¬ p92) → (¬ p127) → False := by
    intro t85 f103 f92 f127
    have f58 : ¬ p58 := fun h => b217 h t85
    have f106 : ¬ p106 := fun h => b271 t85 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f59 : ¬ p59 := fun h => b373 h f106 f92 f127 f103
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f12 : ¬ p12 := fun h => b90 h t60
    have f45 : ¬ p45 := fun h => b183 h t60
    have f90 : ¬ p90 := fun h => b222 t60 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have f89 : ¬ p89 := fun h => b383 h f45 f103 f12 f127 f106 f92
    have f33 : ¬ p33 := fun h => b385 h f45 f103 f12 f127 f92 f106 f89
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f16 : ¬ p16 := fun h => b112 h t88
    have f31 : ¬ p31 := fun h => b151 h t88
    have f9 : ¬ p9 := fun h => b386 h f92 f127 f45 f12 f106 f89 f16
    have f6 : ¬ p6 := fun h => b387 h f92 f127 f45 f12 f106 f89 f16
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f113 : ¬ p113 := fun h => b344 h f127 f6
    have f14 : ¬ p14 := fun h => b356 h f6
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f37 : ¬ p37 := fun h => b76 t7 h
    have f94 : ¬ p94 := fun h => b79 t7 h
    have t95 : p95 := Classical.byContradiction (fun h => b388 h f103 f12 f106 f92 f113 f45 f94 t7 f33)
    have f137 : ¬ p137 := fun h => b287 t95 h
    have t138 : p138 := Classical.byContradiction (fun h => b45 f136 f137 h)
    have f15 : ¬ p15 := fun h => b108 h t138
    have f39 : ¬ p39 := fun h => b332 h f15
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have f74 : ¬ p74 := fun h => b354 h f109 f47 f100 f15
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f120 : ¬ p120 := fun h => b294 t111 h
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b390 : p113 → (¬ p18) → (¬ p89) → (¬ p57) → (¬ p68) → (¬ p106) → (¬ p92) → (¬ p127) → False := by
    intro t113 f18 f89 f57 f68 f106 f92 f127
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have t6 : p6 := Classical.byContradiction (fun h => b344 t113 f127 h)
    have t117 : p117 := Classical.byContradiction (fun h => b350 t113 f92 f127 h)
    have f126 : ¬ p126 := fun h => b69 t6 h
    have f125 : ¬ p125 := fun h => b119 t20 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have f132 : ¬ p132 := fun h => b306 t117 h
    have f31 : ¬ p31 := fun h => b335 h f106 f132 f89
    have t124 : p124 := Classical.byContradiction (fun h => b41 h f125 f126)
    have f4 : ¬ p4 := fun h => b67 h t124
    have t96 : p96 := Classical.byContradiction (fun h => b372 h f31 f132 f57 f68 f4 f18 f89)
    have f9 : ¬ p9 := fun h => b81 h t96
    have f72 : ¬ p72 := fun h => b240 h t96
    have t95 : p95 := Classical.byContradiction (fun h => b366 f9 h f4 f18 f31 f89)
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    exact b239 t71 t95
  have b391 : (¬ p23) → (¬ p64) → (¬ p57) → (¬ p68) → (¬ p96) → False := by
    intro f23 f64 f57 f68 f96
    have f99 : ¬ p99 := fun h => b369 h f96 f23
    have f55 : ¬ p55 := fun h => b370 h f99 f68
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f65 : ¬ p65 := fun h => b209 t56 h
    have f66 : ¬ p66 := fun h => b339 h f99 f55 f23
    exact b21 f64 f65 f66
  have b392 : p23 → (¬ p106) → (¬ p89) → (¬ p64) → (¬ p33) → False := by
    intro t23 f106 f89 f64 f33
    have f32 : ¬ p32 := fun h => b122 t23 h
    have f65 : ¬ p65 := fun h => b125 t23 h
    have t31 : p31 := Classical.byContradiction (fun h => b10 h f32 f33)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f132 : ¬ p132 := fun h => b231 t66 h
    exact b335 t31 f106 f132 f89
  have b393 : (¬ p106) → (¬ p68) → (¬ p127) → (¬ p92) → (¬ p11) → (¬ p108) → (¬ p60) → (¬ p103) → False := by
    intro f106 f68 f127 f92 f11 f108 f60 f103
    have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
    have f89 : ¬ p89 := fun h => b275 h t107
    have f59 : ¬ p59 := fun h => b373 h f106 f92 f127 f103
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f10 : ¬ p10 := fun h => b88 h t58
    have f88 : ¬ p88 := fun h => b220 t58 h
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have f57 : ¬ p57 := fun h => b87 t12 h
    have f18 : ¬ p18 := fun h => b114 h t90
    have f33 : ¬ p33 := fun h => b153 h t90
    have f113 : ¬ p113 := fun h => b390 h f18 f89 f57 f68 f106 f92 f127
    have t44 : p44 := Classical.byContradiction (fun h => b368 f113 f89 f106 h f36 f127 f92 f57 f68)
    have f17 : ¬ p17 := fun h => b110 h t44
    have f35 : ¬ p35 := fun h => b158 h t44
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f64 : ¬ p64 := fun h => b160 t34 h
    have f23 : ¬ p23 := fun h => b392 h f106 f89 f64 f33
    have t96 : p96 := Classical.byContradiction (fun h => b391 f23 f64 f57 f68 h)
    have f9 : ¬ p9 := fun h => b81 h t96
    have f24 : ¬ p24 := fun h => b129 h t96
    have t31 : p31 := Classical.byContradiction (fun h => b362 t16 h f89 f9)
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    exact b121 t22 t31
  have b394 : p10 → (¬ p43) → (¬ p60) → (¬ p35) → False := by
    intro t10 f43 f60 f35
    have f34 : ¬ p34 := fun h => b82 t10 h
    have f58 : ¬ p58 := fun h => b88 t10 h
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f45 : ¬ p45 := fun h => b159 t36 h
    have f44 : ¬ p44 := fun h => b182 h t59
    exact b14 f43 f44 f45
  have b395 : p112 → (¬ p88) → (¬ p68) → (¬ p11) → (¬ p60) → (¬ p130) → (¬ p117) → False := by
    intro t112 f88 f68 f11 f60 f130 f117
    have f4 : ¬ p4 := fun h => b64 h t112
    have f43 : ¬ p43 := fun h => b184 h t112
    have f115 : ¬ p115 := fun h => b298 t112 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f35 : ¬ p35 := fun h => b164 h t116
    have f70 : ¬ p70 := fun h => b244 h t121
    have f131 : ¬ p131 := fun h => b305 t116 h
    have f10 : ¬ p10 := fun h => b394 h f43 f60 f35
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have f57 : ¬ p57 := fun h => b87 t12 h
    have f33 : ¬ p33 := fun h => b156 h t132
    have f66 : ¬ p66 := fun h => b231 h t132
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f64 : ¬ p64 := fun h => b160 t34 h
    have t65 : p65 := Classical.byContradiction (fun h => b21 f64 h f66)
    have f23 : ¬ p23 := fun h => b125 h t65
    have t96 : p96 := Classical.byContradiction (fun h => b391 f23 f64 f57 f68 h)
    have f9 : ¬ p9 := fun h => b81 h t96
    have f24 : ¬ p24 := fun h => b129 h t96
    have f72 : ¬ p72 := fun h => b240 h t96
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f31 : ¬ p31 := fun h => b121 t22 h
    have f95 : ¬ p95 := fun h => b239 t71 h
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f89 : ¬ p89 := fun h => b152 t32 h
    have t18 : p18 := Classical.byContradiction (fun h => b366 f9 f95 f4 h f31 f89)
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    exact b114 t18 t90
  have b397 : p33 → (¬ p45) → (¬ p11) → (¬ p117) → (¬ p60) → (¬ p130) → (¬ p88) → False := by
    intro t33 f45 f11 f117 f60 f130 f88
    have f90 : ¬ p90 := fun h => b153 t33 h
    have f132 : ¬ p132 := fun h => b156 t33 h
    have t89 : p89 := Classical.byContradiction (fun h => b29 f88 h f90)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f59 : ¬ p59 := fun h => b221 h t89
    have f116 : ¬ p116 := fun h => b305 h t131
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have t115 : p115 := Classical.byContradiction (fun h => b38 h f116 f117)
    have f10 : ¬ p10 := fun h => b88 h t58
    have f34 : ¬ p34 := fun h => b163 h t115
    have f43 : ¬ p43 := fun h => b181 h t58
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have f35 : ¬ p35 := fun h => b158 h t44
    exact b11 f34 f35 f36
  have b398 : p43 → (¬ p60) → p31 → (¬ p6) → False := by
    intro t43 f60 t31 f6
    have f16 : ¬ p16 := fun h => b109 h t43
    have f58 : ¬ p58 := fun h => b181 t43 h
    have t89 : p89 := Classical.byContradiction (fun h => b351 t31 f6 f16 h)
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    exact b221 t59 t89
  have b399 : p31 → (¬ p130) → (¬ p117) → (¬ p11) → (¬ p60) → (¬ p45) → (¬ p6) → (¬ p24) → False := by
    intro t31 f130 f117 f11 f60 f45 f6 f24
    have f22 : ¬ p22 := fun h => b121 h t31
    have f43 : ¬ p43 := fun h => b398 h f60 t31 f6
    have t23 : p23 := Classical.byContradiction (fun h => b7 f22 h f24)
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f65 : ¬ p65 := fun h => b125 t23 h
    have f35 : ¬ p35 := fun h => b158 h t44
    have f10 : ¬ p10 := fun h => b394 h f43 f60 f35
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f64 : ¬ p64 := fun h => b160 t34 h
    have f115 : ¬ p115 := fun h => b163 t34 h
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f132 : ¬ p132 := fun h => b231 t66 h
    have f131 : ¬ p131 := fun h => b305 t116 h
    exact b43 f130 f131 f132
  have b401 : p31 → (¬ p11) → (¬ p60) → (¬ p68) → (¬ p45) → (¬ p130) → (¬ p117) → (¬ p6) → False := by
    intro t31 f11 f60 f68 f45 f130 f117 f6
    have f43 : ¬ p43 := fun h => b398 h f60 t31 f6
    have t24 : p24 := Classical.byContradiction (fun h => b399 t31 f130 f117 f11 f60 f45 f6 h)
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f66 : ¬ p66 := fun h => b126 t24 h
    have f99 : ¬ p99 := fun h => b132 t24 h
    have f35 : ¬ p35 := fun h => b158 h t44
    have f55 : ¬ p55 := fun h => b370 h f99 f68
    have f10 : ¬ p10 := fun h => b394 h f43 f60 f35
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have f57 : ¬ p57 := fun h => b87 t12 h
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f64 : ¬ p64 := fun h => b160 t34 h
    have f65 : ¬ p65 := fun h => b209 t56 h
    exact b21 f64 f65 f66
  have b402 : p43 → p65 → (¬ p31) → (¬ p14) → (¬ p6) → (¬ p103) → (¬ p68) → (¬ p35) → (¬ p18) → False := by
    intro t43 t65 f31 f14 f6 f103 f68 f35 f18
    have f16 : ¬ p16 := fun h => b109 h t43
    have f34 : ¬ p34 := fun h => b157 h t43
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have f5 : ¬ p5 := fun h => b62 h t17
    have f12 : ¬ p12 := fun h => b84 h t36
    have f136 : ¬ p136 := fun h => b307 t121 h
    have f55 : ¬ p55 := fun h => b376 h f103 f68 f12
    have t4 : p4 := Classical.byContradiction (fun h => b1 h f5 f6)
    have f13 : ¬ p13 := fun h => b58 t4 h
    have t15 : p15 := Classical.byContradiction (fun h => b4 f13 f14 h)
    have f51 : ¬ p51 := fun h => b96 t15 h
    have f102 : ¬ p102 := fun h => b102 t15 h
    have f111 : ¬ p111 := fun h => b105 t15 h
    have f138 : ¬ p138 := fun h => b108 t15 h
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f95 : ¬ p95 := fun h => b287 h t137
    have t9 : p9 := Classical.byContradiction (fun h => b358 t65 f31 h f95 f55)
    have f39 : ¬ p39 := fun h => b78 t9 h
    have f49 : ¬ p49 := fun h => b319 h f111 f39 f102
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f74 : ¬ p74 := fun h => b194 t50 h
    have f134 : ¬ p134 := fun h => b197 t50 h
    have f109 : ¬ p109 := fun h => b321 h f39 f26 f74 f102 f134
    have t110 : p110 := Classical.byContradiction (fun h => b36 f109 h f111)
    have f119 : ¬ p119 := fun h => b293 t110 h
    have f28 : ¬ p28 := fun h => b322 h f26 f119 f39 f74
    have t30 : p30 := Classical.byContradiction (fun h => b336 t110 h f26 f39 f74)
    have f48 : ¬ p48 := fun h => b144 t30 h
    have f47 : ¬ p47 := fun h => b320 h f74 f102 f28
    have t100 : p100 := Classical.byContradiction (fun h => b341 t110 f49 f47 f119 f39 h)
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    exact b187 t46 t100
  have b403 : p65 → (¬ p68) → (¬ p23) → (¬ p31) → (¬ p89) → (¬ p18) → (¬ p11) → (¬ p60) → (¬ p45) → (¬ p14) → (¬ p6) → (¬ p103) → False := by
    intro t65 f68 f23 f31 f89 f18 f11 f60 f45 f14 f6 f103
    have f35 : ¬ p35 := fun h => b161 h t65
    have f56 : ¬ p56 := fun h => b209 h t65
    have f43 : ¬ p43 := fun h => b402 h t65 f31 f14 f6 f103 f68 f35 f18
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f17 : ¬ p17 := fun h => b110 h t44
    have f10 : ¬ p10 := fun h => b394 h f43 f60 f35
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have f57 : ¬ p57 := fun h => b87 t12 h
    have t9 : p9 := Classical.byContradiction (fun h => b362 t16 f31 f89 h)
    have t55 : p55 := Classical.byContradiction (fun h => b18 h f56 f57)
    have f96 : ¬ p96 := fun h => b81 t9 h
    have f99 : ¬ p99 := fun h => b369 h f96 f23
    exact b370 t55 f99 f68
  have b404 : p15 → (¬ p8) → (¬ p22) → (¬ p33) → False := by
    intro t15 f8 f22 f33
    have f51 : ¬ p51 := fun h => b96 t15 h
    have f102 : ¬ p102 := fun h => b102 t15 h
    have f111 : ¬ p111 := fun h => b105 t15 h
    have f138 : ¬ p138 := fun h => b108 t15 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f95 : ¬ p95 := fun h => b287 h t137
    have f7 : ¬ p7 := fun h => b315 h f22 f95 f33
    have t9 : p9 := Classical.byContradiction (fun h => b2 f7 f8 h)
    have f39 : ¬ p39 := fun h => b78 t9 h
    have f49 : ¬ p49 := fun h => b319 h f111 f39 f102
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f74 : ¬ p74 := fun h => b194 t50 h
    have f134 : ¬ p134 := fun h => b197 t50 h
    have f109 : ¬ p109 := fun h => b321 h f39 f26 f74 f102 f134
    have t110 : p110 := Classical.byContradiction (fun h => b36 f109 h f111)
    have f119 : ¬ p119 := fun h => b293 t110 h
    have f28 : ¬ p28 := fun h => b322 h f26 f119 f39 f74
    have t30 : p30 := Classical.byContradiction (fun h => b336 t110 h f26 f39 f74)
    have f48 : ¬ p48 := fun h => b144 t30 h
    have f47 : ¬ p47 := fun h => b320 h f74 f102 f28
    have t100 : p100 := Classical.byContradiction (fun h => b341 t110 f49 f47 f119 f39 h)
    have t46 : p46 := Classical.byContradiction (fun h => b15 h f47 f48)
    exact b187 t46 t100
  have b405 : (¬ p103) → (¬ p92) → (¬ p127) → (¬ p86) → False := by
    intro f103 f92 f127 f86
    have f85 : ¬ p85 := fun h => b389 h f103 f92 f127
    have t87 : p87 := Classical.byContradiction (fun h => b28 f85 f86 h)
    have f60 : ¬ p60 := fun h => b219 h t87
    have f105 : ¬ p105 := fun h => b270 t87 h
    have f108 : ¬ p108 := fun h => b273 t87 h
    have t104 : p104 := Classical.byContradiction (fun h => b34 f103 h f105)
    have f11 : ¬ p11 := fun h => b92 h t104
    have f68 : ¬ p68 := fun h => b236 h t104
    have t106 : p106 := Classical.byContradiction (fun h => b393 h f68 f127 f92 f11 f108 f60 f103)
    have f88 : ¬ p88 := fun h => b274 h t106
    have f91 : ¬ p91 := fun h => b277 h t106
    have f130 : ¬ p130 := fun h => b289 t106 h
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f117 : ¬ p117 := fun h => b282 t93 h
    have f113 : ¬ p113 := fun h => b350 h f92 f127 f117
    have f112 : ¬ p112 := fun h => b395 h f88 f68 f11 f60 f130 f117
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f45 : ¬ p45 := fun h => b186 h t114
    have f14 : ¬ p14 := fun h => b356 h f6
    have f33 : ¬ p33 := fun h => b397 h f45 f11 f117 f60 f130 f88
    have f31 : ¬ p31 := fun h => b401 h f11 f60 f68 f45 f130 f117 f6
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f23 : ¬ p23 := fun h => b122 h t32
    have f89 : ¬ p89 := fun h => b152 t32 h
    have f131 : ¬ p131 := fun h => b155 t32 h
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f18 : ¬ p18 := fun h => b114 h t90
    have f66 : ¬ p66 := fun h => b231 h t132
    have f65 : ¬ p65 := fun h => b403 h f68 f23 f31 f89 f18 f11 f60 f45 f14 f6 f103
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f22 : ¬ p22 := fun h => b124 h t64
    have f34 : ¬ p34 := fun h => b160 h t64
    have f15 : ¬ p15 := fun h => b404 h f8 f22 f33
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have f4 : ¬ p4 := fun h => b58 h t13
    have t5 : p5 := Classical.byContradiction (fun h => b1 f4 h f6)
    have f17 : ¬ p17 := fun h => b62 t5 h
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have f43 : ¬ p43 := fun h => b109 t16 h
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f35 : ¬ p35 := fun h => b158 h t44
    have f10 : ¬ p10 := fun h => b394 h f43 f60 f35
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    exact b84 t12 t36
  have b406 : p33 → (¬ p127) → (¬ p57) → (¬ p68) → (¬ p92) → p65 → (¬ p95) → (¬ p24) → (¬ p10) → (¬ p60) → (¬ p108) → (¬ p131) → False := by
    intro t33 f127 f57 f68 f92 t65 f95 f24 f10 f60 f108 f131
    have f90 : ¬ p90 := fun h => b153 t33 h
    have f132 : ¬ p132 := fun h => b156 t33 h
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f106 : ¬ p106 := fun h => b289 h t130
    have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
    have f89 : ¬ p89 := fun h => b275 h t107
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f58 : ¬ p58 := fun h => b220 h t88
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f11 : ¬ p11 := fun h => b89 h t59
    have f44 : ¬ p44 := fun h => b182 h t59
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have t113 : p113 := Classical.byContradiction (fun h => b363 t65 f89 h f95 f44 f36 f24)
    have t18 : p18 := Classical.byContradiction (fun h => b390 t113 h f89 f57 f68 f106 f92 f127)
    have f6 : ¬ p6 := fun h => b63 h t18
    exact b344 t113 f127 f6
  have b407 : p59 → (¬ p10) → p65 → (¬ p89) → (¬ p113) → (¬ p95) → (¬ p24) → False := by
    intro t59 f10 t65 f89 f113 f95 f24
    have f11 : ¬ p11 := fun h => b89 h t59
    have f44 : ¬ p44 := fun h => b182 h t59
    have t36 : p36 := Classical.byContradiction (fun h => b363 t65 f89 f113 f95 f44 h f24)
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    exact b84 t12 t36
  have b408 : (¬ p113) → p65 → (¬ p89) → (¬ p95) → (¬ p24) → (¬ p16) → (¬ p60) → (¬ p10) → False := by
    intro f113 t65 f89 f95 f24 f16 f60 f10
    have f59 : ¬ p59 := fun h => b407 h f10 t65 f89 f113 f95 f24
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f43 : ¬ p43 := fun h => b181 h t58
    have f88 : ¬ p88 := fun h => b220 t58 h
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f18 : ¬ p18 := fun h => b114 h t90
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have f44 : ¬ p44 := fun h => b110 t17 h
    have t36 : p36 := Classical.byContradiction (fun h => b363 t65 f89 f113 f95 f44 h f24)
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    exact b159 t36 t45
  have b409 : p65 → (¬ p95) → (¬ p127) → (¬ p24) → (¬ p60) → (¬ p10) → (¬ p57) → (¬ p68) → (¬ p92) → (¬ p108) → p99 → False := by
    intro t65 f95 f127 f24 f60 f10 f57 f68 f92 f108 t99
    have f23 : ¬ p23 := fun h => b125 h t65
    have f131 : ¬ p131 := fun h => b230 t65 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t96 : p96 := Classical.byContradiction (fun h => b369 t99 h f23)
    have f33 : ¬ p33 := fun h => b406 h f127 f57 f68 f92 t65 f95 f24 f10 f60 f108 f131
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f9 : ¬ p9 := fun h => b81 h t96
    have f31 : ¬ p31 := fun h => b121 t22 h
    have f138 : ¬ p138 := fun h => b288 t96 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f14 : ¬ p14 := fun h => b107 h t137
    have f89 : ¬ p89 := fun h => b152 t32 h
    have f16 : ¬ p16 := fun h => b362 h f31 f89 f9
    have t113 : p113 := Classical.byContradiction (fun h => b408 h t65 f89 f95 f24 f16 f60 f10)
    have t6 : p6 := Classical.byContradiction (fun h => b344 t113 f127 h)
    have f15 : ¬ p15 := fun h => b60 t6 h
    have f18 : ¬ p18 := fun h => b63 t6 h
    have t4 : p4 := Classical.byContradiction (fun h => b366 f9 f95 h f18 f31 f89)
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    exact b58 t4 t13
  have b410 : p43 → p33 → (¬ p45) → (¬ p60) → (¬ p132) → (¬ p92) → (¬ p113) → (¬ p36) → False := by
    intro t43 t33 f45 f60 f132 f92 f113 f36
    have f34 : ¬ p34 := fun h => b157 h t43
    have f112 : ¬ p112 := fun h => b184 t43 h
    have t115 : p115 := Classical.byContradiction (fun h => b378 f36 f113 f45 h f34)
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f11 : ¬ p11 := fun h => b83 h t35
    have f117 : ¬ p117 := fun h => b300 t114 h
    have f130 : ¬ p130 := fun h => b304 t115 h
    have t106 : p106 := Classical.byContradiction (fun h => b364 t115 h f132 f92)
    have t88 : p88 := Classical.byContradiction (fun h => b397 t33 f45 f11 f117 f60 f130 h)
    exact b274 t88 t106
  have b411 : p44 → (¬ p132) → (¬ p92) → (¬ p108) → (¬ p90) → (¬ p60) → (¬ p36) → False := by
    intro t44 f132 f92 f108 f90 f60 f36
    have f35 : ¬ p35 := fun h => b158 h t44
    have f59 : ¬ p59 := fun h => b182 t44 h
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f115 : ¬ p115 := fun h => b163 t34 h
    have f88 : ¬ p88 := fun h => b220 t58 h
    have t89 : p89 := Classical.byContradiction (fun h => b29 f88 h f90)
    have f107 : ¬ p107 := fun h => b275 t89 h
    have t106 : p106 := Classical.byContradiction (fun h => b35 h f107 f108)
    have f91 : ¬ p91 := fun h => b277 h t106
    have f130 : ¬ p130 := fun h => b289 t106 h
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f117 : ¬ p117 := fun h => b282 t93 h
    have f116 : ¬ p116 := fun h => b305 h t131
    exact b38 f115 f116 f117
  have b412 : p112 → (¬ p132) → (¬ p92) → (¬ p108) → (¬ p9) → (¬ p95) → (¬ p18) → (¬ p31) → False := by
    intro t112 f132 f92 f108 f9 f95 f18 f31
    have f4 : ¬ p4 := fun h => b64 h t112
    have f115 : ¬ p115 := fun h => b298 t112 h
    have t89 : p89 := Classical.byContradiction (fun h => b366 f9 f95 f4 f18 f31 h)
    have f107 : ¬ p107 := fun h => b275 t89 h
    have t106 : p106 := Classical.byContradiction (fun h => b35 h f107 f108)
    have f91 : ¬ p91 := fun h => b277 h t106
    have f130 : ¬ p130 := fun h => b289 t106 h
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f117 : ¬ p117 := fun h => b282 t93 h
    have f116 : ¬ p116 := fun h => b305 h t131
    exact b38 f115 f116 f117
  have b413 : p45 → (¬ p108) → (¬ p9) → (¬ p95) → (¬ p31) → (¬ p92) → (¬ p14) → (¬ p127) → (¬ p132) → False := by
    intro t45 f108 f9 f95 f31 f92 f14 f127 f132
    have f18 : ¬ p18 := fun h => b111 h t45
    have f114 : ¬ p114 := fun h => b186 t45 h
    have f112 : ¬ p112 := fun h => b412 h f132 f92 f108 f9 f95 f18 f31
    have t113 : p113 := Classical.byContradiction (fun h => b37 f112 h f114)
    have t6 : p6 := Classical.byContradiction (fun h => b344 t113 f127 h)
    have t117 : p117 := Classical.byContradiction (fun h => b350 t113 f92 f127 h)
    have f15 : ¬ p15 := fun h => b60 t6 h
    have f93 : ¬ p93 := fun h => b282 h t117
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have t91 : p91 := Classical.byContradiction (fun h => b30 h f92 f93)
    have f4 : ¬ p4 := fun h => b58 h t13
    have f106 : ¬ p106 := fun h => b277 t91 h
    have t89 : p89 := Classical.byContradiction (fun h => b366 f9 f95 f4 f18 f31 h)
    have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
    exact b275 t89 t107
  have b414 : p33 → (¬ p89) → (¬ p57) → (¬ p68) → (¬ p92) → (¬ p127) → p43 → (¬ p45) → (¬ p60) → (¬ p132) → (¬ p36) → False := by
    intro t33 f89 f57 f68 f92 f127 t43 f45 f60 f132 f36
    have f90 : ¬ p90 := fun h => b153 t33 h
    have t113 : p113 := Classical.byContradiction (fun h => b410 t43 t33 f45 f60 f132 f92 h f36)
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f106 : ¬ p106 := fun h => b274 t88 h
    have t6 : p6 := Classical.byContradiction (fun h => b344 t113 f127 h)
    have t18 : p18 := Classical.byContradiction (fun h => b390 t113 h f89 f57 f68 f106 f92 f127)
    exact b63 t6 t18
  have b415 : p43 → (¬ p127) → p55 → (¬ p36) → (¬ p92) → (¬ p68) → (¬ p9) → (¬ p95) → (¬ p31) → (¬ p65) → (¬ p132) → (¬ p57) → (¬ p45) → (¬ p60) → False := by
    intro t43 f127 t55 f36 f92 f68 f9 f95 f31 f65 f132 f57 f45 f60
    have f34 : ¬ p34 := fun h => b157 h t43
    have f58 : ¬ p58 := fun h => b181 t43 h
    have f112 : ¬ p112 := fun h => b184 t43 h
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f44 : ¬ p44 := fun h => b158 t35 h
    have f116 : ¬ p116 := fun h => b164 t35 h
    have f89 : ¬ p89 := fun h => b221 t59 h
    have f33 : ¬ p33 := fun h => b414 h f89 f57 f68 f92 f127 t43 f45 f60 f132 f36
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f131 : ¬ p131 := fun h => b155 t32 h
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f106 : ¬ p106 := fun h => b289 h t130
    have f4 : ¬ p4 := fun h => b323 h f8 f65 f106 f92 f116 f112 f127
    have t18 : p18 := Classical.byContradiction (fun h => b366 f9 f95 f4 h f31 f89)
    have t113 : p113 := Classical.byContradiction (fun h => b367 t55 f89 f44 h f36 f106 f92 f68)
    have f6 : ¬ p6 := fun h => b63 h t18
    exact b344 t113 f127 f6
  have b416 : p22 → (¬ p132) → (¬ p92) → (¬ p108) → (¬ p60) → (¬ p36) → (¬ p127) → p55 → (¬ p68) → (¬ p95) → (¬ p65) → (¬ p57) → False := by
    intro t22 f132 f92 f108 f60 f36 f127 t55 f68 f95 f65 f57
    have f31 : ¬ p31 := fun h => b121 t22 h
    have f94 : ¬ p94 := fun h => b127 t22 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f9 : ¬ p9 := fun h => b81 h t96
    have f138 : ¬ p138 := fun h => b288 t96 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f14 : ¬ p14 := fun h => b107 h t137
    have f45 : ¬ p45 := fun h => b413 h f108 f9 f95 f31 f92 f14 f127 f132
    have f43 : ¬ p43 := fun h => b415 h f127 t55 f36 f92 f68 f9 f95 f31 f65 f132 f57 f45 f60
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f17 : ¬ p17 := fun h => b110 h t44
    have t90 : p90 := Classical.byContradiction (fun h => b411 t44 f132 f92 f108 h f60 f36)
    have f18 : ¬ p18 := fun h => b114 h t90
    have f33 : ¬ p33 := fun h => b153 h t90
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f89 : ¬ p89 := fun h => b152 t32 h
    exact b362 t16 f31 f89 f9
  have b417 : p31 → (¬ p60) → (¬ p24) → (¬ p36) → (¬ p92) → (¬ p127) → (¬ p108) → (¬ p132) → False := by
    intro t31 f60 f24 f36 f92 f127 f108 f132
    have f130 : ¬ p130 := fun h => b154 t31 h
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f107 : ¬ p107 := fun h => b290 h t131
    have f116 : ¬ p116 := fun h => b305 h t131
    have t106 : p106 := Classical.byContradiction (fun h => b35 h f107 f108)
    have f91 : ¬ p91 := fun h => b277 h t106
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f117 : ¬ p117 := fun h => b282 t93 h
    have f113 : ¬ p113 := fun h => b350 h f92 f127 f117
    have t115 : p115 := Classical.byContradiction (fun h => b38 h f116 f117)
    have f34 : ¬ p34 := fun h => b163 h t115
    have f112 : ¬ p112 := fun h => b298 h t115
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f11 : ¬ p11 := fun h => b83 h t35
    have f45 : ¬ p45 := fun h => b186 h t114
    exact b399 t31 f130 f117 f11 f60 f45 f6 f24
  have b418 : p45 → (¬ p108) → (¬ p9) → (¬ p95) → (¬ p31) → (¬ p92) → (¬ p127) → (¬ p132) → False := by
    intro t45 f108 f9 f95 f31 f92 f127 f132
    have f18 : ¬ p18 := fun h => b111 h t45
    have f114 : ¬ p114 := fun h => b186 t45 h
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f112 : ¬ p112 := fun h => b412 h f132 f92 f108 f9 f95 f18 f31
    have t113 : p113 := Classical.byContradiction (fun h => b37 f112 h f114)
    have f125 : ¬ p125 := fun h => b119 t20 h
    have t6 : p6 := Classical.byContradiction (fun h => b344 t113 f127 h)
    have t117 : p117 := Classical.byContradiction (fun h => b350 t113 f92 f127 h)
    have f126 : ¬ p126 := fun h => b69 t6 h
    have f93 : ¬ p93 := fun h => b282 h t117
    have t91 : p91 := Classical.byContradiction (fun h => b30 h f92 f93)
    have t124 : p124 := Classical.byContradiction (fun h => b41 h f125 f126)
    have f4 : ¬ p4 := fun h => b67 h t124
    have f106 : ¬ p106 := fun h => b277 t91 h
    have t89 : p89 := Classical.byContradiction (fun h => b366 f9 f95 f4 f18 f31 h)
    have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
    exact b275 t89 t107
  have b419 : p55 → (¬ p127) → (¬ p92) → (¬ p68) → (¬ p57) → (¬ p60) → (¬ p108) → (¬ p10) → False := by
    intro t55 f127 f92 f68 f57 f60 f108 f10
    have f64 : ¬ p64 := fun h => b208 t55 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t99 : p99 := Classical.byContradiction (fun h => b370 t55 h f68)
    have f24 : ¬ p24 := fun h => b132 h t99
    have f72 : ¬ p72 := fun h => b243 h t99
    have f70 : ¬ p70 := fun h => b244 h t121
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f95 : ¬ p95 := fun h => b239 t71 h
    have f65 : ¬ p65 := fun h => b409 h f95 f127 f24 f60 f10 f57 f68 f92 f108 t99
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f36 : ¬ p36 := fun h => b162 h t66
    have f132 : ¬ p132 := fun h => b231 t66 h
    have f22 : ¬ p22 := fun h => b416 h f132 f92 f108 f60 f36 f127 t55 f68 f95 f65 f57
    have f31 : ¬ p31 := fun h => b417 h f60 f24 f36 f92 f127 f108 f132
    have t23 : p23 := Classical.byContradiction (fun h => b7 f22 h f24)
    have f32 : ¬ p32 := fun h => b122 t23 h
    have t33 : p33 := Classical.byContradiction (fun h => b10 f31 f32 h)
    have f9 : ¬ p9 := fun h => b75 h t33
    have f90 : ¬ p90 := fun h => b153 t33 h
    have f44 : ¬ p44 := fun h => b411 h f132 f92 f108 f90 f60 f36
    have f45 : ¬ p45 := fun h => b418 h f108 f9 f95 f31 f92 f127 f132
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    exact b415 t43 f127 t55 f36 f92 f68 f9 f95 f31 f65 f132 f57 f45 f60
  have b420 : p43 → (¬ p132) → (¬ p31) → (¬ p57) → (¬ p68) → (¬ p92) → (¬ p127) → (¬ p45) → (¬ p60) → (¬ p36) → (¬ p65) → (¬ p55) → False := by
    intro t43 f132 f31 f57 f68 f92 f127 f45 f60 f36 f65 f55
    have f34 : ¬ p34 := fun h => b157 h t43
    have f58 : ¬ p58 := fun h => b181 t43 h
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f116 : ¬ p116 := fun h => b164 t35 h
    have f89 : ¬ p89 := fun h => b221 t59 h
    have t106 : p106 := Classical.byContradiction (fun h => b345 t43 f65 h f92 f116 f127 f89 f55)
    have f33 : ¬ p33 := fun h => b414 h f89 f57 f68 f92 f127 t43 f45 f60 f132 f36
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f131 : ¬ p131 := fun h => b155 t32 h
    have f130 : ¬ p130 := fun h => b289 t106 h
    exact b43 f130 f131 f132
  have b421 : p66 → (¬ p92) → (¬ p108) → (¬ p60) → (¬ p36) → (¬ p57) → (¬ p68) → (¬ p127) → (¬ p65) → (¬ p55) → False := by
    intro t66 f92 f108 f60 f36 f57 f68 f127 f65 f55
    have f24 : ¬ p24 := fun h => b126 h t66
    have f132 : ¬ p132 := fun h => b231 t66 h
    have f31 : ¬ p31 := fun h => b417 h f60 f24 f36 f92 f127 f108 f132
    have f9 : ¬ p9 := fun h => b337 h f55 f65 f132 f31
    have f95 : ¬ p95 := fun h => b340 h f31 f132 f65 f55
    have f45 : ¬ p45 := fun h => b418 h f108 f9 f95 f31 f92 f127 f132
    have f43 : ¬ p43 := fun h => b420 h f132 f31 f57 f68 f92 f127 f45 f60 f36 f65 f55
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f17 : ¬ p17 := fun h => b110 h t44
    have t90 : p90 := Classical.byContradiction (fun h => b411 t44 f132 f92 f108 h f60 f36)
    have f18 : ¬ p18 := fun h => b114 h t90
    have f33 : ¬ p33 := fun h => b153 h t90
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f89 : ¬ p89 := fun h => b152 t32 h
    exact b362 t16 f31 f89 f9
  have b422 : (¬ p117) → (¬ p116) → (¬ p114) → (¬ p92) → (¬ p127) → False := by
    intro f117 f116 f114 f92 f127
    have t115 : p115 := Classical.byContradiction (fun h => b38 h f116 f117)
    have f112 : ¬ p112 := fun h => b298 h t115
    have f113 : ¬ p113 := fun h => b350 h f92 f127 f117
    exact b37 f112 f113 f114
  have b423 : p117 → (¬ p108) → (¬ p130) → (¬ p92) → False := by
    intro t117 f108 f130 f92
    have f93 : ¬ p93 := fun h => b282 h t117
    have f132 : ¬ p132 := fun h => b306 t117 h
    have t91 : p91 := Classical.byContradiction (fun h => b30 h f92 f93)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f106 : ¬ p106 := fun h => b277 t91 h
    have f107 : ¬ p107 := fun h => b290 h t131
    exact b35 f106 f107 f108
  have b424 : p41 → (¬ p127) → False := by
    intro t41 f127
    have f80 : ¬ p80 := fun h => b173 t41 h
    have f86 : ¬ p86 := fun h => b176 t41 h
    have f92 : ¬ p92 := fun h => b179 t41 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t103 : p103 := Classical.byContradiction (fun h => b405 h f92 f127 f86)
    have f10 : ¬ p10 := fun h => b91 h t103
    have f67 : ¬ p67 := fun h => b235 h t103
    have f76 : ¬ p76 := fun h => b256 h t121
    have f79 : ¬ p79 := fun h => b262 h t103
    have f85 : ¬ p85 := fun h => b268 h t103
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have t87 : p87 := Classical.byContradiction (fun h => b28 f85 f86 h)
    have f60 : ¬ p60 := fun h => b219 h t87
    have f78 : ¬ p78 := fun h => b255 h t81
    have f108 : ¬ p108 := fun h => b273 t87 h
    have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
    have f68 : ¬ p68 := fun h => b233 h t77
    have t69 : p69 := Classical.byContradiction (fun h => b22 f67 f68 h)
    have f57 : ¬ p57 := fun h => b213 h t69
    have f55 : ¬ p55 := fun h => b419 h f127 f92 f68 f57 f60 f108 f10
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have f11 : ¬ p11 := fun h => b86 h t56
    have f65 : ¬ p65 := fun h => b209 t56 h
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have f66 : ¬ p66 := fun h => b421 h f92 f108 f60 f36 f57 f68 f127 f65 f55
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f22 : ¬ p22 := fun h => b124 h t64
    have f34 : ¬ p34 := fun h => b160 h t64
    have f130 : ¬ p130 := fun h => b229 t64 h
    have f117 : ¬ p117 := fun h => b423 h f108 f130 f92
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f44 : ¬ p44 := fun h => b158 t35 h
    have f116 : ¬ p116 := fun h => b164 t35 h
    have t114 : p114 := Classical.byContradiction (fun h => b422 f117 f116 h f92 f127)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f45 : ¬ p45 := fun h => b186 h t114
    have f14 : ¬ p14 := fun h => b356 h f6
    have f31 : ¬ p31 := fun h => b401 h f11 f60 f68 f45 f130 f117 f6
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f16 : ¬ p16 := fun h => b109 h t43
    have f58 : ¬ p58 := fun h => b181 t43 h
    have t132 : p132 := Classical.byContradiction (fun h => b420 t43 h f31 f57 f68 f92 f127 f45 f60 f36 f65 f55)
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f33 : ¬ p33 := fun h => b156 h t132
    have f89 : ¬ p89 := fun h => b221 t59 h
    have t106 : p106 := Classical.byContradiction (fun h => b345 t43 f65 h f92 f116 f127 f89 f55)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f88 : ¬ p88 := fun h => b274 h t106
    have f15 : ¬ p15 := fun h => b404 h f8 f22 f33
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f4 : ¬ p4 := fun h => b58 h t13
    have f18 : ¬ p18 := fun h => b114 h t90
    have t5 : p5 := Classical.byContradiction (fun h => b1 f4 h f6)
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    exact b62 t5 t17
  have b425 : p89 → (¬ p81) → (¬ p97) → (¬ p94) → p65 → (¬ p31) → (¬ p9) → (¬ p87) → (¬ p60) → (¬ p18) → False := by
    intro t89 f81 f97 f94 t65 f31 f9 f87 f60 f18
    have f17 : ¬ p17 := fun h => b113 h t89
    have f59 : ¬ p59 := fun h => b221 h t89
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f7 : ¬ p7 := fun h => b70 h t16
    have f52 : ¬ p52 := fun h => b205 h t121
    have f85 : ¬ p85 := fun h => b217 t58 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have f76 : ¬ p76 := fun h => b256 h t121
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have t86 : p86 := Classical.byContradiction (fun h => b28 f85 h f87)
    have f95 : ¬ p95 := fun h => b80 t8 h
    have f104 : ¬ p104 := fun h => b269 t86 h
    have t55 : p55 := Classical.byContradiction (fun h => b358 t65 f31 f9 f95 h)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f67 : ¬ p67 := fun h => b211 t55 h
    have f72 : ¬ p72 := fun h => b240 h t96
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f98 : ¬ p98 := fun h => b242 t71 h
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    have f54 : ¬ p54 := fun h => b204 h t99
    have t53 : p53 := Classical.byContradiction (fun h => b17 f52 h f54)
    have f68 : ¬ p68 := fun h => b200 t53 h
    have t69 : p69 := Classical.byContradiction (fun h => b22 f67 f68 h)
    have f78 : ¬ p78 := fun h => b234 t69 h
    have f105 : ¬ p105 := fun h => b237 t69 h
    have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f80 : ¬ p80 := fun h => b254 t77 h
    have f79 : ¬ p79 := fun h => b262 h t103
    exact b26 f79 f80 f81
  have b426 : (¬ p89) → (¬ p31) → (¬ p132) → (¬ p4) → (¬ p18) → (¬ p87) → (¬ p10) → (¬ p60) → (¬ p9) → (¬ p90) → False := by
    intro f89 f31 f132 f4 f18 f87 f10 f60 f9 f90
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f58 : ¬ p58 := fun h => b220 h t88
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t95 : p95 := Classical.byContradiction (fun h => b366 f9 h f4 f18 f31 f89)
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f11 : ¬ p11 := fun h => b89 h t59
    have f86 : ¬ p86 := fun h => b218 t59 h
    have f71 : ¬ p71 := fun h => b239 h t95
    have f70 : ¬ p70 := fun h => b244 h t121
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have f57 : ¬ p57 := fun h => b87 t12 h
    have f105 : ¬ p105 := fun h => b93 t12 h
    have f96 : ¬ p96 := fun h => b240 t72 h
    have f103 : ¬ p103 := fun h => b268 t85 h
    have t68 : p68 := Classical.byContradiction (fun h => b372 f96 f31 f132 f57 h f4 f18 f89)
    have t104 : p104 := Classical.byContradiction (fun h => b34 f103 h f105)
    exact b236 t68 t104
  have b427 : p65 → p89 → (¬ p81) → (¬ p31) → (¬ p9) → (¬ p87) → (¬ p60) → (¬ p18) → (¬ p24) → False := by
    intro t65 t89 f81 f31 f9 f87 f60 f18 f24
    have f23 : ¬ p23 := fun h => b125 h t65
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f97 : ¬ p97 := fun h => b130 t22 h
    exact b425 t89 f81 f97 f94 t65 f31 f9 f87 f60 f18
  have b428 : p69 → (¬ p81) → (¬ p104) → False := by
    intro t69 f81 f104
    have f78 : ¬ p78 := fun h => b234 t69 h
    have f105 : ¬ p105 := fun h => b237 t69 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f76 : ¬ p76 := fun h => b256 h t121
    have f79 : ¬ p79 := fun h => b262 h t103
    have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
    have t80 : p80 := Classical.byContradiction (fun h => b26 f79 h f81)
    exact b254 t77 t80
  have b429 : p67 → (¬ p10) → (¬ p104) → (¬ p57) → False := by
    intro t67 f10 f104 f57
    have f55 : ¬ p55 := fun h => b211 h t67
    have f103 : ¬ p103 := fun h => b235 t67 h
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    have t105 : p105 := Classical.byContradiction (fun h => b34 f103 f104 h)
    have f11 : ¬ p11 := fun h => b86 h t56
    have f12 : ¬ p12 := fun h => b93 h t105
    exact b3 f10 f11 f12
  have b430 : p33 → (¬ p10) → (¬ p81) → (¬ p64) → (¬ p31) → (¬ p87) → (¬ p60) → (¬ p18) → (¬ p132) → (¬ p4) → (¬ p90) → False := by
    intro t33 f10 f81 f64 f31 f87 f60 f18 f132 f4 f90
    have f9 : ¬ p9 := fun h => b75 h t33
    have f24 : ¬ p24 := fun h => b123 h t33
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t89 : p89 := Classical.byContradiction (fun h => b426 h f31 f132 f4 f18 f87 f10 f60 f9 f90)
    have f65 : ¬ p65 := fun h => b427 h t89 f81 f31 f9 f87 f60 f18 f24
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f17 : ¬ p17 := fun h => b113 h t89
    have f52 : ¬ p52 := fun h => b205 h t121
    have f57 : ¬ p57 := fun h => b210 h t66
    have f59 : ¬ p59 := fun h => b221 h t89
    have f70 : ¬ p70 := fun h => b244 h t121
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f7 : ¬ p7 := fun h => b70 h t16
    have f85 : ¬ p85 := fun h => b217 t58 h
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have t86 : p86 := Classical.byContradiction (fun h => b28 f85 h f87)
    have f95 : ¬ p95 := fun h => b80 t8 h
    have f104 : ¬ p104 := fun h => b269 t86 h
    have f69 : ¬ p69 := fun h => b428 h f81 f104
    have f67 : ¬ p67 := fun h => b429 h f10 f104 f57
    have t68 : p68 := Classical.byContradiction (fun h => b22 f67 h f69)
    have f53 : ¬ p53 := fun h => b200 h t68
    have f56 : ¬ p56 := fun h => b212 h t68
    have t54 : p54 := Classical.byContradiction (fun h => b17 f52 f53 h)
    have t55 : p55 := Classical.byContradiction (fun h => b18 h f56 f57)
    have f99 : ¬ p99 := fun h => b204 t54 h
    have f97 : ¬ p97 := fun h => b214 t55 h
    have t98 : p98 := Classical.byContradiction (fun h => b32 f97 h f99)
    have f23 : ¬ p23 := fun h => b131 h t98
    have f71 : ¬ p71 := fun h => b242 h t98
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f96 : ¬ p96 := fun h => b240 t72 h
    exact b31 f94 f95 f96
  have b431 : p130 → (¬ p132) → (¬ p87) → (¬ p10) → (¬ p60) → (¬ p4) → (¬ p18) → (¬ p81) → (¬ p64) → (¬ p107) → False := by
    intro t130 f132 f87 f10 f60 f4 f18 f81 f64 f107
    have f31 : ¬ p31 := fun h => b154 h t130
    have f106 : ¬ p106 := fun h => b289 h t130
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f90 : ¬ p90 := fun h => b276 h t108
    have f33 : ¬ p33 := fun h => b430 h f10 f81 f64 f31 f87 f60 f18 f132 f4 f90
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f89 : ¬ p89 := fun h => b152 t32 h
    have t9 : p9 := Classical.byContradiction (fun h => b426 f89 f31 f132 f4 f18 f87 f10 f60 h f90)
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f96 : ¬ p96 := fun h => b81 t9 h
    have f58 : ¬ p58 := fun h => b220 h t88
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f11 : ¬ p11 := fun h => b89 h t59
    have f86 : ¬ p86 := fun h => b218 t59 h
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have f57 : ¬ p57 := fun h => b87 t12 h
    have f105 : ¬ p105 := fun h => b93 t12 h
    have f103 : ¬ p103 := fun h => b268 t85 h
    have t68 : p68 := Classical.byContradiction (fun h => b371 t9 f132 f31 f57 h f96)
    have t104 : p104 := Classical.byContradiction (fun h => b34 f103 h f105)
    exact b236 t68 t104
  have b432 : p68 → (¬ p98) → (¬ p57) → False := by
    intro t68 f98 f57
    have f53 : ¬ p53 := fun h => b200 h t68
    have f56 : ¬ p56 := fun h => b212 h t68
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t55 : p55 := Classical.byContradiction (fun h => b18 h f56 f57)
    have f52 : ¬ p52 := fun h => b205 h t121
    have f97 : ¬ p97 := fun h => b214 t55 h
    have t54 : p54 := Classical.byContradiction (fun h => b17 f52 f53 h)
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    exact b204 t54 t99
  have b433 : (¬ p104) → (¬ p68) → (¬ p10) → (¬ p57) → (¬ p81) → False := by
    intro f104 f68 f10 f57 f81
    have f69 : ¬ p69 := fun h => b428 h f81 f104
    have f67 : ¬ p67 := fun h => b429 h f10 f104 f57
    exact b22 f67 f68 f69
  have b434 : p31 → (¬ p60) → (¬ p132) → (¬ p87) → (¬ p10) → (¬ p57) → (¬ p81) → (¬ p24) → False := by
    intro t31 f60 f132 f87 f10 f57 f81 f24
    have f22 : ¬ p22 := fun h => b121 h t31
    have t23 : p23 := Classical.byContradiction (fun h => b7 f22 h f24)
    have f98 : ¬ p98 := fun h => b131 t23 h
    have f68 : ¬ p68 := fun h => b432 h f98 f57
    have t104 : p104 := Classical.byContradiction (fun h => b433 h f68 f10 f57 f81)
    have f86 : ¬ p86 := fun h => b269 h t104
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have f58 : ¬ p58 := fun h => b217 h t85
    have f106 : ¬ p106 := fun h => b271 t85 h
    have t89 : p89 := Classical.byContradiction (fun h => b335 t31 f106 f132 h)
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    exact b221 t59 t89
  have b435 : p34 → (¬ p81) → (¬ p87) → (¬ p60) → (¬ p18) → (¬ p4) → (¬ p107) → (¬ p116) → False := by
    intro t34 f81 f87 f60 f18 f4 f107 f116
    have f10 : ¬ p10 := fun h => b82 h t34
    have f64 : ¬ p64 := fun h => b160 t34 h
    have f115 : ¬ p115 := fun h => b163 t34 h
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f132 : ¬ p132 := fun h => b306 t117 h
    have f130 : ¬ p130 := fun h => b431 h f132 f87 f10 f60 f4 f18 f81 f64 f107
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f32 : ¬ p32 := fun h => b155 h t131
    have f65 : ¬ p65 := fun h => b230 h t131
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f24 : ¬ p24 := fun h => b126 h t66
    have f57 : ¬ p57 := fun h => b210 h t66
    have f31 : ¬ p31 := fun h => b434 h f60 f132 f87 f10 f57 f81 f24
    have t33 : p33 := Classical.byContradiction (fun h => b10 f31 f32 h)
    have f90 : ¬ p90 := fun h => b153 t33 h
    exact b430 t33 f10 f81 f64 f31 f87 f60 f18 f132 f4 f90
  have b436 : p130 → (¬ p60) → (¬ p4) → (¬ p18) → (¬ p132) → (¬ p65) → (¬ p87) → (¬ p81) → (¬ p107) → False := by
    intro t130 f60 f4 f18 f132 f65 f87 f81 f107
    have f31 : ¬ p31 := fun h => b154 h t130
    have f64 : ¬ p64 := fun h => b229 h t130
    have t10 : p10 := Classical.byContradiction (fun h => b431 t130 f132 f87 h f60 f4 f18 f81 f64 f107)
    have f55 : ¬ p55 := fun h => b85 t10 h
    have f58 : ¬ p58 := fun h => b88 t10 h
    have f9 : ¬ p9 := fun h => b337 h f55 f65 f132 f31
    have f95 : ¬ p95 := fun h => b340 h f31 f132 f65 f55
    have t89 : p89 := Classical.byContradiction (fun h => b366 f9 f95 f4 f18 f31 h)
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    exact b221 t59 t89
  have b437 : p31 → (¬ p87) → (¬ p132) → (¬ p60) → (¬ p57) → (¬ p81) → (¬ p24) → False := by
    intro t31 f87 f132 f60 f57 f81 f24
    have t10 : p10 := Classical.byContradiction (fun h => b434 t31 f60 f132 f87 h f57 f81 f24)
    have f58 : ¬ p58 := fun h => b88 t10 h
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f86 : ¬ p86 := fun h => b218 t59 h
    have f89 : ¬ p89 := fun h => b221 t59 h
    have t106 : p106 := Classical.byContradiction (fun h => b335 t31 h f132 f89)
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    exact b271 t85 t106
  have b438 : p58 → (¬ p57) → (¬ p81) → (¬ p87) → p33 → (¬ p31) → (¬ p60) → (¬ p18) → (¬ p132) → (¬ p4) → (¬ p90) → False := by
    intro t58 f57 f81 f87 t33 f31 f60 f18 f132 f4 f90
    have f10 : ¬ p10 := fun h => b88 h t58
    have f85 : ¬ p85 := fun h => b217 t58 h
    have t64 : p64 := Classical.byContradiction (fun h => b430 t33 f10 f81 h f31 f87 f60 f18 f132 f4 f90)
    have t86 : p86 := Classical.byContradiction (fun h => b28 f85 h f87)
    have f55 : ¬ p55 := fun h => b208 h t64
    have f104 : ¬ p104 := fun h => b269 t86 h
    have t68 : p68 := Classical.byContradiction (fun h => b433 f104 h f10 f57 f81)
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    exact b212 t56 t68
  have b439 : p66 → (¬ p65) → (¬ p4) → (¬ p18) → (¬ p87) → (¬ p60) → (¬ p81) → (¬ p107) → False := by
    intro t66 f65 f4 f18 f87 f60 f81 f107
    have f24 : ¬ p24 := fun h => b126 h t66
    have f57 : ¬ p57 := fun h => b210 h t66
    have f132 : ¬ p132 := fun h => b231 t66 h
    have f130 : ¬ p130 := fun h => b436 h f60 f4 f18 f132 f65 f87 f81 f107
    have f31 : ¬ p31 := fun h => b437 h f87 f132 f60 f57 f81 f24
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f32 : ¬ p32 := fun h => b155 h t131
    have t33 : p33 := Classical.byContradiction (fun h => b10 f31 f32 h)
    have f9 : ¬ p9 := fun h => b75 h t33
    have f90 : ¬ p90 := fun h => b153 t33 h
    have f58 : ¬ p58 := fun h => b438 h f57 f81 f87 t33 f31 f60 f18 f132 f4 f90
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have f89 : ¬ p89 := fun h => b221 t59 h
    have t95 : p95 := Classical.byContradiction (fun h => b366 f9 h f4 f18 f31 f89)
    have t10 : p10 := Classical.byContradiction (fun h => b426 f89 f31 f132 f4 f18 f87 h f60 f9 f90)
    have f55 : ¬ p55 := fun h => b85 t10 h
    exact b340 t95 f31 f132 f65 f55
  have b440 : p86 → (¬ p55) → (¬ p81) → (¬ p11) → (¬ p60) → False := by
    intro t86 f55 f81 f11 f60
    have f59 : ¬ p59 := fun h => b218 h t86
    have f104 : ¬ p104 := fun h => b269 t86 h
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f10 : ¬ p10 := fun h => b88 h t58
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have f57 : ¬ p57 := fun h => b87 t12 h
    have t68 : p68 := Classical.byContradiction (fun h => b433 f104 h f10 f57 f81)
    have t56 : p56 := Classical.byContradiction (fun h => b18 f55 h f57)
    exact b212 t56 t68
  have b441 : p45 → (¬ p4) → (¬ p18) → (¬ p107) → (¬ p87) → (¬ p81) → (¬ p116) → False := by
    intro t45 f4 f18 f107 f87 f81 f116
    have f36 : ¬ p36 := fun h => b159 h t45
    have f60 : ¬ p60 := fun h => b183 t45 h
    have f34 : ¬ p34 := fun h => b435 h f81 f87 f60 f18 f4 f107 f116
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f11 : ¬ p11 := fun h => b83 h t35
    have f65 : ¬ p65 := fun h => b161 t35 h
    have f66 : ¬ p66 := fun h => b439 h f65 f4 f18 f87 f60 f81 f107
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f55 : ¬ p55 := fun h => b208 h t64
    have f86 : ¬ p86 := fun h => b440 h f55 f81 f11 f60
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have f58 : ¬ p58 := fun h => b217 h t85
    have f106 : ¬ p106 := fun h => b271 t85 h
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f89 : ¬ p89 := fun h => b221 t59 h
    have f132 : ¬ p132 := fun h => b291 t108 h
    have f31 : ¬ p31 := fun h => b335 h f106 f132 f89
    have f9 : ¬ p9 := fun h => b337 h f55 f65 f132 f31
    have f95 : ¬ p95 := fun h => b340 h f31 f132 f65 f55
    exact b366 f9 f95 f4 f18 f31 f89
  have b442 : p90 → (¬ p87) → (¬ p107) → (¬ p58) → False := by
    intro t90 f87 f107 f58
    have f60 : ¬ p60 := fun h => b222 h t90
    have f108 : ¬ p108 := fun h => b276 t90 h
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have t106 : p106 := Classical.byContradiction (fun h => b35 h f107 f108)
    have f86 : ¬ p86 := fun h => b218 t59 h
    have f85 : ¬ p85 := fun h => b271 h t106
    exact b28 f85 f86 f87
  have b443 : p130 → (¬ p4) → (¬ p18) → (¬ p132) → (¬ p87) → (¬ p81) → (¬ p107) → p95 → (¬ p31) → (¬ p34) → (¬ p116) → False := by
    intro t130 f4 f18 f132 f87 f81 f107 t95 f31 f34 f116
    have f115 : ¬ p115 := fun h => b304 h t130
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f36 : ¬ p36 := fun h => b165 h t117
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f11 : ¬ p11 := fun h => b83 h t35
    have f65 : ¬ p65 := fun h => b161 t35 h
    have t55 : p55 := Classical.byContradiction (fun h => b340 t95 f31 f132 f65 h)
    have t60 : p60 := Classical.byContradiction (fun h => b436 t130 h f4 f18 f132 f65 f87 f81 f107)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f12 : ¬ p12 := fun h => b90 h t60
    exact b3 f10 f11 f12
  have b444 : p33 → (¬ p34) → (¬ p89) → (¬ p31) → (¬ p132) → (¬ p4) → (¬ p18) → (¬ p87) → (¬ p90) → (¬ p81) → (¬ p107) → (¬ p116) → False := by
    intro t33 f34 f89 f31 f132 f4 f18 f87 f90 f81 f107 f116
    have f9 : ¬ p9 := fun h => b75 h t33
    have f24 : ¬ p24 := fun h => b123 h t33
    have t95 : p95 := Classical.byContradiction (fun h => b366 f9 h f4 f18 f31 f89)
    have f130 : ¬ p130 := fun h => b443 h f4 f18 f132 f87 f81 f107 t95 f31 f34 f116
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f23 : ¬ p23 := fun h => b128 h t95
    have f65 : ¬ p65 := fun h => b230 h t131
    have t55 : p55 := Classical.byContradiction (fun h => b340 t95 f31 f132 f65 h)
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f64 : ¬ p64 := fun h => b124 t22 h
    have t60 : p60 := Classical.byContradiction (fun h => b426 f89 f31 f132 f4 f18 f87 f10 h f9 f90)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f12 : ¬ p12 := fun h => b90 h t60
    have f36 : ¬ p36 := fun h => b162 h t66
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    exact b83 t11 t35
  have b445 : p113 → (¬ p4) → (¬ p87) → (¬ p81) → (¬ p107) → (¬ p116) → (¬ p127) → False := by
    intro t113 f4 f87 f81 f107 f116 f127
    have f44 : ¬ p44 := fun h => b185 h t113
    have t6 : p6 := Classical.byContradiction (fun h => b344 t113 f127 h)
    have f18 : ¬ p18 := fun h => b63 t6 h
    have f45 : ¬ p45 := fun h => b441 h f4 f18 f107 f87 f81 f116
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f34 : ¬ p34 := fun h => b157 h t43
    have f58 : ¬ p58 := fun h => b181 t43 h
    have t17 : p17 := Classical.byContradiction (fun h => b382 t113 h f45 f127)
    have f90 : ¬ p90 := fun h => b442 h f87 f107 f58
    have f89 : ¬ p89 := fun h => b113 t17 h
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f31 : ¬ p31 := fun h => b151 h t88
    have f106 : ¬ p106 := fun h => b274 t88 h
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f132 : ¬ p132 := fun h => b291 t108 h
    have f33 : ¬ p33 := fun h => b444 h f34 f89 f31 f132 f4 f18 f87 f90 f81 f107 f116
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f131 : ¬ p131 := fun h => b155 t32 h
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f115 : ¬ p115 := fun h => b304 h t130
    have f95 : ¬ p95 := fun h => b443 t130 f4 f18 f132 f87 f81 f107 h f31 f34 f116
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f36 : ¬ p36 := fun h => b165 h t117
    have t9 : p9 := Classical.byContradiction (fun h => b366 h f95 f4 f18 f31 f89)
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f11 : ¬ p11 := fun h => b83 h t35
    have f65 : ¬ p65 := fun h => b161 t35 h
    have t55 : p55 := Classical.byContradiction (fun h => b337 t9 h f65 f132 f31)
    have t60 : p60 := Classical.byContradiction (fun h => b436 t130 h f4 f18 f132 f65 f87 f81 f107)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f12 : ¬ p12 := fun h => b90 h t60
    exact b3 f10 f11 f12
  have b446 : p45 → (¬ p31) → (¬ p132) → (¬ p4) → (¬ p87) → (¬ p10) → (¬ p9) → (¬ p90) → (¬ p81) → (¬ p97) → (¬ p94) → p65 → False := by
    intro t45 f31 f132 f4 f87 f10 f9 f90 f81 f97 f94 t65
    have f18 : ¬ p18 := fun h => b111 h t45
    have f60 : ¬ p60 := fun h => b183 t45 h
    have f89 : ¬ p89 := fun h => b425 h f81 f97 f94 t65 f31 f9 f87 f60 f18
    exact b426 f89 f31 f132 f4 f18 f87 f10 f60 f9 f90
  have b447 : p95 → (¬ p14) → (¬ p9) → False := by
    intro t95 f14 f9
    have f8 : ¬ p8 := fun h => b80 h t95
    have f137 : ¬ p137 := fun h => b287 t95 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f37 : ¬ p37 := fun h => b76 t7 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t138 : p138 := Classical.byContradiction (fun h => b45 f136 f137 h)
    have f15 : ¬ p15 := fun h => b108 h t138
    have f39 : ¬ p39 := fun h => b332 h f15
    have t13 : p13 := Classical.byContradiction (fun h => b4 h f14 f15)
    have t38 : p38 := Classical.byContradiction (fun h => b12 f37 h f39)
    have f49 : ¬ p49 := fun h => b94 t13 h
    have f100 : ¬ p100 := fun h => b100 t13 h
    have f109 : ¬ p109 := fun h => b103 t13 h
    have f47 : ¬ p47 := fun h => b167 t38 h
    have f119 : ¬ p119 := fun h => b170 t38 h
    have f110 : ¬ p110 := fun h => b341 h f49 f47 f119 f39 f100
    have f74 : ¬ p74 := fun h => b354 h f109 f47 f100 f15
    have t111 : p111 := Classical.byContradiction (fun h => b36 f109 f110 h)
    have f120 : ¬ p120 := fun h => b294 t111 h
    have t118 : p118 := Classical.byContradiction (fun h => b39 h f119 f120)
    have f25 : ¬ p25 := fun h => b139 h t118
    have f73 : ¬ p73 := fun h => b250 h t118
    have t75 : p75 := Classical.byContradiction (fun h => b24 f73 f74 h)
    have f51 : ¬ p51 := fun h => b195 h t75
    have t133 : p133 := Classical.byContradiction (fun h => b329 t75 h f110 f15 f100)
    have t50 : p50 := Classical.byContradiction (fun h => b16 f49 h f51)
    have f26 : ¬ p26 := fun h => b137 h t50
    have f46 : ¬ p46 := fun h => b190 h t133
    have t27 : p27 := Classical.byContradiction (fun h => b8 f25 f26 h)
    have t48 : p48 := Classical.byContradiction (fun h => b15 f46 f47 h)
    exact b135 t27 t48
  have b448 : p104 → (¬ p59) → (¬ p87) → (¬ p10) → False := by
    intro t104 f59 f87 f10
    have f11 : ¬ p11 := fun h => b92 h t104
    have f86 : ¬ p86 := fun h => b269 h t104
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have f60 : ¬ p60 := fun h => b90 t12 h
    have f58 : ¬ p58 := fun h => b217 h t85
    exact b19 f58 f59 f60
  have b450 : p95 → (¬ p17) → (¬ p9) → False := by
    intro t95 f17 f9
    have f8 : ¬ p8 := fun h => b80 h t95
    have t14 : p14 := Classical.byContradiction (fun h => b447 t95 h f9)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f16 : ¬ p16 := fun h => b70 t7 h
    have t6 : p6 := Classical.byContradiction (fun h => b356 t14 h)
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    exact b63 t6 t18
  have b451 : p65 → (¬ p9) → (¬ p81) → (¬ p87) → (¬ p43) → (¬ p31) → (¬ p132) → (¬ p4) → (¬ p90) → (¬ p36) → (¬ p24) → False := by
    intro t65 f9 f81 f87 f43 f31 f132 f4 f90 f36 f24
    have f23 : ¬ p23 := fun h => b125 h t65
    have f35 : ¬ p35 := fun h => b161 h t65
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f10 : ¬ p10 := fun h => b82 h t34
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f97 : ¬ p97 := fun h => b130 t22 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have f45 : ¬ p45 := fun h => b446 h f31 f132 f4 f87 f10 f9 f90 f81 f97 f94 t65
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f17 : ¬ p17 := fun h => b110 h t44
    have f59 : ¬ p59 := fun h => b182 t44 h
    have f104 : ¬ p104 := fun h => b448 h f59 f87 f10
    have f95 : ¬ p95 := fun h => b450 h f17 f9
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f72 : ¬ p72 := fun h => b240 h t96
    have t55 : p55 := Classical.byContradiction (fun h => b357 t96 t65 h)
    have f69 : ¬ p69 := fun h => b428 h f81 f104
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f67 : ¬ p67 := fun h => b211 t55 h
    have f98 : ¬ p98 := fun h => b242 t71 h
    have t68 : p68 := Classical.byContradiction (fun h => b22 f67 h f69)
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    have f57 : ¬ p57 := fun h => b216 h t99
    exact b432 t68 f98 f57
  have b452 : p45 → p130 → (¬ p4) → (¬ p132) → (¬ p65) → (¬ p87) → (¬ p81) → (¬ p107) → False := by
    intro t45 t130 f4 f132 f65 f87 f81 f107
    have f18 : ¬ p18 := fun h => b111 h t45
    have f60 : ¬ p60 := fun h => b183 t45 h
    exact b436 t130 f60 f4 f18 f132 f65 f87 f81 f107
  have b453 : p33 → (¬ p81) → (¬ p87) → (¬ p36) → (¬ p113) → (¬ p115) → (¬ p43) → p130 → (¬ p4) → (¬ p132) → (¬ p107) → (¬ p64) → (¬ p31) → (¬ p90) → False := by
    intro t33 f81 f87 f36 f113 f115 f43 t130 f4 f132 f107 f64 f31 f90
    have f9 : ¬ p9 := fun h => b75 h t33
    have f24 : ¬ p24 := fun h => b123 h t33
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f65 : ¬ p65 := fun h => b451 h f9 f81 f87 f43 f31 f132 f4 f90 f36 f24
    have f45 : ¬ p45 := fun h => b452 h t130 f4 f132 f65 f87 f81 f107
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f17 : ¬ p17 := fun h => b110 h t44
    have f59 : ¬ p59 := fun h => b182 t44 h
    have f57 : ¬ p57 := fun h => b210 h t66
    have f70 : ¬ p70 := fun h => b244 h t121
    have t34 : p34 := Classical.byContradiction (fun h => b378 f36 f113 f45 f115 h)
    have f95 : ¬ p95 := fun h => b450 h f17 f9
    have f10 : ¬ p10 := fun h => b82 h t34
    have f104 : ¬ p104 := fun h => b448 h f59 f87 f10
    have t68 : p68 := Classical.byContradiction (fun h => b433 f104 h f10 f57 f81)
    have t98 : p98 := Classical.byContradiction (fun h => b432 t68 h f57)
    have f23 : ¬ p23 := fun h => b131 h t98
    have f71 : ¬ p71 := fun h => b242 h t98
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f96 : ¬ p96 := fun h => b240 t72 h
    exact b31 f94 f95 f96
  have b454 : p45 → p130 → (¬ p132) → (¬ p87) → (¬ p10) → (¬ p4) → (¬ p81) → (¬ p64) → (¬ p107) → False := by
    intro t45 t130 f132 f87 f10 f4 f81 f64 f107
    have f18 : ¬ p18 := fun h => b111 h t45
    have f60 : ¬ p60 := fun h => b183 t45 h
    exact b431 t130 f132 f87 f10 f60 f4 f18 f81 f64 f107
  have b455 : p65 → (¬ p8) → (¬ p81) → (¬ p87) → (¬ p43) → (¬ p31) → (¬ p132) → (¬ p4) → (¬ p90) → (¬ p36) → (¬ p16) → p130 → (¬ p64) → (¬ p107) → False := by
    intro t65 f8 f81 f87 f43 f31 f132 f4 f90 f36 f16 t130 f64 f107
    have f35 : ¬ p35 := fun h => b161 h t65
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f10 : ¬ p10 := fun h => b82 h t34
    have f45 : ¬ p45 := fun h => b454 h t130 f132 f87 f10 f4 f81 f64 f107
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f17 : ¬ p17 := fun h => b110 h t44
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have f6 : ¬ p6 := fun h => b63 h t18
    have f9 : ¬ p9 := fun h => b72 h t18
    have f14 : ¬ p14 := fun h => b356 h f6
    have f95 : ¬ p95 := fun h => b447 h f14 f9
    have t24 : p24 := Classical.byContradiction (fun h => b451 t65 f9 f81 f87 f43 f31 f132 f4 f90 f36 h)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f94 : ¬ p94 := fun h => b79 t7 h
    have f96 : ¬ p96 := fun h => b129 t24 h
    exact b31 f94 f95 f96
  have b456 : p130 → (¬ p81) → (¬ p87) → (¬ p36) → (¬ p113) → (¬ p115) → (¬ p43) → (¬ p4) → (¬ p132) → (¬ p107) → False := by
    intro t130 f81 f87 f36 f113 f115 f43 f4 f132 f107
    have f31 : ¬ p31 := fun h => b154 h t130
    have f64 : ¬ p64 := fun h => b229 h t130
    have f106 : ¬ p106 := fun h => b289 h t130
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f70 : ¬ p70 := fun h => b244 h t121
    have f90 : ¬ p90 := fun h => b276 h t108
    have f33 : ¬ p33 := fun h => b453 h f81 f87 f36 f113 f115 f43 t130 f4 f132 f107 f64 f31 f90
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f23 : ¬ p23 := fun h => b122 h t32
    have f89 : ¬ p89 := fun h => b152 t32 h
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f16 : ¬ p16 := fun h => b112 h t88
    have f65 : ¬ p65 := fun h => b455 h f8 f81 f87 f43 f31 f132 f4 f90 f36 f16 t130 f64 f107
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f24 : ¬ p24 := fun h => b126 h t66
    have f57 : ¬ p57 := fun h => b210 h t66
    have f45 : ¬ p45 := fun h => b452 h t130 f4 f132 f65 f87 f81 f107
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f17 : ¬ p17 := fun h => b110 h t44
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f59 : ¬ p59 := fun h => b182 t44 h
    have t34 : p34 := Classical.byContradiction (fun h => b378 f36 f113 f45 f115 h)
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have f6 : ¬ p6 := fun h => b63 h t18
    have f9 : ¬ p9 := fun h => b72 h t18
    have f10 : ¬ p10 := fun h => b82 h t34
    have f14 : ¬ p14 := fun h => b356 h f6
    have f95 : ¬ p95 := fun h => b447 h f14 f9
    have f104 : ¬ p104 := fun h => b448 h f59 f87 f10
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f72 : ¬ p72 := fun h => b240 h t96
    have t68 : p68 := Classical.byContradiction (fun h => b433 f104 h f10 f57 f81)
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f98 : ¬ p98 := fun h => b242 t71 h
    exact b432 t68 f98 f57
  have b457 : p45 → (¬ p4) → (¬ p107) → (¬ p87) → (¬ p81) → (¬ p116) → False := by
    intro t45 f4 f107 f87 f81 f116
    have f18 : ¬ p18 := fun h => b111 h t45
    exact b441 t45 f4 f18 f107 f87 f81 f116
  have b458 : p92 → (¬ p81) → (¬ p87) → (¬ p127) → False := by
    intro t92 f81 f87 f127
    have f107 : ¬ p107 := fun h => b278 t92 h
    have f116 : ¬ p116 := fun h => b281 t92 h
    have f128 : ¬ p128 := fun h => b284 t92 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have t129 : p129 := Classical.byContradiction (fun h => b42 f127 f128 h)
    have f125 : ¬ p125 := fun h => b119 t20 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have f114 : ¬ p114 := fun h => b303 h t129
    have f126 : ¬ p126 := fun h => b312 h t129
    have t124 : p124 := Classical.byContradiction (fun h => b41 h f125 f126)
    have f4 : ¬ p4 := fun h => b67 h t124
    have f113 : ¬ p113 := fun h => b445 h f4 f87 f81 f107 f116 f127
    have f45 : ¬ p45 := fun h => b457 h f4 f107 f87 f81 f116
    have t112 : p112 := Classical.byContradiction (fun h => b37 h f113 f114)
    have f43 : ¬ p43 := fun h => b184 h t112
    have f115 : ¬ p115 := fun h => b298 t112 h
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f17 : ¬ p17 := fun h => b110 h t44
    have f36 : ¬ p36 := fun h => b165 h t117
    have f59 : ¬ p59 := fun h => b182 t44 h
    have f132 : ¬ p132 := fun h => b306 t117 h
    have t34 : p34 := Classical.byContradiction (fun h => b378 f36 f113 f45 f115 h)
    have f130 : ¬ p130 := fun h => b456 h f81 f87 f36 f113 f115 f43 f4 f132 f107
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f10 : ¬ p10 := fun h => b82 h t34
    have f32 : ¬ p32 := fun h => b155 h t131
    have f64 : ¬ p64 := fun h => b160 t34 h
    have f65 : ¬ p65 := fun h => b230 h t131
    have f104 : ¬ p104 := fun h => b448 h f59 f87 f10
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f24 : ¬ p24 := fun h => b126 h t66
    have f57 : ¬ p57 := fun h => b210 h t66
    have t68 : p68 := Classical.byContradiction (fun h => b433 f104 h f10 f57 f81)
    have t98 : p98 := Classical.byContradiction (fun h => b432 t68 h f57)
    have f23 : ¬ p23 := fun h => b131 h t98
    have f71 : ¬ p71 := fun h => b242 h t98
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have f31 : ¬ p31 := fun h => b121 t22 h
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f96 : ¬ p96 := fun h => b240 t72 h
    have t33 : p33 := Classical.byContradiction (fun h => b10 f31 f32 h)
    have t95 : p95 := Classical.byContradiction (fun h => b31 f94 h f96)
    have f9 : ¬ p9 := fun h => b75 h t33
    exact b450 t95 f17 f9
  have b459 : (¬ p86) → (¬ p87) → (¬ p92) → (¬ p127) → False := by
    intro f86 f87 f92 f127
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have f103 : ¬ p103 := fun h => b268 t85 h
    exact b389 t85 f103 f92 f127
  have b460 : p95 → (¬ p92) → (¬ p127) → (¬ p106) → (¬ p59) → (¬ p90) → (¬ p9) → False := by
    intro t95 f92 f127 f106 f59 f90 f9
    have f8 : ¬ p8 := fun h => b80 h t95
    have t14 : p14 := Classical.byContradiction (fun h => b447 t95 h f9)
    have t17 : p17 := Classical.byContradiction (fun h => b450 t95 h f9)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f16 : ¬ p16 := fun h => b70 t7 h
    have f89 : ¬ p89 := fun h => b113 t17 h
    have t6 : p6 := Classical.byContradiction (fun h => b356 t14 h)
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f58 : ¬ p58 := fun h => b220 h t88
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f12 : ¬ p12 := fun h => b90 h t60
    have f45 : ¬ p45 := fun h => b183 h t60
    exact b387 t6 f92 f127 f45 f12 f106 f89 f16
  have b461 : p65 → (¬ p95) → (¬ p69) → (¬ p24) → (¬ p31) → (¬ p9) → False := by
    intro t65 f95 f69 f24 f31 f9
    have f23 : ¬ p23 := fun h => b125 h t65
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t55 : p55 := Classical.byContradiction (fun h => b358 t65 f31 f9 f95 h)
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f97 : ¬ p97 := fun h => b130 t22 h
    have f52 : ¬ p52 := fun h => b205 h t121
    have f67 : ¬ p67 := fun h => b211 t55 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have t68 : p68 := Classical.byContradiction (fun h => b22 f67 h f69)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f53 : ¬ p53 := fun h => b200 h t68
    have f72 : ¬ p72 := fun h => b240 h t96
    have t54 : p54 := Classical.byContradiction (fun h => b17 f52 f53 h)
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f99 : ¬ p99 := fun h => b204 t54 h
    have f98 : ¬ p98 := fun h => b242 t71 h
    exact b32 f97 f98 f99
  have b462 : p10 → (¬ p127) → (¬ p106) → (¬ p92) → (¬ p59) → (¬ p36) → False := by
    intro t10 f127 f106 f92 f59 f36
    have f34 : ¬ p34 := fun h => b82 t10 h
    have f55 : ¬ p55 := fun h => b85 t10 h
    have f58 : ¬ p58 := fun h => b88 t10 h
    have f103 : ¬ p103 := fun h => b91 t10 h
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f12 : ¬ p12 := fun h => b90 h t60
    have f44 : ¬ p44 := fun h => b158 t35 h
    have f45 : ¬ p45 := fun h => b183 h t60
    have t89 : p89 := Classical.byContradiction (fun h => b348 t35 f127 f92 h f55 f106 f44)
    exact b383 t89 f45 f103 f12 f127 f106 f92
  have b463 : p33 → (¬ p104) → (¬ p81) → (¬ p127) → (¬ p106) → (¬ p92) → (¬ p59) → (¬ p64) → (¬ p69) → (¬ p31) → (¬ p90) → False := by
    intro t33 f104 f81 f127 f106 f92 f59 f64 f69 f31 f90
    have f9 : ¬ p9 := fun h => b75 h t33
    have f24 : ¬ p24 := fun h => b123 h t33
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f95 : ¬ p95 := fun h => b460 h f92 f127 f106 f59 f90 f9
    have f65 : ¬ p65 := fun h => b461 h f95 f69 f24 f31 f9
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f36 : ¬ p36 := fun h => b162 h t66
    have f57 : ¬ p57 := fun h => b210 h t66
    have f70 : ¬ p70 := fun h => b244 h t121
    have f10 : ¬ p10 := fun h => b462 h f127 f106 f92 f59 f36
    have t68 : p68 := Classical.byContradiction (fun h => b433 f104 h f10 f57 f81)
    have t98 : p98 := Classical.byContradiction (fun h => b432 t68 h f57)
    have f23 : ¬ p23 := fun h => b131 h t98
    have f71 : ¬ p71 := fun h => b242 h t98
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f96 : ¬ p96 := fun h => b240 t72 h
    exact b31 f94 f95 f96
  have b464 : p130 → (¬ p69) → (¬ p106) → (¬ p92) → (¬ p127) → (¬ p59) → (¬ p90) → (¬ p104) → (¬ p81) → False := by
    intro t130 f69 f106 f92 f127 f59 f90 f104 f81
    have f31 : ¬ p31 := fun h => b154 h t130
    have f64 : ¬ p64 := fun h => b229 h t130
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f33 : ¬ p33 := fun h => b463 h f104 f81 f127 f106 f92 f59 f64 f69 f31 f90
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f89 : ¬ p89 := fun h => b152 t32 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f16 : ¬ p16 := fun h => b112 h t88
    have f58 : ¬ p58 := fun h => b220 h t88
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f12 : ¬ p12 := fun h => b90 h t60
    have f45 : ¬ p45 := fun h => b183 h t60
    have f9 : ¬ p9 := fun h => b386 h f92 f127 f45 f12 f106 f89 f16
    have f6 : ¬ p6 := fun h => b387 h f92 f127 f45 f12 f106 f89 f16
    have f95 : ¬ p95 := fun h => b460 h f92 f127 f106 f59 f90 f9
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f94 : ¬ p94 := fun h => b79 t7 h
    have f113 : ¬ p113 := fun h => b344 h f127 f6
    have t103 : p103 := Classical.byContradiction (fun h => b388 f95 h f12 f106 f92 f113 f45 f94 t7 f33)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    have f24 : ¬ p24 := fun h => b129 h t96
    have f67 : ¬ p67 := fun h => b235 h t103
    have f72 : ¬ p72 := fun h => b240 h t96
    have f65 : ¬ p65 := fun h => b461 h f95 f69 f24 f31 f9
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have t68 : p68 := Classical.byContradiction (fun h => b22 f67 h f69)
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f57 : ¬ p57 := fun h => b210 h t66
    have f98 : ¬ p98 := fun h => b242 t71 h
    exact b432 t68 f98 f57
  have b465 : p64 → (¬ p10) → p86 → (¬ p81) → (¬ p36) → False := by
    intro t64 f10 t86 f81 f36
    have f34 : ¬ p34 := fun h => b160 h t64
    have f55 : ¬ p55 := fun h => b208 h t64
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f11 : ¬ p11 := fun h => b83 h t35
    have t60 : p60 := Classical.byContradiction (fun h => b440 t86 f55 f81 f11 h)
    have t12 : p12 := Classical.byContradiction (fun h => b3 f10 f11 h)
    exact b90 t12 t60
  have b466 : p1 → False := by
    intro t1
    have f40 : ¬ p40 := fun h => b49 t1 h
    have f127 : ¬ p127 := fun h => b55 t1 h
    have f41 : ¬ p41 := fun h => b424 h f127
    have t42 : p42 := Classical.byContradiction (fun h => b13 f40 f41 h)
    have f81 : ¬ p81 := fun h => b174 t42 h
    have f87 : ¬ p87 := fun h => b177 t42 h
    have f93 : ¬ p93 := fun h => b180 t42 h
    have f92 : ¬ p92 := fun h => b458 h f81 f87 f127
    have t86 : p86 := Classical.byContradiction (fun h => b459 h f87 f92 f127)
    have t91 : p91 := Classical.byContradiction (fun h => b30 h f92 f93)
    have f59 : ¬ p59 := fun h => b218 h t86
    have f104 : ¬ p104 := fun h => b269 t86 h
    have f107 : ¬ p107 := fun h => b272 t86 h
    have f106 : ¬ p106 := fun h => b277 t91 h
    have f115 : ¬ p115 := fun h => b280 t91 h
    have f69 : ¬ p69 := fun h => b428 h f81 f104
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f90 : ¬ p90 := fun h => b276 h t108
    have f132 : ¬ p132 := fun h => b291 t108 h
    have f130 : ¬ p130 := fun h => b464 h f69 f106 f92 f127 f59 f90 f104 f81
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f32 : ¬ p32 := fun h => b155 h t131
    have f65 : ¬ p65 := fun h => b230 h t131
    have f116 : ¬ p116 := fun h => b305 h t131
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f36 : ¬ p36 := fun h => b165 h t117
    have f10 : ¬ p10 := fun h => b462 h f127 f106 f92 f59 f36
    have f64 : ¬ p64 := fun h => b465 h f10 t86 f81 f36
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f24 : ¬ p24 := fun h => b126 h t66
    have f57 : ¬ p57 := fun h => b210 h t66
    have t68 : p68 := Classical.byContradiction (fun h => b433 f104 h f10 f57 f81)
    have t98 : p98 := Classical.byContradiction (fun h => b432 t68 h f57)
    have f23 : ¬ p23 := fun h => b131 h t98
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f31 : ¬ p31 := fun h => b121 t22 h
    have f33 : ¬ p33 := fun h => b463 h f104 f81 f127 f106 f92 f59 f64 f69 f31 f90
    exact b10 f31 f32 f33
  have b467 : p86 → (¬ p55) → (¬ p12) → False := by
    intro t86 f55 f12
    have f41 : ¬ p41 := fun h => b176 h t86
    have f104 : ¬ p104 := fun h => b269 t86 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f2 : ¬ p2 := fun h => b47 h t20
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have f78 : ¬ p78 := fun h => b255 h t81
    have f105 : ¬ p105 := fun h => b264 t81 h
    have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f10 : ¬ p10 := fun h => b91 h t103
    have f68 : ¬ p68 := fun h => b233 h t77
    have f67 : ¬ p67 := fun h => b235 h t103
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t69 : p69 := Classical.byContradiction (fun h => b22 f67 f68 h)
    have f56 : ¬ p56 := fun h => b86 t11 h
    have f57 : ¬ p57 := fun h => b213 h t69
    exact b18 f55 f56 f57
  have b468 : p85 → (¬ p91) → (¬ p107) → False := by
    intro t85 f91 f107
    have f40 : ¬ p40 := fun h => b175 h t85
    have f106 : ¬ p106 := fun h => b271 t85 h
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f93 : ¬ p93 := fun h => b279 h t108
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t92 : p92 := Classical.byContradiction (fun h => b30 f91 h f93)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f41 : ¬ p41 := fun h => b179 h t92
    exact b13 f40 f41 f42
  have b469 : p89 → (¬ p91) → (¬ p24) → (¬ p34) → (¬ p58) → False := by
    intro t89 f91 f24 f34 f58
    have f32 : ¬ p32 := fun h => b152 h t89
    have f59 : ¬ p59 := fun h => b221 h t89
    have f107 : ¬ p107 := fun h => b275 t89 h
    have f85 : ¬ p85 := fun h => b468 h f91 f107
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f12 : ¬ p12 := fun h => b90 h t60
    have f87 : ¬ p87 := fun h => b219 t60 h
    have t86 : p86 := Classical.byContradiction (fun h => b28 f85 h f87)
    have t55 : p55 := Classical.byContradiction (fun h => b467 t86 h f12)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f64 : ¬ p64 := fun h => b208 t55 h
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have f35 : ¬ p35 := fun h => b83 t11 h
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have f66 : ¬ p66 := fun h => b162 t36 h
    have f117 : ¬ p117 := fun h => b165 t36 h
    have t65 : p65 := Classical.byContradiction (fun h => b21 f64 h f66)
    have f23 : ¬ p23 := fun h => b125 h t65
    have f131 : ¬ p131 := fun h => b230 t65 h
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f31 : ¬ p31 := fun h => b121 t22 h
    have t33 : p33 := Classical.byContradiction (fun h => b10 f31 f32 h)
    have f132 : ¬ p132 := fun h => b156 t33 h
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f106 : ¬ p106 := fun h => b289 h t130
    have f115 : ¬ p115 := fun h => b304 h t130
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f93 : ¬ p93 := fun h => b279 h t108
    have f92 : ¬ p92 := fun h => b281 h t116
    exact b30 f91 f92 f93
  have b470 : p65 → (¬ p106) → (¬ p91) → (¬ p89) → (¬ p95) → (¬ p24) → (¬ p16) → (¬ p115) → (¬ p98) → (¬ p34) → (¬ p31) → (¬ p9) → False := by
    intro t65 f106 f91 f89 f95 f24 f16 f115 f98 f34 f31 f9
    have f35 : ¬ p35 := fun h => b161 h t65
    have t55 : p55 := Classical.byContradiction (fun h => b352 t65 f98 h f24)
    have t69 : p69 := Classical.byContradiction (fun h => b461 t65 f95 h f24 f31 f9)
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have f12 : ¬ p12 := fun h => b84 h t36
    have f10 : ¬ p10 := fun h => b85 h t55
    have f117 : ¬ p117 := fun h => b165 t36 h
    have f57 : ¬ p57 := fun h => b213 h t69
    have f68 : ¬ p68 := fun h => b432 h f98 f57
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f92 : ¬ p92 := fun h => b281 h t116
    have f113 : ¬ p113 := fun h => b299 h t116
    have t103 : p103 := Classical.byContradiction (fun h => b376 t55 h f68 f12)
    have t60 : p60 := Classical.byContradiction (fun h => b408 f113 t65 f89 f95 f24 f16 h f10)
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f87 : ¬ p87 := fun h => b219 t60 h
    have f85 : ¬ p85 := fun h => b268 h t103
    have f108 : ¬ p108 := fun h => b279 t93 h
    have t86 : p86 := Classical.byContradiction (fun h => b28 f85 h f87)
    have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
    exact b272 t86 t107
  have b471 : p130 → (¬ p58) → (¬ p106) → (¬ p91) → (¬ p34) → (¬ p89) → (¬ p95) → (¬ p24) → (¬ p16) → (¬ p98) → (¬ p31) → (¬ p9) → False := by
    intro t130 f58 f106 f91 f34 f89 f95 f24 f16 f98 f31 f9
    have f64 : ¬ p64 := fun h => b229 h t130
    have f115 : ¬ p115 := fun h => b304 h t130
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f65 : ¬ p65 := fun h => b470 h f106 f91 f89 f95 f24 f16 f115 f98 f34 f31 f9
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f36 : ¬ p36 := fun h => b162 h t66
    have f82 : ¬ p82 := fun h => b265 h t121
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f11 : ¬ p11 := fun h => b83 h t35
    have f116 : ¬ p116 := fun h => b164 t35 h
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f80 : ¬ p80 := fun h => b260 h t83
    have f93 : ¬ p93 := fun h => b282 h t117
    have t92 : p92 := Classical.byContradiction (fun h => b30 f91 h f93)
    have f41 : ¬ p41 := fun h => b179 h t92
    have f107 : ¬ p107 := fun h => b278 t92 h
    have f85 : ¬ p85 := fun h => b468 h f91 f107
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f87 : ¬ p87 := fun h => b273 h t108
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have t86 : p86 := Classical.byContradiction (fun h => b28 f85 h f87)
    have f59 : ¬ p59 := fun h => b218 h t86
    have f105 : ¬ p105 := fun h => b264 t81 h
    have f104 : ¬ p104 := fun h => b269 t86 h
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f12 : ¬ p12 := fun h => b90 h t60
    have f10 : ¬ p10 := fun h => b91 h t103
    exact b3 f10 f11 f12
  have b472 : p131 → (¬ p34) → (¬ p58) → (¬ p106) → (¬ p91) → False := by
    intro t131 f34 f58 f106 f91
    have f65 : ¬ p65 := fun h => b230 h t131
    have f107 : ¬ p107 := fun h => b290 h t131
    have f85 : ¬ p85 := fun h => b468 h f91 f107
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f87 : ¬ p87 := fun h => b273 h t108
    have t86 : p86 := Classical.byContradiction (fun h => b28 f85 h f87)
    have f59 : ¬ p59 := fun h => b218 h t86
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f12 : ¬ p12 := fun h => b90 h t60
    have t55 : p55 := Classical.byContradiction (fun h => b467 t86 h f12)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f64 : ¬ p64 := fun h => b208 t55 h
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f35 : ¬ p35 := fun h => b83 t11 h
    have f36 : ¬ p36 := fun h => b162 h t66
    exact b11 f34 f35 f36
  have b473 : p43 → (¬ p98) → (¬ p24) → p15 → (¬ p91) → (¬ p95) → (¬ p16) → (¬ p9) → (¬ p90) → False := by
    intro t43 f98 f24 t15 f91 f95 f16 f9 f90
    have f34 : ¬ p34 := fun h => b157 h t43
    have f58 : ¬ p58 := fun h => b181 t43 h
    have f89 : ¬ p89 := fun h => b469 h f91 f24 f34 f58
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f31 : ¬ p31 := fun h => b151 h t88
    have f106 : ¬ p106 := fun h => b274 t88 h
    have f130 : ¬ p130 := fun h => b471 h f58 f106 f91 f34 f89 f95 f24 f16 f98 f31 f9
    have f131 : ¬ p131 := fun h => b472 h f34 f58 f106 f91
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f33 : ¬ p33 := fun h => b156 h t132
    have f66 : ¬ p66 := fun h => b231 h t132
    have f108 : ¬ p108 := fun h => b291 h t132
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f86 : ¬ p86 := fun h => b272 h t107
    have t22 : p22 := Classical.byContradiction (fun h => b404 t15 f8 h f33)
    have f64 : ¬ p64 := fun h => b124 t22 h
    have f97 : ¬ p97 := fun h => b130 t22 h
    have t65 : p65 := Classical.byContradiction (fun h => b21 f64 h f66)
    have t99 : p99 := Classical.byContradiction (fun h => b32 f97 f98 h)
    have f35 : ¬ p35 := fun h => b161 h t65
    have f57 : ¬ p57 := fun h => b216 h t99
    have t55 : p55 := Classical.byContradiction (fun h => b352 t65 f98 h f24)
    have f68 : ¬ p68 := fun h => b432 h f98 f57
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have f12 : ¬ p12 := fun h => b84 h t36
    have f10 : ¬ p10 := fun h => b85 h t55
    have t103 : p103 := Classical.byContradiction (fun h => b376 t55 h f68 f12)
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have f59 : ¬ p59 := fun h => b89 t11 h
    have f85 : ¬ p85 := fun h => b268 h t103
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have t87 : p87 := Classical.byContradiction (fun h => b28 f85 f86 h)
    exact b219 t60 t87
  have b474 : p107 → (¬ p85) → (¬ p113) → p65 → (¬ p95) → (¬ p24) → (¬ p16) → (¬ p10) → False := by
    intro t107 f85 f113 t65 f95 f24 f16 f10
    have f86 : ¬ p86 := fun h => b272 h t107
    have f89 : ¬ p89 := fun h => b275 h t107
    have t60 : p60 := Classical.byContradiction (fun h => b408 f113 t65 f89 f95 f24 f16 h f10)
    have t87 : p87 := Classical.byContradiction (fun h => b28 f85 f86 h)
    exact b219 t60 t87
  have b475 : p130 → (¬ p91) → (¬ p117) → (¬ p107) → False := by
    intro t130 f91 f117 f107
    have f106 : ¬ p106 := fun h => b289 h t130
    have f115 : ¬ p115 := fun h => b304 h t130
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f93 : ¬ p93 := fun h => b279 h t108
    have f92 : ¬ p92 := fun h => b281 h t116
    exact b30 f91 f92 f93
  have b476 : p65 → (¬ p90) → (¬ p91) → (¬ p117) → (¬ p113) → (¬ p95) → (¬ p24) → (¬ p16) → (¬ p12) → (¬ p9) → (¬ p98) → False := by
    intro t65 f90 f91 f117 f113 f95 f24 f16 f12 f9 f98
    have f23 : ¬ p23 := fun h => b125 h t65
    have f131 : ¬ p131 := fun h => b230 t65 h
    have t55 : p55 := Classical.byContradiction (fun h => b352 t65 f98 h f24)
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f31 : ¬ p31 := fun h => b121 t22 h
    have t69 : p69 := Classical.byContradiction (fun h => b461 t65 f95 h f24 f31 f9)
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have f104 : ¬ p104 := fun h => b92 t11 h
    have f105 : ¬ p105 := fun h => b237 t69 h
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f85 : ¬ p85 := fun h => b268 h t103
    have f107 : ¬ p107 := fun h => b474 h f85 f113 t65 f95 f24 f16 f10
    have f130 : ¬ p130 := fun h => b475 h f91 f117 f107
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f33 : ¬ p33 := fun h => b156 h t132
    have f108 : ¬ p108 := fun h => b291 h t132
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have t106 : p106 := Classical.byContradiction (fun h => b35 h f107 f108)
    have f89 : ¬ p89 := fun h => b152 t32 h
    have f88 : ¬ p88 := fun h => b274 h t106
    exact b29 f88 f89 f90
  have b477 : p58 → (¬ p55) → (¬ p86) → (¬ p12) → False := by
    intro t58 f55 f86 f12
    have f10 : ¬ p10 := fun h => b88 h t58
    have f85 : ¬ p85 := fun h => b217 t58 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t87 : p87 := Classical.byContradiction (fun h => b28 f85 f86 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f56 : ¬ p56 := fun h => b86 t11 h
    have f104 : ¬ p104 := fun h => b92 t11 h
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have f105 : ¬ p105 := fun h => b270 t87 h
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t57 : p57 := Classical.byContradiction (fun h => b18 f55 f56 h)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f69 : ¬ p69 := fun h => b213 t57 h
    have f67 : ¬ p67 := fun h => b235 h t103
    have f79 : ¬ p79 := fun h => b262 h t103
    have t68 : p68 := Classical.byContradiction (fun h => b22 f67 h f69)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f77 : ¬ p77 := fun h => b233 t68 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have t78 : p78 := Classical.byContradiction (fun h => b25 f76 f77 h)
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    exact b255 t78 t81
  have b478 : p36 → (¬ p91) → (¬ p90) → (¬ p24) → (¬ p59) → (¬ p117) → (¬ p113) → (¬ p95) → (¬ p16) → (¬ p9) → (¬ p98) → False := by
    intro t36 f91 f90 f24 f59 f117 f113 f95 f16 f9 f98
    have f12 : ¬ p12 := fun h => b84 h t36
    have f66 : ¬ p66 := fun h => b162 t36 h
    have f65 : ¬ p65 := fun h => b476 h f90 f91 f117 f113 f95 f24 f16 f12 f9 f98
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f22 : ¬ p22 := fun h => b124 h t64
    have f34 : ¬ p34 := fun h => b160 h t64
    have f55 : ¬ p55 := fun h => b208 h t64
    have f130 : ¬ p130 := fun h => b229 t64 h
    have f86 : ¬ p86 := fun h => b467 h f55 f12
    have f58 : ¬ p58 := fun h => b477 h f55 f86 f12
    have t23 : p23 := Classical.byContradiction (fun h => b7 f22 h f24)
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f32 : ¬ p32 := fun h => b122 t23 h
    have f87 : ¬ p87 := fun h => b219 t60 h
    have f89 : ¬ p89 := fun h => b469 h f91 f24 f34 f58
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f31 : ¬ p31 := fun h => b151 h t88
    have f106 : ¬ p106 := fun h => b271 t85 h
    have f131 : ¬ p131 := fun h => b472 h f34 f58 f106 f91
    have t33 : p33 := Classical.byContradiction (fun h => b10 f31 f32 h)
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    exact b156 t33 t132
  have b479 : p65 → p44 → (¬ p92) → (¬ p108) → (¬ p90) → (¬ p36) → (¬ p113) → (¬ p95) → (¬ p24) → (¬ p16) → (¬ p10) → (¬ p91) → (¬ p117) → (¬ p9) → (¬ p98) → False := by
    intro t65 t44 f92 f108 f90 f36 f113 f95 f24 f16 f10 f91 f117 f9 f98
    have f23 : ¬ p23 := fun h => b125 h t65
    have t12 : p12 := Classical.byContradiction (fun h => b476 t65 f90 f91 f117 f113 f95 f24 f16 h f9 f98)
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have f60 : ¬ p60 := fun h => b90 t12 h
    have f31 : ¬ p31 := fun h => b121 t22 h
    have t89 : p89 := Classical.byContradiction (fun h => b408 f113 t65 h f95 f24 f16 f60 f10)
    have t132 : p132 := Classical.byContradiction (fun h => b411 t44 h f92 f108 f90 f60 f36)
    have f32 : ¬ p32 := fun h => b152 h t89
    have f33 : ¬ p33 := fun h => b156 h t132
    exact b10 f31 f32 f33
  have b480 : p18 → (¬ p91) → (¬ p24) → (¬ p98) → (¬ p95) → (¬ p16) → (¬ p9) → (¬ p112) → p15 → False := by
    intro t18 f91 f24 f98 f95 f16 f9 f112 t15
    have f45 : ¬ p45 := fun h => b111 t18 h
    have f90 : ¬ p90 := fun h => b114 t18 h
    have f43 : ¬ p43 := fun h => b473 h f98 f24 t15 f91 f95 f16 f9 f90
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f35 : ¬ p35 := fun h => b158 h t44
    have f59 : ¬ p59 := fun h => b182 t44 h
    have f113 : ¬ p113 := fun h => b185 t44 h
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f117 : ¬ p117 := fun h => b300 t114 h
    have f36 : ¬ p36 := fun h => b478 h f91 f90 f24 f59 f117 f113 f95 f16 f9 f98
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f10 : ¬ p10 := fun h => b82 h t34
    have f64 : ¬ p64 := fun h => b160 t34 h
    have f115 : ¬ p115 := fun h => b163 t34 h
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f92 : ¬ p92 := fun h => b281 h t116
    have f131 : ¬ p131 := fun h => b305 t116 h
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f108 : ¬ p108 := fun h => b279 t93 h
    have f65 : ¬ p65 := fun h => b479 h t44 f92 f108 f90 f36 f113 f95 f24 f16 f10 f91 f117 f9 f98
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f132 : ¬ p132 := fun h => b231 t66 h
    have t60 : p60 := Classical.byContradiction (fun h => b411 t44 f132 f92 f108 f90 h f36)
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f12 : ¬ p12 := fun h => b90 h t60
    have f87 : ¬ p87 := fun h => b219 t60 h
    have t103 : p103 := Classical.byContradiction (fun h => b381 f113 f132 f115 f45 h f12 f24 f98)
    have t107 : p107 := Classical.byContradiction (fun h => b475 t130 f91 f117 h)
    have f85 : ¬ p85 := fun h => b268 h t103
    have f86 : ¬ p86 := fun h => b272 h t107
    exact b28 f85 f86 f87
  have b481 : (¬ p107) → (¬ p106) → (¬ p86) → (¬ p91) → False := by
    intro f107 f106 f86 f91
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f87 : ¬ p87 := fun h => b273 h t108
    have f85 : ¬ p85 := fun h => b468 h f91 f107
    exact b28 f85 f86 f87
  have b482 : p33 → (¬ p91) → (¬ p112) → (¬ p89) → (¬ p44) → (¬ p98) → (¬ p24) → p15 → (¬ p95) → (¬ p16) → (¬ p9) → False := by
    intro t33 f91 f112 f89 f44 f98 f24 t15 f95 f16 f9
    have f90 : ¬ p90 := fun h => b153 t33 h
    have f132 : ¬ p132 := fun h => b156 t33 h
    have f43 : ¬ p43 := fun h => b473 h f98 f24 t15 f91 f95 f16 f9 f90
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f60 : ¬ p60 := fun h => b183 t45 h
    have f114 : ¬ p114 := fun h => b186 t45 h
    have f58 : ¬ p58 := fun h => b220 h t88
    have f106 : ¬ p106 := fun h => b274 t88 h
    have t59 : p59 := Classical.byContradiction (fun h => b19 f58 h f60)
    have t113 : p113 := Classical.byContradiction (fun h => b37 f112 h f114)
    have f86 : ¬ p86 := fun h => b218 t59 h
    have f116 : ¬ p116 := fun h => b299 t113 h
    have t107 : p107 := Classical.byContradiction (fun h => b481 h f106 f86 f91)
    have f92 : ¬ p92 := fun h => b278 h t107
    have f115 : ¬ p115 := fun h => b364 h f106 f132 f92
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    exact b282 t93 t117
  have b483 : (¬ p36) → (¬ p117) → (¬ p35) → p65 → (¬ p89) → (¬ p95) → (¬ p44) → (¬ p24) → False := by
    intro f36 f117 f35 t65 f89 f95 f44 f24
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f115 : ¬ p115 := fun h => b163 t34 h
    have t113 : p113 := Classical.byContradiction (fun h => b363 t65 f89 h f95 f44 f36 f24)
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    exact b299 t113 t116
  have b484 : p36 → (¬ p98) → (¬ p24) → p15 → (¬ p91) → (¬ p95) → (¬ p16) → (¬ p9) → (¬ p44) → (¬ p10) → False := by
    intro t36 f98 f24 t15 f91 f95 f16 f9 f44 f10
    have f12 : ¬ p12 := fun h => b84 h t36
    have f45 : ¬ p45 := fun h => b159 t36 h
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t43 : p43 := Classical.byContradiction (fun h => b14 h f44 f45)
    have f59 : ¬ p59 := fun h => b89 t11 h
    have f58 : ¬ p58 := fun h => b181 t43 h
    have t90 : p90 := Classical.byContradiction (fun h => b473 t43 f98 f24 t15 f91 f95 f16 f9 h)
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    exact b222 t60 t90
  have b485 : p65 → (¬ p89) → (¬ p91) → (¬ p131) → (¬ p44) → (¬ p95) → (¬ p24) → (¬ p98) → p15 → (¬ p16) → (¬ p9) → False := by
    intro t65 f89 f91 f131 f44 f95 f24 f98 t15 f16 f9
    have f35 : ¬ p35 := fun h => b161 h t65
    have t55 : p55 := Classical.byContradiction (fun h => b352 t65 f98 h f24)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f36 : ¬ p36 := fun h => b484 h f98 f24 t15 f91 f95 f16 f9 f44 f10
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f43 : ¬ p43 := fun h => b157 t34 h
    have t117 : p117 := Classical.byContradiction (fun h => b483 f36 h f35 t65 f89 f95 f44 f24)
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    have f60 : ¬ p60 := fun h => b183 t45 h
    have f93 : ¬ p93 := fun h => b282 h t117
    have f132 : ¬ p132 := fun h => b306 t117 h
    have t92 : p92 := Classical.byContradiction (fun h => b30 f91 h f93)
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f107 : ¬ p107 := fun h => b278 t92 h
    have f106 : ¬ p106 := fun h => b289 h t130
    have t86 : p86 := Classical.byContradiction (fun h => b481 f107 f106 h f91)
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f59 : ¬ p59 := fun h => b218 h t86
    have f90 : ¬ p90 := fun h => b276 h t108
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    exact b220 t58 t88
  have b486 : p96 → p15 → (¬ p91) → (¬ p95) → (¬ p16) → (¬ p112) → (¬ p6) → False := by
    intro t96 t15 f91 f95 f16 f112 f6
    have f9 : ¬ p9 := fun h => b81 h t96
    have f24 : ¬ p24 := fun h => b129 h t96
    have f72 : ¬ p72 := fun h => b240 h t96
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have f70 : ¬ p70 := fun h => b244 h t121
    have t71 : p71 := Classical.byContradiction (fun h => b23 f70 h f72)
    have f98 : ¬ p98 := fun h => b242 t71 h
    have f18 : ¬ p18 := fun h => b480 h f91 f24 f98 f95 f16 f9 f112 t15
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have f8 : ¬ p8 := fun h => b71 h t17
    have f44 : ¬ p44 := fun h => b110 t17 h
    have f89 : ¬ p89 := fun h => b113 t17 h
    have f31 : ¬ p31 := fun h => b351 h f6 f16 f89
    have f33 : ¬ p33 := fun h => b482 h f91 f112 f89 f44 f98 f24 t15 f95 f16 f9
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f131 : ¬ p131 := fun h => b155 t32 h
    have t22 : p22 := Classical.byContradiction (fun h => b315 t7 h f95 f33)
    have f65 : ¬ p65 := fun h => b485 h f89 f91 f131 f44 f95 f24 f98 t15 f16 f9
    have f64 : ¬ p64 := fun h => b124 t22 h
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f36 : ¬ p36 := fun h => b162 h t66
    have f132 : ¬ p132 := fun h => b231 t66 h
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f106 : ¬ p106 := fun h => b289 h t130
    have f115 : ¬ p115 := fun h => b304 h t130
    have f114 : ¬ p114 := fun h => b365 h f36 f115 f44
    have t113 : p113 := Classical.byContradiction (fun h => b37 f112 h f114)
    have f116 : ¬ p116 := fun h => b299 t113 h
    have t117 : p117 := Classical.byContradiction (fun h => b38 f115 f116 h)
    have f93 : ¬ p93 := fun h => b282 h t117
    have t92 : p92 := Classical.byContradiction (fun h => b30 f91 h f93)
    have f107 : ¬ p107 := fun h => b278 t92 h
    have t86 : p86 := Classical.byContradiction (fun h => b481 f107 f106 h f91)
    have t108 : p108 := Classical.byContradiction (fun h => b35 f106 f107 h)
    have f59 : ¬ p59 := fun h => b218 h t86
    have f90 : ¬ p90 := fun h => b276 h t108
    have f43 : ¬ p43 := fun h => b473 h f98 f24 t15 f91 f95 f16 f9 f90
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f60 : ¬ p60 := fun h => b183 t45 h
    have f58 : ¬ p58 := fun h => b220 h t88
    exact b19 f58 f59 f60
  have b487 : p43 → (¬ p99) → (¬ p85) → (¬ p35) → p31 → (¬ p6) → False := by
    intro t43 f99 f85 f35 t31 f6
    have f34 : ¬ p34 := fun h => b157 h t43
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have t60 : p60 := Classical.byContradiction (fun h => b398 t43 h t31 f6)
    have f1 : ¬ p1 := fun h => b466 h
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f12 : ¬ p12 := fun h => b84 h t36
    have f87 : ¬ p87 := fun h => b219 t60 h
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t86 : p86 := Classical.byContradiction (fun h => b28 f85 h f87)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f41 : ¬ p41 := fun h => b176 h t86
    have t55 : p55 := Classical.byContradiction (fun h => b467 t86 h f12)
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have t68 : p68 := Classical.byContradiction (fun h => b370 t55 f99 h)
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have f77 : ¬ p77 := fun h => b233 t68 h
    have f78 : ¬ p78 := fun h => b255 h t81
    exact b25 f76 f77 f78
  have b488 : p10 → (¬ p85) → (¬ p12) → (¬ p43) → (¬ p35) → False := by
    intro t10 f85 f12 f43 f35
    have f55 : ¬ p55 := fun h => b85 t10 h
    have t60 : p60 := Classical.byContradiction (fun h => b394 t10 f43 h f35)
    have f86 : ¬ p86 := fun h => b467 h f55 f12
    have t87 : p87 := Classical.byContradiction (fun h => b28 f85 f86 h)
    exact b219 t60 t87
  have b489 : p86 → (¬ p99) → (¬ p12) → False := by
    intro t86 f99 f12
    have f41 : ¬ p41 := fun h => b176 h t86
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have t55 : p55 := Classical.byContradiction (fun h => b467 t86 h f12)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have t68 : p68 := Classical.byContradiction (fun h => b370 t55 f99 h)
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f77 : ¬ p77 := fun h => b233 t68 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t78 : p78 := Classical.byContradiction (fun h => b25 f76 f77 h)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f81 : ¬ p81 := fun h => b255 t78 h
    have f80 : ¬ p80 := fun h => b260 h t83
    exact b26 f79 f80 f81
  have b490 : (¬ p12) → (¬ p99) → (¬ p59) → (¬ p85) → (¬ p43) → (¬ p35) → False := by
    intro f12 f99 f59 f85 f43 f35
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f10 : ¬ p10 := fun h => b488 h f85 f12 f43 f35
    have f86 : ¬ p86 := fun h => b489 h f99 f12
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t87 : p87 := Classical.byContradiction (fun h => b28 f85 f86 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f104 : ¬ p104 := fun h => b92 t11 h
    have f60 : ¬ p60 := fun h => b219 h t87
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have f105 : ¬ p105 := fun h => b270 t87 h
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f79 : ¬ p79 := fun h => b262 h t103
    have t55 : p55 := Classical.byContradiction (fun h => b477 t58 h f86 f12)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f80 : ¬ p80 := fun h => b260 h t83
    have t68 : p68 := Classical.byContradiction (fun h => b370 t55 f99 h)
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have f77 : ¬ p77 := fun h => b233 t68 h
    have f78 : ¬ p78 := fun h => b255 h t81
    exact b25 f76 f77 f78
  have b491 : p65 → (¬ p99) → (¬ p59) → (¬ p85) → p31 → (¬ p6) → False := by
    intro t65 f99 f59 f85 t31 f6
    have f35 : ¬ p35 := fun h => b161 h t65
    have f56 : ¬ p56 := fun h => b209 h t65
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f43 : ¬ p43 := fun h => b487 h f99 f85 f35 t31 f6
    have t12 : p12 := Classical.byContradiction (fun h => b490 h f99 f59 f85 f43 f35)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f57 : ¬ p57 := fun h => b87 t12 h
    have f105 : ¬ p105 := fun h => b93 t12 h
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t55 : p55 := Classical.byContradiction (fun h => b18 h f56 f57)
    have f84 : ¬ p84 := fun h => b54 t3 h
    have t68 : p68 := Classical.byContradiction (fun h => b370 t55 f99 h)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f77 : ¬ p77 := fun h => b233 t68 h
    have f104 : ¬ p104 := fun h => b236 t68 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have t78 : p78 := Classical.byContradiction (fun h => b25 f76 f77 h)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f81 : ¬ p81 := fun h => b255 t78 h
    have f79 : ¬ p79 := fun h => b262 h t103
    exact b26 f79 f80 f81
  have b492 : (¬ p12) → (¬ p85) → (¬ p59) → (¬ p55) → False := by
    intro f12 f85 f59 f55
    have f86 : ¬ p86 := fun h => b467 h f55 f12
    have f58 : ¬ p58 := fun h => b477 h f55 f86 f12
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have t87 : p87 := Classical.byContradiction (fun h => b28 f85 f86 h)
    exact b219 t60 t87
  have b493 : p24 → (¬ p6) → (¬ p91) → (¬ p16) → p15 → (¬ p22) → False := by
    intro t24 f6 f91 f16 t15 f22
    have f33 : ¬ p33 := fun h => b123 t24 h
    have f66 : ¬ p66 := fun h => b126 t24 h
    have f99 : ¬ p99 := fun h => b132 t24 h
    have t8 : p8 := Classical.byContradiction (fun h => b404 t15 h f22 f33)
    have f17 : ¬ p17 := fun h => b71 t8 h
    have f32 : ¬ p32 := fun h => b74 t8 h
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have t31 : p31 := Classical.byContradiction (fun h => b10 h f32 f33)
    have f45 : ¬ p45 := fun h => b111 t18 h
    have t89 : p89 := Classical.byContradiction (fun h => b351 t31 f6 f16 h)
    have f59 : ¬ p59 := fun h => b221 h t89
    have f107 : ¬ p107 := fun h => b275 t89 h
    have f85 : ¬ p85 := fun h => b468 h f91 f107
    have f65 : ¬ p65 := fun h => b491 h f99 f59 f85 t31 f6
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f34 : ¬ p34 := fun h => b160 h t64
    have f55 : ¬ p55 := fun h => b208 h t64
    have t12 : p12 := Classical.byContradiction (fun h => b492 h f85 f59 f55)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have f60 : ¬ p60 := fun h => b90 t12 h
    have f43 : ¬ p43 := fun h => b398 h f60 t31 f6
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    exact b158 t35 t44
  have b494 : p18 → (¬ p91) → (¬ p24) → (¬ p98) → (¬ p95) → (¬ p16) → (¬ p112) → p15 → False := by
    intro t18 f91 f24 f98 f95 f16 f112 t15
    have f9 : ¬ p9 := fun h => b72 h t18
    exact b480 t18 f91 f24 f98 f95 f16 f9 f112 t15
  have b495 : p4 → (¬ p91) → (¬ p112) → (¬ p6) → (¬ p14) → False := by
    intro t4 f91 f112 f6 f14
    have f13 : ¬ p13 := fun h => b58 t4 h
    have f16 : ¬ p16 := fun h => b61 t4 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t15 : p15 := Classical.byContradiction (fun h => b4 f13 f14 h)
    have f138 : ¬ p138 := fun h => b108 t15 h
    have f136 : ¬ p136 := fun h => b307 t121 h
    have t137 : p137 := Classical.byContradiction (fun h => b45 f136 h f138)
    have f95 : ¬ p95 := fun h => b287 h t137
    have f96 : ¬ p96 := fun h => b486 h t15 f91 f95 f16 f112 f6
    have t94 : p94 := Classical.byContradiction (fun h => b31 h f95 f96)
    have f22 : ¬ p22 := fun h => b127 h t94
    have f24 : ¬ p24 := fun h => b493 h f6 f91 f16 t15 f22
    have t23 : p23 := Classical.byContradiction (fun h => b7 f22 h f24)
    have f98 : ¬ p98 := fun h => b131 t23 h
    have f18 : ¬ p18 := fun h => b494 h f91 f24 f98 f95 f16 f112 t15
    have t17 : p17 := Classical.byContradiction (fun h => b5 f16 h f18)
    have f8 : ¬ p8 := fun h => b71 h t17
    have f44 : ¬ p44 := fun h => b110 t17 h
    have f89 : ¬ p89 := fun h => b113 t17 h
    have t33 : p33 := Classical.byContradiction (fun h => b404 t15 f8 f22 h)
    have t9 : p9 := Classical.byContradiction (fun h => b482 t33 f91 f112 f89 f44 f98 f24 t15 f95 f16 h)
    exact b75 t9 t33
  have b496 : p31 → p43 → (¬ p35) → (¬ p6) → (¬ p91) → (¬ p34) → (¬ p58) → (¬ p16) → False := by
    intro t31 t43 f35 f6 f91 f34 f58 f16
    have t89 : p89 := Classical.byContradiction (fun h => b351 t31 f6 f16 h)
    have t24 : p24 := Classical.byContradiction (fun h => b469 t89 f91 h f34 f58)
    have f99 : ¬ p99 := fun h => b132 t24 h
    have f107 : ¬ p107 := fun h => b275 t89 h
    have f85 : ¬ p85 := fun h => b468 h f91 f107
    exact b487 t43 f99 f85 f35 t31 f6
  have b497 : (¬ p24) → p65 → (¬ p90) → (¬ p91) → (¬ p117) → (¬ p113) → (¬ p95) → (¬ p16) → (¬ p12) → (¬ p9) → (¬ p31) → False := by
    intro f24 t65 f90 f91 f117 f113 f95 f16 f12 f9 f31
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t69 : p69 := Classical.byContradiction (fun h => b461 t65 f95 h f24 f31 f9)
    have t98 : p98 := Classical.byContradiction (fun h => b476 t65 f90 f91 f117 f113 f95 f24 f16 f12 f9 h)
    have f54 : ¬ p54 := fun h => b201 h t69
    have f53 : ¬ p53 := fun h => b203 h t98
    have f52 : ¬ p52 := fun h => b205 h t121
    exact b17 f52 f53 f54
  have b498 : p65 → (¬ p9) → (¬ p95) → (¬ p90) → (¬ p91) → (¬ p117) → (¬ p113) → (¬ p16) → (¬ p12) → p43 → (¬ p6) → (¬ p34) → (¬ p58) → False := by
    intro t65 f9 f95 f90 f91 f117 f113 f16 f12 t43 f6 f34 f58
    have f35 : ¬ p35 := fun h => b161 h t65
    have f31 : ¬ p31 := fun h => b496 h t43 f35 f6 f91 f34 f58 f16
    have t24 : p24 := Classical.byContradiction (fun h => b497 h t65 f90 f91 f117 f113 f95 f16 f12 f9 f31)
    have f33 : ¬ p33 := fun h => b123 t24 h
    have f96 : ¬ p96 := fun h => b129 t24 h
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have t94 : p94 := Classical.byContradiction (fun h => b31 h f95 f96)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f7 : ¬ p7 := fun h => b79 h t94
    exact b2 f7 f8 f9
  have b499 : p89 → (¬ p12) → (¬ p55) → (¬ p91) → False := by
    intro t89 f12 f55 f91
    have f59 : ¬ p59 := fun h => b221 h t89
    have f107 : ¬ p107 := fun h => b275 t89 h
    have f85 : ¬ p85 := fun h => b468 h f91 f107
    exact b492 f12 f85 f59 f55
  have b500 : p36 → (¬ p9) → (¬ p95) → (¬ p34) → (¬ p58) → (¬ p91) → (¬ p90) → (¬ p117) → (¬ p113) → (¬ p16) → p43 → (¬ p6) → False := by
    intro t36 f9 f95 f34 f58 f91 f90 f117 f113 f16 t43 f6
    have f12 : ¬ p12 := fun h => b84 h t36
    have f66 : ¬ p66 := fun h => b162 t36 h
    have f65 : ¬ p65 := fun h => b498 h f9 f95 f90 f91 f117 f113 f16 f12 t43 f6 f34 f58
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f22 : ¬ p22 := fun h => b124 h t64
    have f55 : ¬ p55 := fun h => b208 h t64
    have f130 : ¬ p130 := fun h => b229 t64 h
    have f89 : ¬ p89 := fun h => b499 h f12 f55 f91
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f31 : ¬ p31 := fun h => b151 h t88
    have f106 : ¬ p106 := fun h => b274 t88 h
    have f131 : ¬ p131 := fun h => b472 h f34 f58 f106 f91
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f33 : ¬ p33 := fun h => b156 h t132
    have f7 : ¬ p7 := fun h => b315 h f22 f95 f33
    have t8 : p8 := Classical.byContradiction (fun h => b2 f7 h f9)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    exact b74 t8 t32
  have b501 : p31 → (¬ p55) → (¬ p91) → p43 → (¬ p6) → (¬ p16) → False := by
    intro t31 f55 f91 t43 f6 f16
    have t89 : p89 := Classical.byContradiction (fun h => b351 t31 f6 f16 h)
    have t60 : p60 := Classical.byContradiction (fun h => b398 t43 h t31 f6)
    have t12 : p12 := Classical.byContradiction (fun h => b499 t89 h f55 f91)
    exact b90 t12 t60
  have b502 : p33 → (¬ p34) → (¬ p58) → (¬ p91) → (¬ p130) → (¬ p90) → False := by
    intro t33 f34 f58 f91 f130 f90
    have f24 : ¬ p24 := fun h => b123 h t33
    have f132 : ¬ p132 := fun h => b156 t33 h
    have f89 : ¬ p89 := fun h => b469 h f91 f24 f34 f58
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f106 : ¬ p106 := fun h => b274 t88 h
    exact b472 t131 f34 f58 f106 f91
  have b503 : p31 → (¬ p11) → (¬ p91) → p43 → (¬ p6) → (¬ p16) → False := by
    intro t31 f11 f91 t43 f6 f16
    have t60 : p60 := Classical.byContradiction (fun h => b398 t43 h t31 f6)
    have t55 : p55 := Classical.byContradiction (fun h => b501 t31 h f91 t43 f6 f16)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f12 : ¬ p12 := fun h => b90 h t60
    exact b3 f10 f11 f12
  have b504 : p43 → (¬ p91) → (¬ p6) → p114 → (¬ p117) → (¬ p113) → (¬ p14) → (¬ p17) → False := by
    intro t43 f91 f6 t114 f117 f113 f14 f17
    have f16 : ¬ p16 := fun h => b109 h t43
    have f34 : ¬ p34 := fun h => b157 h t43
    have f58 : ¬ p58 := fun h => b181 t43 h
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have f9 : ¬ p9 := fun h => b72 h t18
    have f90 : ¬ p90 := fun h => b114 t18 h
    have f95 : ¬ p95 := fun h => b447 h f14 f9
    have f36 : ¬ p36 := fun h => b500 h f9 f95 f34 f58 f91 f90 f117 f113 f16 t43 f6
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f11 : ¬ p11 := fun h => b83 h t35
    have f44 : ¬ p44 := fun h => b158 t35 h
    have f65 : ¬ p65 := fun h => b161 t35 h
    have t115 : p115 := Classical.byContradiction (fun h => b365 t114 f36 h f44)
    have f31 : ¬ p31 := fun h => b503 h f11 f91 t43 f6 f16
    have f130 : ¬ p130 := fun h => b304 t115 h
    have f33 : ¬ p33 := fun h => b502 h f34 f58 f91 f130 f90
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f131 : ¬ p131 := fun h => b155 t32 h
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f66 : ¬ p66 := fun h => b231 h t132
    have t22 : p22 := Classical.byContradiction (fun h => b315 t7 h f95 f33)
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    exact b124 t22 t64
  have b505 : p31 → (¬ p59) → (¬ p91) → (¬ p12) → (¬ p43) → (¬ p35) → (¬ p23) → False := by
    intro t31 f59 f91 f12 f43 f35 f23
    have f22 : ¬ p22 := fun h => b121 h t31
    have f88 : ¬ p88 := fun h => b151 t31 h
    have t24 : p24 := Classical.byContradiction (fun h => b7 f22 f23 h)
    have f99 : ¬ p99 := fun h => b132 t24 h
    have t85 : p85 := Classical.byContradiction (fun h => b490 f12 f99 f59 h f43 f35)
    have f58 : ¬ p58 := fun h => b217 h t85
    have t107 : p107 := Classical.byContradiction (fun h => b468 t85 f91 h)
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f90 : ¬ p90 := fun h => b222 t60 h
    have f89 : ¬ p89 := fun h => b275 h t107
    exact b29 f88 f89 f90
  have b506 : p33 → (¬ p91) → (¬ p117) → (¬ p31) → (¬ p131) → p65 → (¬ p113) → (¬ p12) → (¬ p14) → False := by
    intro t33 f91 f117 f31 f131 t65 f113 f12 f14
    have f9 : ¬ p9 := fun h => b75 h t33
    have f24 : ¬ p24 := fun h => b123 h t33
    have f90 : ¬ p90 := fun h => b153 t33 h
    have f132 : ¬ p132 := fun h => b156 t33 h
    have f95 : ¬ p95 := fun h => b447 h f14 f9
    have t16 : p16 := Classical.byContradiction (fun h => b497 f24 t65 f90 f91 f117 f113 f95 h f12 f9 f31)
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have t89 : p89 := Classical.byContradiction (fun h => b362 t16 f31 h f9)
    have t107 : p107 := Classical.byContradiction (fun h => b475 t130 f91 f117 h)
    exact b275 t89 t107
  have b508 : p90 → (¬ p23) → (¬ p12) → (¬ p59) → (¬ p43) → (¬ p35) → (¬ p31) → (¬ p89) → (¬ p17) → False := by
    intro t90 f23 f12 f59 f43 f35 f31 f89 f17
    have f18 : ¬ p18 := fun h => b114 h t90
    have f60 : ¬ p60 := fun h => b222 h t90
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f85 : ¬ p85 := fun h => b217 t58 h
    have t9 : p9 := Classical.byContradiction (fun h => b362 t16 f31 f89 h)
    have t99 : p99 := Classical.byContradiction (fun h => b490 f12 h f59 f85 f43 f35)
    have f96 : ¬ p96 := fun h => b81 t9 h
    exact b369 t99 f96 f23
  have b509 : p65 → (¬ p91) → (¬ p117) → (¬ p113) → (¬ p12) → (¬ p14) → (¬ p17) → (¬ p59) → (¬ p43) → (¬ p35) → False := by
    intro t65 f91 f117 f113 f12 f14 f17 f59 f43 f35
    have f23 : ¬ p23 := fun h => b125 h t65
    have f131 : ¬ p131 := fun h => b230 t65 h
    have f31 : ¬ p31 := fun h => b505 h f59 f91 f12 f43 f35 f23
    have f33 : ¬ p33 := fun h => b506 h f91 f117 f31 f131 t65 f113 f12 f14
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f89 : ¬ p89 := fun h => b152 t32 h
    have f90 : ¬ p90 := fun h => b508 h f23 f12 f59 f43 f35 f31 f89 f17
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f16 : ¬ p16 := fun h => b112 h t88
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have f9 : ¬ p9 := fun h => b72 h t18
    have f95 : ¬ p95 := fun h => b447 h f14 f9
    have t24 : p24 := Classical.byContradiction (fun h => b497 h t65 f90 f91 f117 f113 f95 f16 f12 f9 f31)
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have f94 : ¬ p94 := fun h => b79 t7 h
    have f96 : ¬ p96 := fun h => b129 t24 h
    exact b31 f94 f95 f96
  have b510 : p36 → (¬ p14) → (¬ p17) → (¬ p91) → (¬ p59) → (¬ p117) → (¬ p113) → (¬ p43) → (¬ p35) → False := by
    intro t36 f14 f17 f91 f59 f117 f113 f43 f35
    have f12 : ¬ p12 := fun h => b84 h t36
    have f66 : ¬ p66 := fun h => b162 t36 h
    have f65 : ¬ p65 := fun h => b509 h f91 f117 f113 f12 f14 f17 f59 f43 f35
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have f22 : ¬ p22 := fun h => b124 h t64
    have f34 : ¬ p34 := fun h => b160 h t64
    have f55 : ¬ p55 := fun h => b208 h t64
    have f130 : ¬ p130 := fun h => b229 t64 h
    have f86 : ¬ p86 := fun h => b467 h f55 f12
    have f58 : ¬ p58 := fun h => b477 h f55 f86 f12
    have f89 : ¬ p89 := fun h => b499 h f12 f55 f91
    have t60 : p60 := Classical.byContradiction (fun h => b19 f58 f59 h)
    have f90 : ¬ p90 := fun h => b222 t60 h
    have f33 : ¬ p33 := fun h => b502 h f34 f58 f91 f130 f90
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f16 : ¬ p16 := fun h => b112 h t88
    have f31 : ¬ p31 := fun h => b151 h t88
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f9 : ¬ p9 := fun h => b72 h t18
    have f8 : ¬ p8 := fun h => b74 h t32
    have f95 : ¬ p95 := fun h => b447 h f14 f9
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    exact b315 t7 f22 f95 f33
  have b511 : p31 → (¬ p23) → p65 → (¬ p59) → (¬ p85) → (¬ p6) → False := by
    intro t31 f23 t65 f59 f85 f6
    have f22 : ¬ p22 := fun h => b121 h t31
    have t99 : p99 := Classical.byContradiction (fun h => b491 t65 h f59 f85 t31 f6)
    have t24 : p24 := Classical.byContradiction (fun h => b7 f22 f23 h)
    exact b132 t24 t99
  have b512 : p33 → p44 → (¬ p92) → (¬ p108) → (¬ p60) → (¬ p36) → False := by
    intro t33 t44 f92 f108 f60 f36
    have f90 : ¬ p90 := fun h => b153 t33 h
    have f132 : ¬ p132 := fun h => b156 t33 h
    exact b411 t44 f132 f92 f108 f90 f60 f36
  have b513 : p65 → (¬ p17) → p44 → (¬ p92) → (¬ p108) → (¬ p36) → (¬ p59) → (¬ p6) → (¬ p91) → (¬ p117) → (¬ p113) → (¬ p14) → (¬ p43) → (¬ p35) → False := by
    intro t65 f17 t44 f92 f108 f36 f59 f6 f91 f117 f113 f14 f43 f35
    have f23 : ¬ p23 := fun h => b125 h t65
    have f56 : ¬ p56 := fun h => b209 h t65
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have t12 : p12 := Classical.byContradiction (fun h => b509 t65 f91 f117 f113 h f14 f17 f59 f43 f35)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f57 : ¬ p57 := fun h => b87 t12 h
    have f60 : ¬ p60 := fun h => b90 t12 h
    have f105 : ¬ p105 := fun h => b93 t12 h
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have f33 : ¬ p33 := fun h => b512 h t44 f92 f108 f60 f36
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t55 : p55 := Classical.byContradiction (fun h => b18 h f56 f57)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f85 : ¬ p85 := fun h => b217 t58 h
    have f88 : ¬ p88 := fun h => b220 t58 h
    have f31 : ¬ p31 := fun h => b511 h f23 t65 f59 f85 f6
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f89 : ¬ p89 := fun h => b152 t32 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f18 : ¬ p18 := fun h => b114 h t90
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have t9 : p9 := Classical.byContradiction (fun h => b362 t16 f31 f89 h)
    have f96 : ¬ p96 := fun h => b81 t9 h
    have f99 : ¬ p99 := fun h => b369 h f96 f23
    have t68 : p68 := Classical.byContradiction (fun h => b370 t55 f99 h)
    have f77 : ¬ p77 := fun h => b233 t68 h
    have f104 : ¬ p104 := fun h => b236 t68 h
    have t78 : p78 := Classical.byContradiction (fun h => b25 f76 f77 h)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f81 : ¬ p81 := fun h => b255 t78 h
    have f79 : ¬ p79 := fun h => b262 h t103
    exact b26 f79 f80 f81
  have b514 : p33 → (¬ p113) → (¬ p45) → (¬ p115) → p34 → (¬ p65) → (¬ p86) → (¬ p14) → p44 → (¬ p132) → (¬ p92) → (¬ p108) → (¬ p36) → False := by
    intro t33 f113 f45 f115 t34 f65 f86 f14 t44 f132 f92 f108 f36
    have f9 : ¬ p9 := fun h => b75 h t33
    have f90 : ¬ p90 := fun h => b153 t33 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t60 : p60 := Classical.byContradiction (fun h => b411 t44 f132 f92 f108 f90 h f36)
    have f95 : ¬ p95 := fun h => b447 h f14 f9
    have f12 : ¬ p12 := fun h => b90 h t60
    have f87 : ¬ p87 := fun h => b219 t60 h
    have f70 : ¬ p70 := fun h => b244 h t121
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have f103 : ¬ p103 := fun h => b268 t85 h
    have t22 : p22 := Classical.byContradiction (fun h => b374 t34 f103 h f65 f12)
    have t98 : p98 := Classical.byContradiction (fun h => b377 t22 f113 f45 f115 f12 f103 h)
    have f94 : ¬ p94 := fun h => b127 t22 h
    have f71 : ¬ p71 := fun h => b242 h t98
    have t72 : p72 := Classical.byContradiction (fun h => b23 f70 f71 h)
    have t96 : p96 := Classical.byContradiction (fun h => b31 f94 f95 h)
    exact b240 t72 t96
  have b515 : p90 → (¬ p23) → (¬ p65) → (¬ p132) → (¬ p31) → (¬ p89) → (¬ p17) → (¬ p59) → (¬ p43) → (¬ p35) → False := by
    intro t90 f23 f65 f132 f31 f89 f17 f59 f43 f35
    have f18 : ¬ p18 := fun h => b114 h t90
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have t12 : p12 := Classical.byContradiction (fun h => b508 t90 f23 h f59 f43 f35 f31 f89 f17)
    have t16 : p16 := Classical.byContradiction (fun h => b5 h f17 f18)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f105 : ¬ p105 := fun h => b93 t12 h
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have t9 : p9 := Classical.byContradiction (fun h => b362 t16 f31 f89 h)
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f96 : ¬ p96 := fun h => b81 t9 h
    have t55 : p55 := Classical.byContradiction (fun h => b337 t9 h f65 f132 f31)
    have f99 : ¬ p99 := fun h => b369 h f96 f23
    have t68 : p68 := Classical.byContradiction (fun h => b370 t55 f99 h)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f77 : ¬ p77 := fun h => b233 t68 h
    have f104 : ¬ p104 := fun h => b236 t68 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have t78 : p78 := Classical.byContradiction (fun h => b25 f76 f77 h)
    have t103 : p103 := Classical.byContradiction (fun h => b34 h f104 f105)
    have f81 : ¬ p81 := fun h => b255 t78 h
    have f79 : ¬ p79 := fun h => b262 h t103
    exact b26 f79 f80 f81
  have b516 : p127 → False := by
    intro t127
    have f91 : ¬ p91 := fun h => b283 h t127
    have f112 : ¬ p112 := fun h => b301 h t127
    have f124 : ¬ p124 := fun h => b310 h t127
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f125 : ¬ p125 := fun h => b119 t20 h
    have t126 : p126 := Classical.byContradiction (fun h => b41 f124 f125 h)
    have f6 : ¬ p6 := fun h => b69 h t126
    have f14 : ¬ p14 := fun h => b356 h f6
    have f4 : ¬ p4 := fun h => b495 h f91 f112 f6 f14
    have t5 : p5 := Classical.byContradiction (fun h => b1 f4 h f6)
    have f17 : ¬ p17 := fun h => b62 t5 h
    have f113 : ¬ p113 := fun h => b65 t5 h
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f45 : ¬ p45 := fun h => b186 h t114
    have f117 : ¬ p117 := fun h => b300 t114 h
    have f43 : ¬ p43 := fun h => b504 h f91 f6 t114 f117 f113 f14 f17
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    have f35 : ¬ p35 := fun h => b158 h t44
    have f59 : ¬ p59 := fun h => b182 t44 h
    have f36 : ¬ p36 := fun h => b510 h f14 f17 f91 f59 f117 f113 f43 f35
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f64 : ¬ p64 := fun h => b160 t34 h
    have f115 : ¬ p115 := fun h => b163 t34 h
    have t116 : p116 := Classical.byContradiction (fun h => b38 f115 h f117)
    have f92 : ¬ p92 := fun h => b281 h t116
    have f131 : ¬ p131 := fun h => b305 t116 h
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f108 : ¬ p108 := fun h => b279 t93 h
    have f65 : ¬ p65 := fun h => b513 h f17 t44 f92 f108 f36 f59 f6 f91 f117 f113 f14 f43 f35
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f24 : ¬ p24 := fun h => b126 h t66
    have f132 : ¬ p132 := fun h => b231 t66 h
    have t130 : p130 := Classical.byContradiction (fun h => b43 h f131 f132)
    have f31 : ¬ p31 := fun h => b154 h t130
    have f106 : ¬ p106 := fun h => b289 h t130
    have t107 : p107 := Classical.byContradiction (fun h => b475 t130 f91 f117 h)
    have f86 : ¬ p86 := fun h => b272 h t107
    have f89 : ¬ p89 := fun h => b275 h t107
    have f33 : ¬ p33 := fun h => b514 h f113 f45 f115 t34 f65 f86 f14 t44 f132 f92 f108 f36
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f8 : ¬ p8 := fun h => b74 h t32
    have f23 : ¬ p23 := fun h => b122 h t32
    have f90 : ¬ p90 := fun h => b515 h f23 f65 f132 f31 f89 f17 f59 f43 f35
    have t22 : p22 := Classical.byContradiction (fun h => b7 h f23 f24)
    have t88 : p88 := Classical.byContradiction (fun h => b29 h f89 f90)
    have f16 : ¬ p16 := fun h => b112 h t88
    have f94 : ¬ p94 := fun h => b127 t22 h
    have t60 : p60 := Classical.byContradiction (fun h => b411 t44 f132 f92 f108 f90 h f36)
    have t18 : p18 := Classical.byContradiction (fun h => b5 f16 f17 h)
    have f9 : ¬ p9 := fun h => b72 h t18
    have f12 : ¬ p12 := fun h => b90 h t60
    have f87 : ¬ p87 := fun h => b219 t60 h
    have f95 : ¬ p95 := fun h => b447 h f14 f9
    have t7 : p7 := Classical.byContradiction (fun h => b2 h f8 f9)
    have t85 : p85 := Classical.byContradiction (fun h => b28 h f86 f87)
    have f103 : ¬ p103 := fun h => b268 t85 h
    exact b388 f95 f103 f12 f106 f92 f113 f45 f94 t7 f33
  have b517 : p60 → (¬ p130) → (¬ p22) → False := by
    intro t60 f130 f22
    have f12 : ¬ p12 := fun h => b90 h t60
    have f87 : ¬ p87 := fun h => b219 t60 h
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have f2 : ¬ p2 := fun h => b47 h t20
    have f41 : ¬ p41 := fun h => b424 h f127
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f129 : ¬ p129 := fun h => b57 t3 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have f91 : ¬ p91 := fun h => b178 t40 h
    have f92 : ¬ p92 := fun h => b284 h t128
    have t86 : p86 := Classical.byContradiction (fun h => b459 h f87 f92 f127)
    have t55 : p55 := Classical.byContradiction (fun h => b467 t86 h f12)
    have t99 : p99 := Classical.byContradiction (fun h => b489 t86 h f12)
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f10 : ¬ p10 := fun h => b85 h t55
    have f24 : ¬ p24 := fun h => b132 h t99
    have f64 : ¬ p64 := fun h => b208 t55 h
    have f117 : ¬ p117 := fun h => b282 t93 h
    have t11 : p11 := Classical.byContradiction (fun h => b3 f10 h f12)
    have t23 : p23 := Classical.byContradiction (fun h => b7 f22 h f24)
    have f35 : ¬ p35 := fun h => b83 t11 h
    have f65 : ¬ p65 := fun h => b125 t23 h
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f36 : ¬ p36 := fun h => b162 h t66
    have f132 : ¬ p132 := fun h => b231 t66 h
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f115 : ¬ p115 := fun h => b163 t34 h
    have f116 : ¬ p116 := fun h => b305 h t131
    exact b38 f115 f116 f117
  have b518 : p65 → (¬ p22) → p31 → (¬ p59) → (¬ p43) → False := by
    intro t65 f22 t31 f59 f43
    have f23 : ¬ p23 := fun h => b125 h t65
    have f130 : ¬ p130 := fun h => b154 t31 h
    have f35 : ¬ p35 := fun h => b161 h t65
    have f56 : ¬ p56 := fun h => b209 h t65
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have f60 : ¬ p60 := fun h => b517 h f130 f22
    have t24 : p24 := Classical.byContradiction (fun h => b7 f22 f23 h)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f99 : ¬ p99 := fun h => b132 t24 h
    have f85 : ¬ p85 := fun h => b217 t58 h
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have f41 : ¬ p41 := fun h => b424 h f127
    have t12 : p12 := Classical.byContradiction (fun h => b490 h f99 f59 f85 f43 f35)
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f57 : ¬ p57 := fun h => b87 t12 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t55 : p55 := Classical.byContradiction (fun h => b18 h f56 f57)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have t68 : p68 := Classical.byContradiction (fun h => b370 t55 f99 h)
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have f77 : ¬ p77 := fun h => b233 t68 h
    have f78 : ¬ p78 := fun h => b255 h t81
    exact b25 f76 f77 f78
  have b519 : p35 → (¬ p43) → False := by
    intro t35 f43
    have f44 : ¬ p44 := fun h => b158 t35 h
    have f116 : ¬ p116 := fun h => b164 t35 h
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have t45 : p45 := Classical.byContradiction (fun h => b14 f43 f44 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f114 : ¬ p114 := fun h => b186 t45 h
    have f41 : ¬ p41 := fun h => b424 h f127
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f129 : ¬ p129 := fun h => b57 t3 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have f91 : ¬ p91 := fun h => b178 t40 h
    have f92 : ¬ p92 := fun h => b284 h t128
    have t117 : p117 := Classical.byContradiction (fun h => b422 h f116 f114 f92 f127)
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    exact b282 t93 t117
  have b520 : p64 → (¬ p35) → (¬ p59) → False := by
    intro t64 f35 f59
    have f22 : ¬ p22 := fun h => b124 h t64
    have f34 : ¬ p34 := fun h => b160 h t64
    have f55 : ¬ p55 := fun h => b208 h t64
    have f130 : ¬ p130 := fun h => b229 t64 h
    have f60 : ¬ p60 := fun h => b517 h f130 f22
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f12 : ¬ p12 := fun h => b84 h t36
    have f86 : ¬ p86 := fun h => b467 h f55 f12
    exact b477 t58 f55 f86 f12
  have b521 : p31 → (¬ p59) → (¬ p130) → False := by
    intro t31 f59 f130
    have f22 : ¬ p22 := fun h => b121 h t31
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have f60 : ¬ p60 := fun h => b517 h f130 f22
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f43 : ¬ p43 := fun h => b181 h t58
    have f41 : ¬ p41 := fun h => b424 h f127
    have f65 : ¬ p65 := fun h => b518 h f22 t31 f59 f43
    have f35 : ¬ p35 := fun h => b519 h f43
    have f64 : ¬ p64 := fun h => b520 h f35 f59
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f129 : ¬ p129 := fun h => b57 t3 h
    have f24 : ¬ p24 := fun h => b126 h t66
    have f36 : ¬ p36 := fun h => b162 h t66
    have f132 : ¬ p132 := fun h => b231 t66 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have f91 : ¬ p91 := fun h => b178 t40 h
    have f92 : ¬ p92 := fun h => b284 h t128
    have t108 : p108 := Classical.byContradiction (fun h => b417 t31 f60 f24 f36 f92 f127 h f132)
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    exact b279 t93 t108
  have b522 : p89 → (¬ p130) → False := by
    intro t89 f130
    have f17 : ¬ p17 := fun h => b113 h t89
    have f32 : ¬ p32 := fun h => b152 h t89
    have f59 : ¬ p59 := fun h => b221 h t89
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have f31 : ¬ p31 := fun h => b521 h f59 f130
    have t33 : p33 := Classical.byContradiction (fun h => b10 f31 f32 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f132 : ¬ p132 := fun h => b156 t33 h
    have f41 : ¬ p41 := fun h => b424 h f127
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t131 : p131 := Classical.byContradiction (fun h => b43 f130 h f132)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f129 : ¬ p129 := fun h => b57 t3 h
    have f65 : ¬ p65 := fun h => b230 h t131
    have f116 : ¬ p116 := fun h => b305 h t131
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have f91 : ¬ p91 := fun h => b178 t40 h
    have f92 : ¬ p92 := fun h => b284 h t128
    have f113 : ¬ p113 := fun h => b302 h t128
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f117 : ¬ p117 := fun h => b282 t93 h
    have t114 : p114 := Classical.byContradiction (fun h => b422 f117 f116 h f92 f127)
    have t115 : p115 := Classical.byContradiction (fun h => b38 h f116 f117)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f34 : ¬ p34 := fun h => b163 h t115
    have f14 : ¬ p14 := fun h => b356 h f6
    have f43 : ¬ p43 := fun h => b504 h f91 f6 t114 f117 f113 f14 f17
    have f35 : ¬ p35 := fun h => b519 h f43
    have f64 : ¬ p64 := fun h => b520 h f35 f59
    have t36 : p36 := Classical.byContradiction (fun h => b11 f34 f35 h)
    have t66 : p66 := Classical.byContradiction (fun h => b21 f64 f65 h)
    exact b162 t36 t66
  have b523 : p31 → (¬ p60) → (¬ p130) → (¬ p88) → False := by
    intro t31 f60 f130 f88
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have t59 : p59 := Classical.byContradiction (fun h => b521 t31 h f130)
    have f89 : ¬ p89 := fun h => b522 h f130
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f11 : ¬ p11 := fun h => b89 h t59
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have f108 : ¬ p108 := fun h => b276 t90 h
    have f41 : ¬ p41 := fun h => b424 h f127
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f129 : ¬ p129 := fun h => b57 t3 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have f92 : ¬ p92 := fun h => b284 h t128
    have f113 : ¬ p113 := fun h => b302 h t128
    have f117 : ¬ p117 := fun h => b423 h f108 f130 f92
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have f78 : ¬ p78 := fun h => b255 h t81
    have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
    have f68 : ¬ p68 := fun h => b233 h t77
    have f112 : ¬ p112 := fun h => b395 h f88 f68 f11 f60 f130 f117
    have t114 : p114 := Classical.byContradiction (fun h => b37 f112 f113 h)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f45 : ¬ p45 := fun h => b186 h t114
    exact b401 t31 f11 f60 f68 f45 f130 f117 f6
  have b524 : p59 → (¬ p12) → False := by
    intro t59 f12
    have f11 : ¬ p11 := fun h => b89 h t59
    have f86 : ¬ p86 := fun h => b218 t59 h
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have t10 : p10 := Classical.byContradiction (fun h => b3 h f11 f12)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f103 : ¬ p103 := fun h => b91 t10 h
    have t92 : p92 := Classical.byContradiction (fun h => b405 f103 h f127 f86)
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f129 : ¬ p129 := fun h => b57 t3 h
    have f128 : ¬ p128 := fun h => b284 t92 h
    exact b42 f127 f128 f129
  have b525 : p36 → p90 → (¬ p23) → (¬ p35) → (¬ p31) → (¬ p89) → (¬ p60) → False := by
    intro t36 t90 f23 f35 f31 f89 f60
    have f12 : ¬ p12 := fun h => b84 h t36
    have f45 : ¬ p45 := fun h => b159 t36 h
    have f59 : ¬ p59 := fun h => b524 h f12
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f43 : ¬ p43 := fun h => b181 h t58
    have t17 : p17 := Classical.byContradiction (fun h => b508 t90 f23 f12 f59 f43 f35 f31 f89 h)
    have t44 : p44 := Classical.byContradiction (fun h => b14 f43 h f45)
    exact b110 t17 t44
  have b526 : p59 → (¬ p88) → (¬ p60) → (¬ p130) → (¬ p36) → (¬ p115) → False := by
    intro t59 f88 f60 f130 f36 f115
    have f11 : ¬ p11 := fun h => b89 h t59
    have f44 : ¬ p44 := fun h => b182 h t59
    have f89 : ¬ p89 := fun h => b221 t59 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f114 : ¬ p114 := fun h => b365 h f36 f115 f44
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have f31 : ¬ p31 := fun h => b523 h f60 f130 f88
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f33 : ¬ p33 := fun h => b153 h t90
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have f41 : ¬ p41 := fun h => b424 h f127
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f129 : ¬ p129 := fun h => b57 t3 h
    have f131 : ¬ p131 := fun h => b155 t32 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have f113 : ¬ p113 := fun h => b302 h t128
    have f117 : ¬ p117 := fun h => b306 h t132
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have t112 : p112 := Classical.byContradiction (fun h => b37 h f113 f114)
    have f78 : ¬ p78 := fun h => b255 h t81
    have t68 : p68 := Classical.byContradiction (fun h => b395 t112 f88 h f11 f60 f130 f117)
    have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
    exact b233 t68 t77
  have b527 : (¬ p57) → (¬ p56) → (¬ p60) → (¬ p10) → False := by
    intro f57 f56 f60 f10
    have t55 : p55 := Classical.byContradiction (fun h => b18 h f56 f57)
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have f2 : ¬ p2 := fun h => b47 h t20
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have f41 : ¬ p41 := fun h => b424 h f127
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f129 : ¬ p129 := fun h => b57 t3 h
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f91 : ¬ p91 := fun h => b178 t40 h
    have f80 : ¬ p80 := fun h => b260 h t83
    have f92 : ¬ p92 := fun h => b284 h t128
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
    have f78 : ¬ p78 := fun h => b255 h t81
    have f108 : ¬ p108 := fun h => b279 t93 h
    have t68 : p68 := Classical.byContradiction (fun h => b419 t55 f127 f92 h f57 f60 f108 f10)
    have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
    exact b233 t68 t77
  have b528 : p65 → (¬ p60) → (¬ p88) → (¬ p130) → p90 → (¬ p23) → (¬ p31) → (¬ p89) → False := by
    intro t65 f60 f88 f130 t90 f23 f31 f89
    have f35 : ¬ p35 := fun h => b161 h t65
    have f56 : ¬ p56 := fun h => b209 h t65
    have f36 : ¬ p36 := fun h => b525 h t90 f23 f35 f31 f89 f60
    have t34 : p34 := Classical.byContradiction (fun h => b11 h f35 f36)
    have f10 : ¬ p10 := fun h => b82 h t34
    have f43 : ¬ p43 := fun h => b157 t34 h
    have f115 : ¬ p115 := fun h => b163 t34 h
    have f59 : ¬ p59 := fun h => b526 h f88 f60 f130 f36 f115
    have t57 : p57 := Classical.byContradiction (fun h => b527 h f56 f60 f10)
    have t58 : p58 := Classical.byContradiction (fun h => b19 h f59 f60)
    have f12 : ¬ p12 := fun h => b87 h t57
    have f99 : ¬ p99 := fun h => b216 t57 h
    have f85 : ¬ p85 := fun h => b217 t58 h
    exact b490 f12 f99 f59 f85 f43 f35
  have b529 : (¬ p12) → (¬ p55) → False := by
    intro f12 f55
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have f59 : ¬ p59 := fun h => b524 h f12
    have f2 : ¬ p2 := fun h => b47 h t20
    have f41 : ¬ p41 := fun h => b424 h f127
    have t85 : p85 := Classical.byContradiction (fun h => b492 f12 h f59 f55)
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f40 : ¬ p40 := fun h => b175 h t85
    exact b13 f40 f41 f42
  have b530 : p106 → False := by
    intro t106
    have f88 : ¬ p88 := fun h => b274 h t106
    have f91 : ¬ p91 := fun h => b277 h t106
    have f130 : ¬ p130 := fun h => b289 t106 h
    have t121 : p121 := Classical.byContradiction (fun h => b313 h)
    have t20 : p20 := Classical.byContradiction (fun h => b314 h)
    have f1 : ¬ p1 := fun h => b466 h
    have f127 : ¬ p127 := fun h => b516 h
    have f89 : ¬ p89 := fun h => b522 h f130
    have t90 : p90 := Classical.byContradiction (fun h => b29 f88 f89 h)
    have f2 : ¬ p2 := fun h => b47 h t20
    have f33 : ¬ p33 := fun h => b153 h t90
    have f60 : ¬ p60 := fun h => b222 h t90
    have f76 : ¬ p76 := fun h => b256 h t121
    have f82 : ¬ p82 := fun h => b265 h t121
    have f41 : ¬ p41 := fun h => b424 h f127
    have f31 : ¬ p31 := fun h => b523 h f60 f130 f88
    have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
    have t32 : p32 := Classical.byContradiction (fun h => b10 f31 h f33)
    have f42 : ¬ p42 := fun h => b51 t3 h
    have f84 : ¬ p84 := fun h => b54 t3 h
    have f129 : ¬ p129 := fun h => b57 t3 h
    have f23 : ¬ p23 := fun h => b122 h t32
    have f131 : ¬ p131 := fun h => b155 t32 h
    have f65 : ¬ p65 := fun h => b528 h f60 f88 f130 t90 f23 f31 f89
    have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
    have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
    have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
    have t132 : p132 := Classical.byContradiction (fun h => b43 f130 f131 h)
    have f79 : ¬ p79 := fun h => b172 t40 h
    have f66 : ¬ p66 := fun h => b231 h t132
    have f80 : ¬ p80 := fun h => b260 h t83
    have f92 : ¬ p92 := fun h => b284 h t128
    have f113 : ¬ p113 := fun h => b302 h t128
    have f117 : ¬ p117 := fun h => b306 h t132
    have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
    have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
    have f34 : ¬ p34 := fun h => b160 h t64
    have f55 : ¬ p55 := fun h => b208 h t64
    have f78 : ¬ p78 := fun h => b255 h t81
    have t12 : p12 := Classical.byContradiction (fun h => b529 h f55)
    have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
    have f36 : ¬ p36 := fun h => b84 t12 h
    have f68 : ¬ p68 := fun h => b233 h t77
    have t35 : p35 := Classical.byContradiction (fun h => b11 f34 h f36)
    have f11 : ¬ p11 := fun h => b83 h t35
    have f116 : ¬ p116 := fun h => b164 t35 h
    have f112 : ¬ p112 := fun h => b395 h f88 f68 f11 f60 f130 f117
    have t114 : p114 := Classical.byContradiction (fun h => b422 f117 f116 h f92 f127)
    have t43 : p43 := Classical.byContradiction (fun h => b519 t35 h)
    have f6 : ¬ p6 := fun h => b66 h t114
    have f14 : ¬ p14 := fun h => b356 h f6
    have f4 : ¬ p4 := fun h => b495 h f91 f112 f6 f14
    have t17 : p17 := Classical.byContradiction (fun h => b504 t43 f91 f6 t114 f117 f113 f14 h)
    have t5 : p5 := Classical.byContradiction (fun h => b1 f4 h f6)
    exact b62 t5 t17
  have t121 : p121 := Classical.byContradiction (fun h => b313 h)
  have t20 : p20 := Classical.byContradiction (fun h => b314 h)
  have f1 : ¬ p1 := fun h => b466 h
  have f127 : ¬ p127 := fun h => b516 h
  have f106 : ¬ p106 := fun h => b530 h
  have f2 : ¬ p2 := fun h => b47 h t20
  have f76 : ¬ p76 := fun h => b256 h t121
  have f82 : ¬ p82 := fun h => b265 h t121
  have f41 : ¬ p41 := fun h => b424 h f127
  have t3 : p3 := Classical.byContradiction (fun h => b0 f1 f2 h)
  have f42 : ¬ p42 := fun h => b51 t3 h
  have f84 : ¬ p84 := fun h => b54 t3 h
  have f129 : ¬ p129 := fun h => b57 t3 h
  have t40 : p40 := Classical.byContradiction (fun h => b13 h f41 f42)
  have t83 : p83 := Classical.byContradiction (fun h => b27 f82 h f84)
  have t128 : p128 := Classical.byContradiction (fun h => b42 f127 h f129)
  have f79 : ¬ p79 := fun h => b172 t40 h
  have f91 : ¬ p91 := fun h => b178 t40 h
  have f80 : ¬ p80 := fun h => b260 h t83
  have f92 : ¬ p92 := fun h => b284 h t128
  have f113 : ¬ p113 := fun h => b302 h t128
  have t81 : p81 := Classical.byContradiction (fun h => b26 f79 f80 h)
  have t93 : p93 := Classical.byContradiction (fun h => b30 f91 f92 h)
  have f78 : ¬ p78 := fun h => b255 h t81
  have f108 : ¬ p108 := fun h => b279 t93 h
  have t77 : p77 := Classical.byContradiction (fun h => b25 f76 h f78)
  have t107 : p107 := Classical.byContradiction (fun h => b35 f106 h f108)
  have f68 : ¬ p68 := fun h => b233 h t77
  have f86 : ¬ p86 := fun h => b272 h t107
  have f89 : ¬ p89 := fun h => b275 h t107
  have t103 : p103 := Classical.byContradiction (fun h => b405 h f92 f127 f86)
  have t87 : p87 := Classical.byContradiction (fun h => b459 f86 h f92 f127)
  have f10 : ¬ p10 := fun h => b91 h t103
  have f60 : ¬ p60 := fun h => b219 h t87
  have f67 : ¬ p67 := fun h => b235 h t103
  have t69 : p69 := Classical.byContradiction (fun h => b22 f67 f68 h)
  have f57 : ¬ p57 := fun h => b213 h t69
  have f55 : ¬ p55 := fun h => b419 h f127 f92 f68 f57 f60 f108 f10
  have t56 : p56 := Classical.byContradiction (fun h => b527 f57 h f60 f10)
  have t12 : p12 := Classical.byContradiction (fun h => b529 h f55)
  have f36 : ¬ p36 := fun h => b84 t12 h
  have f65 : ¬ p65 := fun h => b209 t56 h
  have t44 : p44 := Classical.byContradiction (fun h => b368 f113 f89 f106 h f36 f127 f92 f57 f68)
  have f66 : ¬ p66 := fun h => b421 h f92 f108 f60 f36 f57 f68 f127 f65 f55
  have t64 : p64 := Classical.byContradiction (fun h => b21 h f65 f66)
  have f35 : ¬ p35 := fun h => b158 h t44
  have f59 : ¬ p59 := fun h => b182 t44 h
  exact b520 t64 f35 f59
