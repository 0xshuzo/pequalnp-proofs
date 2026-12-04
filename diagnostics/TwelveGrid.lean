import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_238.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {K : Type*} [Field K]

def row (c : Fin 12 → K) (k : ℕ) : K :=
  c 0 * (0:K)^k + c 1 * (1:K)^k + c 2 * (2:K)^k + c 3 * (3:K)^k + c 4 * (4:K)^k + c 5 * (5:K)^k + c 6 * (6:K)^k + c 7 * (7:K)^k + c 8 * (8:K)^k + c 9 * (9:K)^k + c 10 * (10:K)^k + c 11 * (11:K)^k

theorem recover (c : Fin 12 → K) (hp : (39916800 : K) ≠ 0)
    (h : ∀ k : Fin 12, row c k.val = 0) : ∀ i, c i=0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  norm_num [row] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have r0 : (39916800 : K) * c 0=0 := by
    linear_combination (39916800 : K) * h0 + (-120543840 : K) * h1 + (150917976 : K) * h2 + (-105258076 : K) * h3 + (45995730 : K) * h4 + (-13339535 : K) * h5 + (2637558 : K) * h6 + (-357423 : K) * h7 + (32670 : K) * h8 + (-1925 : K) * h9 + (66 : K) * h10 + (-1 : K) * h11
  have r1 : (39916800 : K) * c 1=0 := by
    linear_combination (439084800 : K) * h1 + (-886897440 : K) * h2 + (773200296 : K) * h3 + (-384638540 : K) * h4 + (121314490 : K) * h5 + (-25420395 : K) * h6 + (3592743 : K) * h7 + (-338910 : K) * h8 + (20460 : K) * h9 + (-715 : K) * h10 + (11 : K) * h11
  have r2 : (39916800 : K) * c 2=0 := by
    linear_combination (-1097712000 : K) * h1 + (2766099600 : K) * h2 + (-2767194540 : K) * h3 + (1510999820 : K) * h4 + (-509382665 : K) * h5 + (112145880 : K) * h6 + (-16459905 : K) * h7 + (1599180 : K) * h8 + (-98835 : K) * h9 + (3520 : K) * h10 + (-55 : K) * h11
  have r3 : (39916800 : K) * c 3=0 := by
    linear_combination (2195424000 : K) * h1 + (-5898103200 : K) * h2 + (6334454280 : K) * h3 + (-3677709420 : K) * h4 + (1303862010 : K) * h5 + (-299053755 : K) * h6 + (45381105 : K) * h7 + (-4531230 : K) * h8 + (286440 : K) * h9 + (-10395 : K) * h10 + (165 : K) * h11
  have r4 : (39916800 : K) * c 4=0 := by
    linear_combination (-3293136000 : K) * h1 + (9121582800 : K) * h2 + (-10170337320 : K) * h3 + (6141206940 : K) * h4 + (-2259345990 : K) * h5 + (535675140 : K) * h6 + (-83679750 : K) * h7 + (8567460 : K) * h8 + (-553410 : K) * h9 + (20460 : K) * h10 + (-330 : K) * h11
  have r5 : (39916800 : K) * c 5=0 := by
    linear_combination (3688312320 : K) * h1 + (-10400588352 : K) * h2 + (11864703312 : K) * h3 + (-7352905560 : K) * h4 + (2779424340 : K) * h5 + (-676688166 : K) * h6 + (108372726 : K) * h7 + (-11351340 : K) * h8 + (748440 : K) * h9 + (-28182 : K) * h10 + (462 : K) * h11
  have r6 : (39916800 : K) * c 6=0 := by
    linear_combination (-3073593600 : K) * h1 + (8769610080 : K) * h2 + (-10159082472 : K) * h3 + (6411691440 : K) * h4 + (-2473055970 : K) * h5 + (614968200 : K) * h6 + (-100597266 : K) * h7 + (10755360 : K) * h8 + (-723030 : K) * h9 + (27720 : K) * h10 + (-462 : K) * h11
  have r7 : (39916800 : K) * c 7=0 := by
    linear_combination (1881792000 : K) * h1 + (-5413953600 : K) * h2 + (6341282640 : K) * h3 + (-4056268920 : K) * h4 + (1588903140 : K) * h5 + (-401877630 : K) * h6 + (66930930 : K) * h7 + (-7288380 : K) * h8 + (498960 : K) * h9 + (-19470 : K) * h10 + (330 : K) * h11
  have r8 : (39916800 : K) * c 8=0 := by
    linear_combination (-823284000 : K) * h1 + (2383306200 : K) * h2 + (-2814769980 : K) * h3 + (1819101570 : K) * h4 + (-721274235 : K) * h5 + (184968630 : K) * h6 + (-31278555 : K) * h7 + (3462030 : K) * h8 + (-241065 : K) * h9 + (9570 : K) * h10 + (-165 : K) * h11
  have r9 : (39916800 : K) * c 9=0 := by
    linear_combination (243936000 : K) * h1 + (-709552800 : K) * h2 + (843437320 : K) * h3 + (-549528540 : K) * h4 + (220026290 : K) * h5 + (-57072015 : K) * h6 + (9777075 : K) * h7 + (-1097910 : K) * h8 + (77660 : K) * h9 + (-3135 : K) * h10 + (55 : K) * h11
  have r10 : (39916800 : K) * c 10=0 := by
    linear_combination (-43908480 : K) * h1 + (128207376 : K) * h2 + (-153189036 : K) * h3 + (100464980 : K) * h4 + (-40548805 : K) * h5 + (10618608 : K) * h6 + (-1839453 : K) * h7 + (209220 : K) * h8 + (-15015 : K) * h9 + (616 : K) * h10 + (-11 : K) * h11
  have r11 : (39916800 : K) * c 11=0 := by
    linear_combination (3628800 : K) * h1 + (-10628640 : K) * h2 + (12753576 : K) * h3 + (-8409500 : K) * h4 + (3416930 : K) * h5 + (-902055 : K) * h6 + (157773 : K) * h7 + (-18150 : K) * h8 + (1320 : K) * h9 + (-55 : K) * h10 + (1 : K) * h11
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp r0).resolve_left hp
  · exact (mul_eq_zero.mp r1).resolve_left hp
  · exact (mul_eq_zero.mp r2).resolve_left hp
  · exact (mul_eq_zero.mp r3).resolve_left hp
  · exact (mul_eq_zero.mp r4).resolve_left hp
  · exact (mul_eq_zero.mp r5).resolve_left hp
  · exact (mul_eq_zero.mp r6).resolve_left hp
  · exact (mul_eq_zero.mp r7).resolve_left hp
  · exact (mul_eq_zero.mp r8).resolve_left hp
  · exact (mul_eq_zero.mp r9).resolve_left hp
  · exact (mul_eq_zero.mp r10).resolve_left hp
  · exact (mul_eq_zero.mp r11).resolve_left hp

def gridCoeff (w : Fin 3 → Fin 4 → K) : ℕ → K
  | 0 => w 0 0^3
  | 1 => 3 * w 0 0^2 * w 0 1 + w 1 0^3
  | 2 => 3 * w 0 0^2 * w 0 2 + 3 * w 0 0 * w 0 1^2 + 3 * w 1 0^2 * w 1 1 + w 2 0^3
  | 3 => 3 * w 0 0^2 * w 0 3 + 6 * w 0 0 * w 0 1 * w 0 2 + w 0 1^3 + 3 * w 1 0^2 * w 1 2 + 3 * w 1 0 * w 1 1^2 + 3 * w 2 0^2 * w 2 1
  | 4 => 6 * w 0 0 * w 0 1 * w 0 3 + 3 * w 0 0 * w 0 2^2 + 3 * w 0 1^2 * w 0 2 + 3 * w 1 0^2 * w 1 3 + 6 * w 1 0 * w 1 1 * w 1 2 + w 1 1^3 + 3 * w 2 0^2 * w 2 2 + 3 * w 2 0 * w 2 1^2
  | 5 => 6 * w 0 0 * w 0 2 * w 0 3 + 3 * w 0 1^2 * w 0 3 + 3 * w 0 1 * w 0 2^2 + 6 * w 1 0 * w 1 1 * w 1 3 + 3 * w 1 0 * w 1 2^2 + 3 * w 1 1^2 * w 1 2 + 3 * w 2 0^2 * w 2 3 + 6 * w 2 0 * w 2 1 * w 2 2 + w 2 1^3
  | 6 => 3 * w 0 0 * w 0 3^2 + 6 * w 0 1 * w 0 2 * w 0 3 + w 0 2^3 + 6 * w 1 0 * w 1 2 * w 1 3 + 3 * w 1 1^2 * w 1 3 + 3 * w 1 1 * w 1 2^2 + 6 * w 2 0 * w 2 1 * w 2 3 + 3 * w 2 0 * w 2 2^2 + 3 * w 2 1^2 * w 2 2
  | 7 => 3 * w 0 1 * w 0 3^2 + 3 * w 0 2^2 * w 0 3 + 3 * w 1 0 * w 1 3^2 + 6 * w 1 1 * w 1 2 * w 1 3 + w 1 2^3 + 6 * w 2 0 * w 2 2 * w 2 3 + 3 * w 2 1^2 * w 2 3 + 3 * w 2 1 * w 2 2^2
  | 8 => 3 * w 0 2 * w 0 3^2 + 3 * w 1 1 * w 1 3^2 + 3 * w 1 2^2 * w 1 3 + 3 * w 2 0 * w 2 3^2 + 6 * w 2 1 * w 2 2 * w 2 3 + w 2 2^3
  | 9 => w 0 3^3 + 3 * w 1 2 * w 1 3^2 + 3 * w 2 1 * w 2 3^2 + 3 * w 2 2^2 * w 2 3
  | 10 => w 1 3^3 + 3 * w 2 2 * w 2 3^2
  | 11 => w 2 3^3
  | _ => 0

/-- On the twelve-slot specialization 3j+i, the first twelve normalized cube moments
have no projective common root in any field of characteristic zero or greater than eleven. -/
theorem basepoint (w : Fin 3 → Fin 4 → K) (hp : (39916800 : K) ≠ 0)
    (mom : ∀ k : Fin 12, row (fun j => gridCoeff w j.val) k.val=0) :
    ∀ i j, w i j=0 := by
  have h := recover (fun j : Fin 12 => gridCoeff w j.val) hp mom
  have z0 : w 0 0=0 := by
    have v := h 0
    simpa [gridCoeff] using v
  have z1 : w 1 0=0 := by
    have v := h 1
    simpa [gridCoeff, z0] using v
  have z2 : w 2 0=0 := by
    have v := h 2
    simpa [gridCoeff, z0, z1] using v
  have z3 : w 0 1=0 := by
    have v := h 3
    simpa [gridCoeff, z0, z1, z2] using v
  have z4 : w 1 1=0 := by
    have v := h 4
    simpa [gridCoeff, z0, z1, z2, z3] using v
  have z5 : w 2 1=0 := by
    have v := h 5
    simpa [gridCoeff, z0, z1, z2, z3, z4] using v
  have z6 : w 0 2=0 := by
    have v := h 6
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5] using v
  have z7 : w 1 2=0 := by
    have v := h 7
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5, z6] using v
  have z8 : w 2 2=0 := by
    have v := h 8
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5, z6, z7] using v
  have z9 : w 0 3=0 := by
    have v := h 9
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5, z6, z7, z8] using v
  have z10 : w 1 3=0 := by
    have v := h 10
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] using v
  have z11 : w 2 3=0 := by
    have v := h 11
    simpa [gridCoeff, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10] using v
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end PEqualNP.Outside.L_gct_238.Grid
