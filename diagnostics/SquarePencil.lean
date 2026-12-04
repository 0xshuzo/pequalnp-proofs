import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_238.SquarePencil
set_option maxHeartbeats 0
set_option maxRecDepth 32768
structure Term where
  mult : Nat
  i : Fin 12
  j : Fin 12
  k : Fin 12
def negative (s : Nat) (p : Term) : Bool :=
  (s.testBit p.i.val ^^ s.testBit p.j.val) ^^ s.testBit p.k.val
def mon (u : Fin 12 → ℝ) (p : Term) : ℝ :=
  (p.mult : ℝ) * u p.i * u p.j * u p.k
def ev (s : Nat) (u : Fin 12 → ℝ) : List Term → ℝ
  | [] => 0
  | p::l => (if negative s p then -(mon u p) else mon u p) + ev s u l
def terms : Nat → List Term
  | 0 => [⟨1,4,4,4⟩,⟨1,8,8,8⟩]
  | 1 => [⟨3,4,4,5⟩]
  | 2 => [⟨3,4,5,5⟩]
  | 3 => [⟨1,0,0,0⟩,⟨1,5,5,5⟩,⟨3,8,8,9⟩]
  | 4 => [⟨3,4,4,6⟩]
  | 5 => [⟨3,0,0,1⟩,⟨6,4,5,6⟩]
  | 6 => [⟨3,5,5,6⟩,⟨3,8,8,10⟩,⟨3,8,9,9⟩]
  | 7 => [⟨3,0,0,2⟩,⟨3,0,1,1⟩,⟨3,4,4,7⟩]
  | 8 => [⟨3,0,0,3⟩,⟨6,4,5,7⟩,⟨3,4,6,6⟩,⟨3,8,8,11⟩]
  | 9 => [⟨6,0,1,2⟩,⟨1,1,1,1⟩,⟨3,5,5,7⟩,⟨3,5,6,6⟩,⟨6,8,9,10⟩,⟨1,9,9,9⟩]
  | 10 => [⟨6,0,1,3⟩]
  | 11 => [⟨3,0,2,2⟩,⟨3,1,1,2⟩,⟨6,4,6,7⟩,⟨6,8,9,11⟩]
  | 12 => [⟨6,0,2,3⟩,⟨3,1,1,3⟩,⟨6,5,6,7⟩,⟨1,6,6,6⟩,⟨3,8,10,10⟩,⟨3,9,9,10⟩]
  | 13 => [⟨3,0,3,3⟩,⟨3,1,2,2⟩]
  | 14 => [⟨6,1,2,3⟩,⟨3,4,7,7⟩,⟨6,8,10,11⟩,⟨3,9,9,11⟩]
  | 15 => [⟨3,1,3,3⟩,⟨1,2,2,2⟩,⟨3,5,7,7⟩,⟨3,6,6,7⟩,⟨3,9,10,10⟩]
  | 16 => [⟨3,2,2,3⟩,⟨3,8,11,11⟩]
  | 17 => [⟨3,2,3,3⟩,⟨6,9,10,11⟩]
  | 18 => [⟨1,3,3,3⟩,⟨3,6,7,7⟩,⟨1,10,10,10⟩]
  | 19 => [⟨3,9,11,11⟩]
  | 20 => [⟨3,10,10,11⟩]
  | 21 => [⟨1,7,7,7⟩]
  | 22 => [⟨3,10,11,11⟩]
  | 24 => [⟨1,11,11,11⟩]
  | _ => []
def bar : Nat → Int
  | 0 => 23
  | 1 => -528
  | 2 => 5796
  | 3 => -40480
  | 4 => 201894
  | 5 => -765072
  | 6 => 2288132
  | 7 => -5537664
  | 8 => 11032065
  | 9 => -18305056
  | 10 => 25496328
  | 11 => -29953728
  | 12 => 29745716
  | 13 => -24961440
  | 14 => 17651304
  | 15 => -10460032
  | 16 => 5148297
  | 17 => -2076624
  | 18 => 672980
  | 19 => -170016
  | 20 => 31878
  | 21 => -4048
  | 22 => 276
  | 24 => -1
  | _ => 0
def coeff (s : Nat) (u : Fin 12 → ℝ) (e : Nat) := ev s u (terms e)
def line (s : Nat) (u : Fin 12 → ℝ) (c d : ℝ) : Prop :=
  ∀ e : Nat, coeff s u e = (bar e : ℝ) * (c + d * e)
private theorem hard2136 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 2136 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h13 := h 13
  norm_num [coeff, terms, ev, mon, negative, bar] at h13
  have h15 := h 15
  norm_num [coeff, terms, ev, mon, negative, bar] at h15
  have hp : 0 ≤ 232683 * u 0 * u 3 * u 3 + 232683 * u 1 * u 2 * u 2 + 135660 * u 2 * u 2 * u 2 + 813960 * u 4 * u 5 * u 6 + 406980 * u 5 * u 7 * u 7 + 406980 * u 6 * u 6 * u 7 + 406980 * u 9 * u 10 * u 10 + 406980 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 := by positivity
  have eq : 232683 * u 0 * u 3 * u 3 + 232683 * u 1 * u 2 * u 2 + 135660 * u 2 * u 2 * u 2 + 813960 * u 4 * u 5 * u 6 + 406980 * u 5 * u 7 * u 7 + 406980 * u 6 * u 6 * u 7 + 406980 * u 9 * u 10 * u 10 + 406980 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 = (-12384194111520 : ℝ)*d := by
    linear_combination (135660 : ℝ) * h5 + (135660 : ℝ) * h10 + (77561 : ℝ) * h13 + (135660 : ℝ) * h15
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard2264 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 2264 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h1 := h 1
  norm_num [coeff, terms, ev, mon, negative, bar] at h1
  have h3 := h 3
  norm_num [coeff, terms, ev, mon, negative, bar] at h3
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h6 := h 6
  norm_num [coeff, terms, ev, mon, negative, bar] at h6
  have h7 := h 7
  norm_num [coeff, terms, ev, mon, negative, bar] at h7
  have h8 := h 8
  norm_num [coeff, terms, ev, mon, negative, bar] at h8
  have h9 := h 9
  norm_num [coeff, terms, ev, mon, negative, bar] at h9
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h11 := h 11
  norm_num [coeff, terms, ev, mon, negative, bar] at h11
  have h13 := h 13
  norm_num [coeff, terms, ev, mon, negative, bar] at h13
  have h14 := h 14
  norm_num [coeff, terms, ev, mon, negative, bar] at h14
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h17 := h 17
  norm_num [coeff, terms, ev, mon, negative, bar] at h17
  have h19 := h 19
  norm_num [coeff, terms, ev, mon, negative, bar] at h19
  have h20 := h 20
  norm_num [coeff, terms, ev, mon, negative, bar] at h20
  have h21 := h 21
  norm_num [coeff, terms, ev, mon, negative, bar] at h21
  have h22 := h 22
  norm_num [coeff, terms, ev, mon, negative, bar] at h22
  have h24 := h 24
  norm_num [coeff, terms, ev, mon, negative, bar] at h24
  have hp : 0 ≤ 286631037 * u 0 * u 0 * u 0 + 1338876 * u 0 * u 0 * u 3 + 30794148 * u 0 * u 1 * u 2 + 6949404 * u 4 * u 5 * u 6 + 60823224 * u 5 * u 6 * u 7 + 314154660 * u 7 * u 7 * u 7 + 866922210 * u 8 * u 8 * u 9 + 85178016 * u 8 * u 8 * u 10 + 143451 * u 8 * u 8 * u 11 + 91043568 * u 8 * u 9 * u 9 + 30411612 * u 8 * u 9 * u 10 + 2741508 * u 0 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 2135826 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 1)^2 + 2932776 * u 1 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 2)^2 + 6056820 * u 2 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 191268 * u 3 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 191268 * u 4 * ((1 : ℝ) * u 6 + (-1 : ℝ) * u 7)^2 + 191268 * u 5 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 + 152121816 * u 5 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 106568154 * u 7 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 191268 * u 8 * ((1 : ℝ) * u 9 + (-1 : ℝ) * u 11)^2 + 6056820 * u 10 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 1666764 * u 11 * ((3 : ℝ) * u 9 + (-7 : ℝ) * u 11)^2 + 288420 * u 11 * ((3 : ℝ) * u 9 + (-7 : ℝ) * u 10 + (-3 : ℝ) * u 11)^2 + 47817 * u 0 * ((7 : ℝ) * u 0 + (2 : ℝ) * u 1 + (-2 : ℝ) * u 2 + (-2 : ℝ) * u 3)^2 + 15205806 * u 5 * ((3 : ℝ) * u 5 + (-1 : ℝ) * u 6 + (2 : ℝ) * u 7)^2 + 148764 * u 7 * ((3 : ℝ) * u 4 + (-7 : ℝ) * u 7)^2 + 563178 * u 9 * ((3 : ℝ) * u 9 + (-7 : ℝ) * u 11)^2 + 47817 * u 11 * ((1 : ℝ) * u 8 + (-4 : ℝ) * u 11)^2 := by positivity
  have eq : 286631037 * u 0 * u 0 * u 0 + 1338876 * u 0 * u 0 * u 3 + 30794148 * u 0 * u 1 * u 2 + 6949404 * u 4 * u 5 * u 6 + 60823224 * u 5 * u 6 * u 7 + 314154660 * u 7 * u 7 * u 7 + 866922210 * u 8 * u 8 * u 9 + 85178016 * u 8 * u 8 * u 10 + 143451 * u 8 * u 8 * u 11 + 91043568 * u 8 * u 9 * u 9 + 30411612 * u 8 * u 9 * u 10 + 2741508 * u 0 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 2135826 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 1)^2 + 2932776 * u 1 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 2)^2 + 6056820 * u 2 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 191268 * u 3 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 191268 * u 4 * ((1 : ℝ) * u 6 + (-1 : ℝ) * u 7)^2 + 191268 * u 5 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 + 152121816 * u 5 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 106568154 * u 7 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 191268 * u 8 * ((1 : ℝ) * u 9 + (-1 : ℝ) * u 11)^2 + 6056820 * u 10 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 1666764 * u 11 * ((3 : ℝ) * u 9 + (-7 : ℝ) * u 11)^2 + 288420 * u 11 * ((3 : ℝ) * u 9 + (-7 : ℝ) * u 10 + (-3 : ℝ) * u 11)^2 + 47817 * u 0 * ((7 : ℝ) * u 0 + (2 : ℝ) * u 1 + (-2 : ℝ) * u 2 + (-2 : ℝ) * u 3)^2 + 15205806 * u 5 * ((3 : ℝ) * u 5 + (-1 : ℝ) * u 6 + (2 : ℝ) * u 7)^2 + 148764 * u 7 * ((3 : ℝ) * u 4 + (-7 : ℝ) * u 7)^2 + 563178 * u 9 * ((3 : ℝ) * u 9 + (-7 : ℝ) * u 11)^2 + 47817 * u 11 * ((1 : ℝ) * u 8 + (-4 : ℝ) * u 11)^2 = (-27284465985216 : ℝ)*d := by
    linear_combination (63756 : ℝ) * h1 + (288974070 : ℝ) * h3 + (1158234 : ℝ) * h5 + (30411612 : ℝ) * h6 + (-446292 : ℝ) * h7 + (-63756 : ℝ) * h8 + (5068602 : ℝ) * h9 + (977592 : ℝ) * h10 + (63756 : ℝ) * h11 + (977592 : ℝ) * h13 + (2018940 : ℝ) * h14 + (-63756 : ℝ) * h16 + (2018940 : ℝ) * h17 + (-15866642 : ℝ) * h19 + (-4710860 : ℝ) * h20 + (-428012250 : ℝ) * h21 + (6056820 : ℝ) * h22 + (-85032288 : ℝ) * h24
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard2385 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 2385 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h15 := h 15
  norm_num [coeff, terms, ev, mon, negative, bar] at h15
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h17 := h 17
  norm_num [coeff, terms, ev, mon, negative, bar] at h17
  have h19 := h 19
  norm_num [coeff, terms, ev, mon, negative, bar] at h19
  have hp : 0 ≤ 50943 * u 1 * u 3 * u 3 + 97752 * u 2 * u 3 * u 3 + 191370 * u 4 * u 5 * u 6 + 146628 * u 5 * u 7 * u 7 + 146628 * u 6 * u 6 * u 7 + 97752 * u 8 * u 11 * u 11 + 95685 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 48876 * u 2 * ((1 : ℝ) * u 2 + (-1 : ℝ) * u 3)^2 + 146628 * u 9 * ((1 : ℝ) * u 10 + (-1 : ℝ) * u 11)^2 := by positivity
  have eq : 50943 * u 1 * u 3 * u 3 + 97752 * u 2 * u 3 * u 3 + 191370 * u 4 * u 5 * u 6 + 146628 * u 5 * u 7 * u 7 + 146628 * u 6 * u 6 * u 7 + 97752 * u 8 * u 11 * u 11 + 95685 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 48876 * u 2 * ((1 : ℝ) * u 2 + (-1 : ℝ) * u 3)^2 + 146628 * u 9 * ((1 : ℝ) * u 10 + (-1 : ℝ) * u 11)^2 = (-4225992260160 : ℝ)*d := by
    linear_combination (31895 : ℝ) * h5 + (31895 : ℝ) * h10 + (48876 : ℝ) * h15 + (-32584 : ℝ) * h16 + (48876 : ℝ) * h17 + (48876 : ℝ) * h19
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard2386 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 2386 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h0 := h 0
  norm_num [coeff, terms, ev, mon, negative, bar] at h0
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h19 := h 19
  norm_num [coeff, terms, ev, mon, negative, bar] at h19
  have h24 := h 24
  norm_num [coeff, terms, ev, mon, negative, bar] at h24
  have hp : 0 ≤ 6072 * u 2 * u 2 * u 3 + 2024 * u 4 * u 4 * u 4 + 183867 * u 9 * u 11 * u 11 + 2024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 4048 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 := by positivity
  have eq : 6072 * u 2 * u 2 * u 3 + 2024 * u 4 * u 4 * u 4 + 183867 * u 9 * u 11 * u 11 + 2024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 4048 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 = (-31259554656 : ℝ)*d := by
    linear_combination (-2024 : ℝ) * h0 + (2024 : ℝ) * h16 + (61289 : ℝ) * h19 + (-4048 : ℝ) * h24
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard2392 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 2392 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h13 := h 13
  norm_num [coeff, terms, ev, mon, negative, bar] at h13
  have h15 := h 15
  norm_num [coeff, terms, ev, mon, negative, bar] at h15
  have hp : 0 ≤ 232683 * u 0 * u 3 * u 3 + 232683 * u 1 * u 2 * u 2 + 135660 * u 2 * u 2 * u 2 + 813960 * u 4 * u 5 * u 6 + 406980 * u 5 * u 7 * u 7 + 406980 * u 6 * u 6 * u 7 + 406980 * u 9 * u 10 * u 10 + 406980 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 := by positivity
  have eq : 232683 * u 0 * u 3 * u 3 + 232683 * u 1 * u 2 * u 2 + 135660 * u 2 * u 2 * u 2 + 813960 * u 4 * u 5 * u 6 + 406980 * u 5 * u 7 * u 7 + 406980 * u 6 * u 6 * u 7 + 406980 * u 9 * u 10 * u 10 + 406980 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 = (-12384194111520 : ℝ)*d := by
    linear_combination (135660 : ℝ) * h5 + (135660 : ℝ) * h10 + (77561 : ℝ) * h13 + (135660 : ℝ) * h15
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard2513 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 2513 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h0 := h 0
  norm_num [coeff, terms, ev, mon, negative, bar] at h0
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h19 := h 19
  norm_num [coeff, terms, ev, mon, negative, bar] at h19
  have h24 := h 24
  norm_num [coeff, terms, ev, mon, negative, bar] at h24
  have hp : 0 ≤ 6072 * u 2 * u 2 * u 3 + 2024 * u 4 * u 4 * u 4 + 183867 * u 9 * u 11 * u 11 + 2024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 4048 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 := by positivity
  have eq : 6072 * u 2 * u 2 * u 3 + 2024 * u 4 * u 4 * u 4 + 183867 * u 9 * u 11 * u 11 + 2024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 4048 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 = (-31259554656 : ℝ)*d := by
    linear_combination (-2024 : ℝ) * h0 + (2024 : ℝ) * h16 + (61289 : ℝ) * h19 + (-4048 : ℝ) * h24
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard2514 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 2514 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h0 := h 0
  norm_num [coeff, terms, ev, mon, negative, bar] at h0
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h19 := h 19
  norm_num [coeff, terms, ev, mon, negative, bar] at h19
  have h24 := h 24
  norm_num [coeff, terms, ev, mon, negative, bar] at h24
  have hp : 0 ≤ 6072 * u 2 * u 2 * u 3 + 2024 * u 4 * u 4 * u 4 + 183867 * u 9 * u 11 * u 11 + 2024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 4048 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 := by positivity
  have eq : 6072 * u 2 * u 2 * u 3 + 2024 * u 4 * u 4 * u 4 + 183867 * u 9 * u 11 * u 11 + 2024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 4048 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 = (-31259554656 : ℝ)*d := by
    linear_combination (-2024 : ℝ) * h0 + (2024 : ℝ) * h16 + (61289 : ℝ) * h19 + (-4048 : ℝ) * h24
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard2520 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 2520 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h0 := h 0
  norm_num [coeff, terms, ev, mon, negative, bar] at h0
  have h7 := h 7
  norm_num [coeff, terms, ev, mon, negative, bar] at h7
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h13 := h 13
  norm_num [coeff, terms, ev, mon, negative, bar] at h13
  have h21 := h 21
  norm_num [coeff, terms, ev, mon, negative, bar] at h21
  have hp : 0 ≤ 24 * u 0 * u 0 * u 2 + 24 * u 1 * u 2 * u 2 + 9879 * u 7 * u 7 * u 7 + 16 * u 8 * u 8 * u 8 + 24 * u 0 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 16 * u 4 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 + 8 * u 7 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 := by positivity
  have eq : 24 * u 0 * u 0 * u 2 + 24 * u 1 * u 2 * u 2 + 9879 * u 7 * u 7 * u 7 + 16 * u 8 * u 8 * u 8 + 24 * u 0 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 16 * u 4 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 + 8 * u 7 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 = (-25918608 : ℝ)*d := by
    linear_combination (-16 : ℝ) * h0 + (8 : ℝ) * h7 + (8 : ℝ) * h10 + (8 : ℝ) * h13 + (-9887 : ℝ) * h21
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard3160 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 3160 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h13 := h 13
  norm_num [coeff, terms, ev, mon, negative, bar] at h13
  have h15 := h 15
  norm_num [coeff, terms, ev, mon, negative, bar] at h15
  have hp : 0 ≤ 232683 * u 0 * u 3 * u 3 + 232683 * u 1 * u 2 * u 2 + 135660 * u 2 * u 2 * u 2 + 813960 * u 4 * u 5 * u 6 + 406980 * u 5 * u 7 * u 7 + 406980 * u 6 * u 6 * u 7 + 406980 * u 9 * u 10 * u 10 + 406980 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 := by positivity
  have eq : 232683 * u 0 * u 3 * u 3 + 232683 * u 1 * u 2 * u 2 + 135660 * u 2 * u 2 * u 2 + 813960 * u 4 * u 5 * u 6 + 406980 * u 5 * u 7 * u 7 + 406980 * u 6 * u 6 * u 7 + 406980 * u 9 * u 10 * u 10 + 406980 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 = (-12384194111520 : ℝ)*d := by
    linear_combination (135660 : ℝ) * h5 + (135660 : ℝ) * h10 + (77561 : ℝ) * h13 + (135660 : ℝ) * h15
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard3164 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 3164 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h1 := h 1
  norm_num [coeff, terms, ev, mon, negative, bar] at h1
  have h2 := h 2
  norm_num [coeff, terms, ev, mon, negative, bar] at h2
  have h3 := h 3
  norm_num [coeff, terms, ev, mon, negative, bar] at h3
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h6 := h 6
  norm_num [coeff, terms, ev, mon, negative, bar] at h6
  have h7 := h 7
  norm_num [coeff, terms, ev, mon, negative, bar] at h7
  have h8 := h 8
  norm_num [coeff, terms, ev, mon, negative, bar] at h8
  have h9 := h 9
  norm_num [coeff, terms, ev, mon, negative, bar] at h9
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h12 := h 12
  norm_num [coeff, terms, ev, mon, negative, bar] at h12
  have h13 := h 13
  norm_num [coeff, terms, ev, mon, negative, bar] at h13
  have h15 := h 15
  norm_num [coeff, terms, ev, mon, negative, bar] at h15
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h17 := h 17
  norm_num [coeff, terms, ev, mon, negative, bar] at h17
  have h18 := h 18
  norm_num [coeff, terms, ev, mon, negative, bar] at h18
  have h19 := h 19
  norm_num [coeff, terms, ev, mon, negative, bar] at h19
  have h21 := h 21
  norm_num [coeff, terms, ev, mon, negative, bar] at h21
  have h24 := h 24
  norm_num [coeff, terms, ev, mon, negative, bar] at h24
  have hp : 0 ≤ 27 * u 2 * u 3 * u 3 + 18 * u 4 * u 4 * u 7 + 216 * u 4 * u 5 * u 6 + 36 * u 4 * u 5 * u 7 + 18 * u 4 * u 6 * u 6 + 18 * u 5 * u 5 * u 6 + 18 * u 5 * u 5 * u 7 + 27 * u 5 * u 6 * u 6 + 72 * u 5 * u 6 * u 7 + 3 * u 6 * u 6 * u 6 + 153 * u 6 * u 7 * u 7 + 27 * u 8 * u 8 * u 9 + 64667856 * u 11 * u 11 * u 11 + 12 * u 0 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 9 * u 0 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 18 * u 0 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 27 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 81 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 9 * u 1 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 6 * u 2 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 36 * u 3 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 54 * u 3 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 21 * u 5 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 5)^2 + 9 * u 6 * ((1 : ℝ) * u 6 + (-1 : ℝ) * u 7)^2 + 9 * u 7 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 9 * u 9 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 9)^2 + 27 * u 9 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 10)^2 + 27 * u 9 * ((1 : ℝ) * u 10 + (-1 : ℝ) * u 11)^2 + 18 * u 10 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 10)^2 + 36 * u 10 * ((1 : ℝ) * u 9 + (-1 : ℝ) * u 10)^2 + 18 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 := by positivity
  have eq : 27 * u 2 * u 3 * u 3 + 18 * u 4 * u 4 * u 7 + 216 * u 4 * u 5 * u 6 + 36 * u 4 * u 5 * u 7 + 18 * u 4 * u 6 * u 6 + 18 * u 5 * u 5 * u 6 + 18 * u 5 * u 5 * u 7 + 27 * u 5 * u 6 * u 6 + 72 * u 5 * u 6 * u 7 + 3 * u 6 * u 6 * u 6 + 153 * u 6 * u 7 * u 7 + 27 * u 8 * u 8 * u 9 + 64667856 * u 11 * u 11 * u 11 + 12 * u 0 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 9 * u 0 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 18 * u 0 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 27 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 81 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 9 * u 1 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 6 * u 2 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 36 * u 3 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 54 * u 3 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 21 * u 5 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 5)^2 + 9 * u 6 * ((1 : ℝ) * u 6 + (-1 : ℝ) * u 7)^2 + 9 * u 7 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 9 * u 9 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 9)^2 + 27 * u 9 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 10)^2 + 27 * u 9 * ((1 : ℝ) * u 10 + (-1 : ℝ) * u 11)^2 + 18 * u 10 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 10)^2 + 36 * u 10 * ((1 : ℝ) * u 9 + (-1 : ℝ) * u 10)^2 + 18 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 = (-118683312 : ℝ)*d := by
    linear_combination (7 : ℝ) * h1 + (14 : ℝ) * h2 + (21 : ℝ) * h3 + (36 : ℝ) * h5 + (-6 : ℝ) * h6 + (6 : ℝ) * h7 + (-6 : ℝ) * h8 + (9 : ℝ) * h9 + (33 : ℝ) * h10 + (-12 : ℝ) * h12 + (9 : ℝ) * h13 + (-6 : ℝ) * h15 + (-12 : ℝ) * h16 + (-9 : ℝ) * h17 + (-54 : ℝ) * h18 + (9 : ℝ) * h19 + (9 : ℝ) * h21 + (-64667874 : ℝ) * h24
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard3409 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 3409 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h15 := h 15
  norm_num [coeff, terms, ev, mon, negative, bar] at h15
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h17 := h 17
  norm_num [coeff, terms, ev, mon, negative, bar] at h17
  have hp : 0 ≤ 60159 * u 1 * u 3 * u 3 + 172938 * u 4 * u 5 * u 6 + 146628 * u 5 * u 7 * u 7 + 146628 * u 6 * u 6 * u 7 + 97752 * u 8 * u 11 * u 11 + 146628 * u 9 * u 10 * u 10 + 97752 * u 9 * u 10 * u 11 + 86469 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 48876 * u 2 * ((1 : ℝ) * u 2 + (-1 : ℝ) * u 3)^2 := by positivity
  have eq : 60159 * u 1 * u 3 * u 3 + 172938 * u 4 * u 5 * u 6 + 146628 * u 5 * u 7 * u 7 + 146628 * u 6 * u 6 * u 7 + 97752 * u 8 * u 11 * u 11 + 146628 * u 9 * u 10 * u 10 + 97752 * u 9 * u 10 * u 11 + 86469 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 48876 * u 2 * ((1 : ℝ) * u 2 + (-1 : ℝ) * u 3)^2 = (-3689303433024 : ℝ)*d := by
    linear_combination (28823 : ℝ) * h5 + (28823 : ℝ) * h10 + (48876 : ℝ) * h15 + (-32584 : ℝ) * h16 + (16292 : ℝ) * h17
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard3410 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 3410 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h0 := h 0
  norm_num [coeff, terms, ev, mon, negative, bar] at h0
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h17 := h 17
  norm_num [coeff, terms, ev, mon, negative, bar] at h17
  have h24 := h 24
  norm_num [coeff, terms, ev, mon, negative, bar] at h24
  have hp : 0 ≤ 519156 * u 2 * u 2 * u 3 + 1287069 * u 2 * u 3 * u 3 + 173052 * u 4 * u 4 * u 4 + 2574138 * u 9 * u 10 * u 11 + 173052 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 346104 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 := by positivity
  have eq : 519156 * u 2 * u 2 * u 3 + 1287069 * u 2 * u 3 * u 3 + 173052 * u 4 * u 4 * u 4 + 2574138 * u 9 * u 10 * u 11 + 173052 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 346104 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 = (-890853006384 : ℝ)*d := by
    linear_combination (-173052 : ℝ) * h0 + (173052 : ℝ) * h16 + (429023 : ℝ) * h17 + (-346104 : ℝ) * h24
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard3413 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 3413 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h0 := h 0
  norm_num [coeff, terms, ev, mon, negative, bar] at h0
  have h7 := h 7
  norm_num [coeff, terms, ev, mon, negative, bar] at h7
  have h14 := h 14
  norm_num [coeff, terms, ev, mon, negative, bar] at h14
  have h21 := h 21
  norm_num [coeff, terms, ev, mon, negative, bar] at h21
  have hp : 0 ≤ 9393 * u 0 * u 0 * u 2 + 9393 * u 0 * u 1 * u 1 + 5892 * u 1 * u 2 * u 3 + 5280 * u 8 * u 8 * u 8 + 5892 * u 8 * u 10 * u 11 + 2946 * u 9 * u 9 * u 11 + 5280 * u 4 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 + 1167 * u 7 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 := by positivity
  have eq : 9393 * u 0 * u 0 * u 2 + 9393 * u 0 * u 1 * u 1 + 5892 * u 1 * u 2 * u 3 + 5280 * u 8 * u 8 * u 8 + 5892 * u 8 * u 10 * u 11 + 2946 * u 9 * u 9 * u 11 + 5280 * u 4 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 + 1167 * u 7 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 = (-121400349840 : ℝ)*d := by
    linear_combination (-5280 : ℝ) * h0 + (-3131 : ℝ) * h7 + (-982 : ℝ) * h14 + (1167 : ℝ) * h21
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard3414 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 3414 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h0 := h 0
  norm_num [coeff, terms, ev, mon, negative, bar] at h0
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h19 := h 19
  norm_num [coeff, terms, ev, mon, negative, bar] at h19
  have h24 := h 24
  norm_num [coeff, terms, ev, mon, negative, bar] at h24
  have hp : 0 ≤ 6072 * u 2 * u 2 * u 3 + 2024 * u 4 * u 4 * u 4 + 183867 * u 9 * u 11 * u 11 + 2024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 4048 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 := by positivity
  have eq : 6072 * u 2 * u 2 * u 3 + 2024 * u 4 * u 4 * u 4 + 183867 * u 9 * u 11 * u 11 + 2024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 + 4048 * u 11 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 = (-31259554656 : ℝ)*d := by
    linear_combination (-2024 : ℝ) * h0 + (2024 : ℝ) * h16 + (61289 : ℝ) * h19 + (-4048 : ℝ) * h24
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard3416 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 3416 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h13 := h 13
  norm_num [coeff, terms, ev, mon, negative, bar] at h13
  have h15 := h 15
  norm_num [coeff, terms, ev, mon, negative, bar] at h15
  have hp : 0 ≤ 232683 * u 0 * u 3 * u 3 + 232683 * u 1 * u 2 * u 2 + 135660 * u 2 * u 2 * u 2 + 813960 * u 4 * u 5 * u 6 + 406980 * u 5 * u 7 * u 7 + 406980 * u 6 * u 6 * u 7 + 406980 * u 9 * u 10 * u 10 + 406980 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 := by positivity
  have eq : 232683 * u 0 * u 3 * u 3 + 232683 * u 1 * u 2 * u 2 + 135660 * u 2 * u 2 * u 2 + 813960 * u 4 * u 5 * u 6 + 406980 * u 5 * u 7 * u 7 + 406980 * u 6 * u 6 * u 7 + 406980 * u 9 * u 10 * u 10 + 406980 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 = (-12384194111520 : ℝ)*d := by
    linear_combination (135660 : ℝ) * h5 + (135660 : ℝ) * h10 + (77561 : ℝ) * h13 + (135660 : ℝ) * h15
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
private theorem hard3420 (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ) (hd : 0<d) (h : line 3420 u c d) : False := by
  have x0 := hu 0
  have x1 := hu 1
  have x2 := hu 2
  have x3 := hu 3
  have x4 := hu 4
  have x5 := hu 5
  have x6 := hu 6
  have x7 := hu 7
  have x8 := hu 8
  have x9 := hu 9
  have x10 := hu 10
  have x11 := hu 11
  have h0 := h 0
  norm_num [coeff, terms, ev, mon, negative, bar] at h0
  have h1 := h 1
  norm_num [coeff, terms, ev, mon, negative, bar] at h1
  have h2 := h 2
  norm_num [coeff, terms, ev, mon, negative, bar] at h2
  have h3 := h 3
  norm_num [coeff, terms, ev, mon, negative, bar] at h3
  have h4 := h 4
  norm_num [coeff, terms, ev, mon, negative, bar] at h4
  have h5 := h 5
  norm_num [coeff, terms, ev, mon, negative, bar] at h5
  have h8 := h 8
  norm_num [coeff, terms, ev, mon, negative, bar] at h8
  have h10 := h 10
  norm_num [coeff, terms, ev, mon, negative, bar] at h10
  have h12 := h 12
  norm_num [coeff, terms, ev, mon, negative, bar] at h12
  have h13 := h 13
  norm_num [coeff, terms, ev, mon, negative, bar] at h13
  have h16 := h 16
  norm_num [coeff, terms, ev, mon, negative, bar] at h16
  have h18 := h 18
  norm_num [coeff, terms, ev, mon, negative, bar] at h18
  have h21 := h 21
  norm_num [coeff, terms, ev, mon, negative, bar] at h21
  have hp : 0 ≤ 62722575 * u 1 * u 2 * u 2 + 26526024 * u 4 * u 4 * u 4 + 318312288 * u 4 * u 5 * u 6 + 159156144 * u 5 * u 6 * u 7 + 245919186 * u 6 * u 7 * u 7 + 202537665 * u 8 * u 8 * u 9 + 79578072 * u 8 * u 10 * u 10 + 53052048 * u 8 * u 11 * u 11 + 79578072 * u 9 * u 9 * u 10 + 81973062 * u 10 * u 10 * u 10 + 67512555 * u 0 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 159156144 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 79578072 * u 3 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 2394990 * u 3 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 79578072 * u 3 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 49828539 * u 5 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 5)^2 + 53052048 * u 5 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 + 17684016 * u 5 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 26526024 * u 6 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 6)^2 + 35368032 * u 7 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 26526024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 := by positivity
  have eq : 62722575 * u 1 * u 2 * u 2 + 26526024 * u 4 * u 4 * u 4 + 318312288 * u 4 * u 5 * u 6 + 159156144 * u 5 * u 6 * u 7 + 245919186 * u 6 * u 7 * u 7 + 202537665 * u 8 * u 8 * u 9 + 79578072 * u 8 * u 10 * u 10 + 53052048 * u 8 * u 11 * u 11 + 79578072 * u 9 * u 9 * u 10 + 81973062 * u 10 * u 10 * u 10 + 67512555 * u 0 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 159156144 * u 1 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 79578072 * u 3 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 2)^2 + 2394990 * u 3 * ((1 : ℝ) * u 0 + (-1 : ℝ) * u 3)^2 + 79578072 * u 3 * ((1 : ℝ) * u 1 + (-1 : ℝ) * u 3)^2 + 49828539 * u 5 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 5)^2 + 53052048 * u 5 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 7)^2 + 17684016 * u 5 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 26526024 * u 6 * ((1 : ℝ) * u 4 + (-1 : ℝ) * u 6)^2 + 35368032 * u 7 * ((1 : ℝ) * u 5 + (-1 : ℝ) * u 7)^2 + 26526024 * u 8 * ((1 : ℝ) * u 8 + (-1 : ℝ) * u 11)^2 = (-4564773995875440 : ℝ)*d := by
    linear_combination (-26526024 : ℝ) * h0 + (34293529 : ℝ) * h1 + (33219026 : ℝ) * h2 + (67512555 : ℝ) * h3 + (-8842008 : ℝ) * h4 + (53052048 : ℝ) * h5 + (17684016 : ℝ) * h8 + (53052048 : ℝ) * h10 + (-26526024 : ℝ) * h12 + (20907525 : ℝ) * h13 + (-26526024 : ℝ) * h16 + (-81973062 : ℝ) * h18 + (35368032 : ℝ) * h21
  rw [eq] at hp
  exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos (by norm_num) hd)
def hardSigns : List Nat := [2136,2264,2385,2386,2392,2513,2514,2520,3160,3164,3409,3410,3413,3414,3416,3420]
theorem exceptional_signs (s : Nat) (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i)
    (c d : ℝ) (hd : 0<d) (hs : s ∈ hardSigns) (h : line s u c d) : False := by
  simp only [hardSigns, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hard2136 u hu c d hd h
  · exact hard2264 u hu c d hd h
  · exact hard2385 u hu c d hd h
  · exact hard2386 u hu c d hd h
  · exact hard2392 u hu c d hd h
  · exact hard2513 u hu c d hd h
  · exact hard2514 u hu c d hd h
  · exact hard2520 u hu c d hd h
  · exact hard3160 u hu c d hd h
  · exact hard3164 u hu c d hd h
  · exact hard3409 u hu c d hd h
  · exact hard3410 u hu c d hd h
  · exact hard3413 u hu c d hd h
  · exact hard3414 u hu c d hd h
  · exact hard3416 u hu c d hd h
  · exact hard3420 u hu c d hd h
def tickets : Array Nat := #[1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,7297,10369,7297,17537,13441,9345,10369,19585,7297,15489,7297,10369,10369,9345,19585,10369,7175,10250,7175,17425,13325,10250,10250,19475,7175,17425,7175,10250,10250,19475,19475,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,11585,17921,17921,17729,13633,19969,19969,19777,22145,15681,11585,17825,22145,19777,19777,19873,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,11393,10369,10369,17537,13441,10369,10369,19585,10369,17537,11393,10369,10369,19585,19585,10369,13325,10250,10250,17425,13325,10250,10250,19475,10250,17425,17425,10250,10250,19475,19475,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,17921,17921,17729,13633,10465,19969,19681,25217,17729,17729,17825,25217,19681,19777,10465,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,3137,5185,3137,17473,3137,5185,3137,19521,3137,5185,3137,10305,3137,5185,3137,10305,7296,10368,7296,17536,13440,10368,10368,19584,7296,15488,7296,10368,10368,16512,16512,10368,7207,10282,7207,17457,13357,10282,10282,19507,7207,16432,7207,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,13632,22144,22144,17728,13632,22144,22144,19776,22144,15680,16704,16800,22144,16704,16704,16800,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,5185,3137,17473,3137,5185,3137,19521,3137,5185,3137,10305,3137,5185,3137,10305,13440,10368,10368,17536,13440,10368,10368,19584,10368,16512,16512,10368,10368,16512,16512,10368,13357,10282,10282,17457,13357,10282,10282,19507,10282,16432,16432,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,13632,25216,25216,17728,13632,10464,25216,19680,25216,16704,16704,16800,25216,16608,16704,10464,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,7297,10369,7297,21633,13441,10369,10369,21633,7297,21633,7297,10369,10369,21633,21633,10369,7175,10250,7175,21525,13325,10250,10250,21525,7175,21525,7175,10250,10250,21525,21525,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,22017,22017,21825,13633,22017,22017,21825,22113,21825,21825,21921,22049,21825,21825,21921,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13441,10369,10369,24705,13441,10369,10369,24705,10369,24705,24705,10369,10369,24705,24705,10369,13325,10250,10250,24600,13325,10250,10250,24600,10250,24600,24600,10250,10250,24600,24600,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,25089,25089,24897,13633,10465,25089,24801,25185,24897,24897,24993,25121,24801,24897,10465,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,5185,5185,7233,21569,5185,5185,10305,21569,5185,5185,7233,10305,5185,5185,16449,10305,7296,10368,7296,21632,13440,10368,10368,21632,7296,16512,7296,10368,10368,16512,16512,10368,7207,10282,7207,21557,13357,10282,10282,21557,7207,16432,7207,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,11584,22112,22112,21824,13632,22048,22048,21824,22112,16704,11584,16800,22048,16704,16704,16800,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,5185,5185,10305,24641,5185,5185,10305,24641,5185,5185,16449,10305,5185,5185,16449,10305,11392,10368,10368,24704,13440,10368,10368,24704,10368,16512,11392,10368,10368,16512,16512,10368,13357,10282,10282,24632,13357,10282,10282,24632,10282,16432,16432,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,13632,25184,25184,24896,13632,10464,25120,24800,25184,16704,16704,16800,25120,16608,16704,10464,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,7297,10369,7297,19585,13441,10369,10369,19585,7297,15489,7297,10369,10369,19585,19585,10369,7175,10250,7175,19475,13325,10250,10250,19475,7175,19475,7175,10250,10250,19475,19475,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,11585,19969,19969,19777,13633,19969,19969,19777,22145,15681,11585,18849,18977,18753,18753,18849,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,11393,10369,10369,19585,13441,10369,10369,19585,10369,19585,11393,10369,10369,19585,19585,10369,13325,10250,10250,19475,13325,10250,10250,19475,10250,19475,19475,10250,10250,19475,19475,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,19969,19969,19777,13633,10465,19969,19681,23169,18753,18753,18849,18977,18657,18753,10465,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,3137,5185,3137,19521,3137,5185,3137,19521,3137,5185,3137,10305,3137,5185,3137,10305,7296,10368,7296,19584,13440,9344,10368,19584,7296,15488,7296,10368,10368,9344,16512,10368,7207,10282,7207,19507,13357,10282,10282,19507,7207,16432,7207,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,13632,22144,22144,19776,13632,20000,20000,19776,22144,15680,12608,16800,18976,12608,16704,16800,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,5185,3137,19521,3137,5185,3137,19521,3137,5185,3137,10305,3137,5185,3137,10305,13440,10368,10368,19584,13440,10368,10368,19584,10368,16512,16512,10368,10368,16512,16512,10368,13357,10282,10282,19507,13357,10282,10282,19507,10282,16432,16432,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,13632,23168,23168,19776,13632,10464,20000,19680,23168,16704,16704,16800,18976,16608,16704,10464,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,7297,10369,7297,17537,13441,10369,10369,21633,7297,17537,7297,10369,10369,21633,21633,10369,7175,10250,7175,17425,13325,10250,10250,21525,7175,17425,7175,10250,10250,21525,21525,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,17921,17921,17729,13633,22017,22017,21825,22113,17729,17729,17825,22113,18753,18753,18849,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13441,10369,10369,17537,13441,10369,10369,22657,10369,17537,17537,10369,10369,22657,22657,10369,13325,10250,10250,17425,13325,10250,10250,22550,10250,17425,17425,10250,10250,22550,22550,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,17921,17921,17729,13633,10465,23041,22753,23137,17729,17729,17825,23137,18657,18753,10465,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,5185,5185,7233,17473,5185,5185,10305,21569,5185,5185,7233,10305,5185,5185,16449,10305,7296,10368,7296,17536,13440,10368,10368,21632,7296,16512,7296,10368,10368,16512,16512,10368,7207,10282,7207,17457,13357,10282,10282,21557,7207,16432,7207,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,11584,22112,22112,17728,13632,22112,22112,21824,22112,16704,11584,16800,22112,12608,16704,16800,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,5185,5185,10305,17473,5185,5185,10305,22593,5185,5185,16449,10305,5185,5185,16449,10305,11392,10368,10368,17536,13440,10368,10368,22656,10368,16512,11392,10368,10368,16512,16512,10368,13357,10282,10282,17457,13357,10282,10282,22582,10282,16432,16432,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,13632,23136,23136,17728,13632,10464,23136,22752,23136,16704,16704,16800,23136,16608,16704,10464,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,7297,10369,7297,14465,13441,9345,10369,19585,7297,8321,7297,8321,8321,8321,8321,8321,7175,10250,7175,19475,13325,10250,10250,19475,7175,19475,7175,10250,10250,19475,19475,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,19969,19969,14657,13633,19969,19969,19777,1,14657,19777,19873,20001,19777,14657,14753,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13441,10369,10369,14465,13441,10369,10369,19585,10369,14465,19585,10369,10369,19585,14465,10369,13325,10250,10250,19475,13325,10250,10250,19475,10250,19475,19475,10250,10250,19475,19475,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,19969,19969,14657,13633,10465,19969,19681,1,14657,19777,19873,20001,19681,14657,10465,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,3137,5185,3137,19521,3137,5185,3137,19521,3137,5185,3137,10305,3137,5185,3137,10305,7296,10368,7296,19584,13440,10368,10368,19584,7296,8320,7296,8320,8320,8320,8320,8320,7207,10282,7207,19507,13357,10282,10282,19507,7207,16432,7207,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,11584,0,0,19776,13632,20000,20000,19776,0,15680,11584,16800,20000,16704,16704,16800,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,5185,3137,19521,3137,5185,3137,19521,3137,5185,3137,10305,3137,5185,3137,10305,11392,10368,10368,19584,13440,10368,10368,19584,10368,16512,11392,10368,10368,16512,16512,10368,13357,10282,10282,19507,13357,10282,10282,19507,10282,16432,16432,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,13632,0,0,19776,13632,10464,20000,19680,0,16704,16704,16800,20000,16608,16704,10464,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,7297,10369,7297,14465,13441,10369,10369,20609,7297,8321,7297,8321,8321,8321,8321,8321,7175,10250,7175,17425,13325,10250,10250,20500,7175,17425,7175,10250,10250,20500,20500,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,11585,17921,17921,14657,13633,20993,20993,20801,21089,14657,11585,17825,21089,20801,14657,14753,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,11393,10369,10369,14465,13441,10369,10369,20609,10369,14465,11393,10369,10369,20609,14465,10369,13325,10250,10250,17425,13325,10250,10250,20500,10250,17425,17425,10250,10250,20500,20500,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,17921,17921,14657,13633,10465,20993,20705,21089,14657,17729,17825,21089,20705,14657,10465,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,5185,5185,7233,17473,5185,5185,10305,20545,5185,5185,7233,10305,5185,5185,16449,10305,7296,10368,7296,17536,13440,10368,10368,20608,7296,8320,7296,8320,8320,8320,8320,8320,7207,10282,7207,17457,13357,10282,10282,20532,7207,16432,7207,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,13632,21088,21088,17728,13632,21088,21088,20800,21088,16704,16704,16800,21088,16704,16704,16800,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,5185,5185,10305,17473,5185,5185,10305,20545,5185,5185,16449,10305,5185,5185,16449,10305,13440,10368,10368,17536,13440,10368,10368,20608,10368,16512,16512,10368,10368,16512,16512,10368,13357,10282,10282,17457,13357,10282,10282,20532,10282,16432,16432,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,13632,21088,21088,17728,13632,10464,21088,20704,21088,16704,16704,16800,21088,16608,16704,10464,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,7297,10369,7297,17537,13441,10369,10369,19585,7297,8321,7297,8321,8321,8321,8321,8321,7175,10250,7175,17425,13325,10250,10250,19475,7175,17425,7175,10250,10250,19475,19475,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,17921,17921,17729,13633,19969,19969,19777,1,15681,17729,17825,1,18753,18753,18849,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13441,10369,10369,17537,13441,10369,10369,19585,10369,17537,17537,10369,10369,19585,19585,10369,13325,10250,10250,17425,13325,10250,10250,19475,10250,17425,17425,10250,10250,19475,19475,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,17921,17921,17729,13633,10465,19969,19681,23201,17729,17729,17825,23201,18657,18753,10465,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,3137,5185,3137,17473,3137,5185,3137,19521,3137,5185,3137,10305,3137,5185,3137,10305,7296,10368,7296,14464,13440,9344,10368,19584,7296,8320,7296,8320,8320,8320,8320,8320,7207,10282,7207,17457,13357,10282,10282,19507,7207,16432,7207,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,11584,0,0,14656,13632,0,0,19776,0,14656,11584,16800,0,12608,14656,14752,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,5185,3137,17473,3137,5185,3137,19521,3137,5185,3137,10305,3137,5185,3137,10305,11392,10368,10368,14464,13440,10368,10368,19584,10368,14464,11392,10368,10368,16512,14464,10368,13357,10282,10282,17457,13357,10282,10282,19507,10282,16432,16432,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,3137,4161,13632,23200,23200,14656,13632,10464,23200,19680,23200,14656,16704,16800,23200,16608,14656,10464,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,7297,10369,7297,20609,13441,10369,10369,20609,7297,8321,7297,8321,8321,8321,8321,8321,7175,10250,7175,20500,13325,10250,10250,20500,7175,20500,7175,10250,10250,20500,20500,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,11585,20993,20993,20801,13633,20993,20993,20801,21089,18753,11585,18849,18977,18753,18753,18849,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,11393,10369,10369,20609,13441,10369,10369,20609,10369,20609,11393,10369,10369,20609,20609,10369,13325,10250,10250,20500,13325,10250,10250,20500,10250,20500,20500,10250,10250,20500,20500,10250,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,1025,13633,20993,20993,20801,13633,10465,20993,20705,21089,18753,18753,18849,18977,18657,18753,10465,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,4100,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,2082,5185,5185,7233,20545,5185,5185,10305,20545,5185,5185,7233,10305,5185,5185,16449,10305,7296,10368,7296,14464,13440,10368,10368,20608,7296,8320,7296,8320,8320,8320,8320,8320,7207,10282,7207,20532,13357,10282,10282,20532,7207,16432,7207,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,13632,21088,21088,14656,13632,21024,21024,20800,21088,14656,12608,16800,18976,12608,14656,14752,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,5185,5185,10305,20545,5185,5185,10305,20545,5185,5185,16449,10305,5185,5185,16449,10305,13440,10368,10368,14464,13440,10368,10368,20608,10368,14464,16512,10368,10368,16512,14464,10368,13357,10282,10282,20532,13357,10282,10282,20532,10282,16432,16432,10282,10282,16432,16432,10282,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,4161,13632,21088,21088,14656,13632,10464,21024,20704,21088,14656,16704,16800,18976,16608,14656,10464,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,4132,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080,2080]
def aligned (s e : Nat) (lo : Bool) : Bool :=
  decide (bar e ≠ 0) && (terms e).all (fun p => negative s p == (decide (bar e < 0) ^^ !lo))
def slot (s n : Nat) : Nat := (tickets[s]! / (32^n)) % 32
def test (s : Nat) : Bool :=
  aligned s (slot s 0) false && (decide (s ∈ hardSigns) ||
  (decide (slot s 1 < slot s 2) && aligned s (slot s 1) true && aligned s (slot s 2) false))
set_option maxRecDepth 65536 in
private theorem allTickets : ∀ a b : Fin 64, test (64*a.val+b.val)=true := by decide +kernel

private theorem sumSign (s : Nat) (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (b : Bool)
    (ts : List Term) (h : ∀ p ∈ ts, negative s p=b) :
    0 ≤ if b then -(ev s u ts) else ev s u ts := by
  induction ts with
  | nil => cases b <;> simp [ev]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hr := ih (fun q hq => h q (by simp [hq]))
    have hm : 0 ≤ mon u p := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hu _)) (hu _)) (hu _)
    cases b <;> simp [ev, hp] at hr ⊢ <;> linarith

private theorem force (s e : Nat) (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i) (c d : ℝ)
    (h : line s u c d) (lo : Bool) (ok : aligned s e lo=true) :
    if lo then 0≤c+d*e else c+d*e≤0 := by
  have both : bar e≠0 ∧ (terms e).all (fun p => negative s p == (decide (bar e < 0) ^^ !lo))=true := by
    simpa [aligned] using ok
  have sign := sumSign s u hu (decide (bar e<0) ^^ !lo) (terms e) (fun p hp => by
    simpa using List.all_eq_true.mp both.2 p hp)
  have eq := h e
  change ev s u (terms e) = _ at eq
  rw [eq] at sign
  by_cases hi : bar e < 0
  · have hn : (bar e : ℝ)<0 := by exact_mod_cast hi
    cases lo <;> simp [hi] at sign ⊢
    · by_contra! pos
      have bad := mul_neg_of_neg_of_pos hn pos
      linarith
    · by_contra! neg
      have bad := mul_pos_of_neg_of_neg hn neg
      linarith
  · have hp : (0:Int)<bar e := by omega
    have hn : (0:ℝ)<(bar e : ℝ) := by exact_mod_cast hp
    cases lo <;> simp [hi] at sign ⊢
    · by_contra! pos
      have bad := mul_pos hn pos
      linarith
    · by_contra! neg
      have bad := mul_neg_of_pos_of_neg hn neg
      linarith

theorem normalized_pencil (s : Fin 4096) (u : Fin 12 → ℝ) (hu : ∀ i, 0≤u i)
    (c d : ℝ) (hp : 0<d ∨ (d=0 ∧ 0<c)) (h : line s.val u c d) : False := by
  let a : Fin 64 := ⟨s.val / 64, by have := s.isLt; omega⟩
  let b : Fin 64 := ⟨s.val % 64, Nat.mod_lt _ (by decide)⟩
  have decomp : 64*a.val+b.val = s.val := by dsimp [a,b]; omega
  have he := allTickets a b
  rw [decomp] at he
  have desc : aligned s.val (slot s.val 0) false=true ∧ (s.val∈hardSigns ∨
      (slot s.val 1 < slot s.val 2 ∧ aligned s.val (slot s.val 1) true=true) ∧
      aligned s.val (slot s.val 2) false=true) := by simpa [test] using he
  rcases hp with hd | ⟨rfl,hc⟩
  · rcases desc.2 with hh|⟨⟨hl,hlb⟩,hrb⟩
    · exact exceptional_signs _ u hu c d hd hh h
    · have v := force _ _ _ hu c d h true hlb
      have w := force _ _ _ hu c d h false hrb
      have le : ((slot s.val 1 : Nat) : ℝ) < (slot s.val 2 : Nat) := by exact_mod_cast hl
      have diff := mul_pos hd (sub_pos.mpr le)
      change 0≤_ at v
      change _≤0 at w
      linarith
  · have w := force _ _ _ hu c 0 h false desc.1
    simpa using (not_lt_of_ge (by simpa using w : c≤0)) hc
end PEqualNP.Outside.L_gct_238.SquarePencil
