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
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h13 := h 13
  change ((((3 : Nat) : ℝ) * u 0 * u 3 * u 3) + ((((3 : Nat) : ℝ) * u 1 * u 2 * u 2) + (0 : ℝ))) = (bar 13 : ℝ) * (c + d * (13 : Nat)) at h13
  norm_num [bar] at h13
  have h15 := h 15
  change ((((3 : Nat) : ℝ) * u 1 * u 3 * u 3) + ((((1 : Nat) : ℝ) * u 2 * u 2 * u 2) + ((((3 : Nat) : ℝ) * u 5 * u 7 * u 7) + ((((3 : Nat) : ℝ) * u 6 * u 6 * u 7) + ((((3 : Nat) : ℝ) * u 9 * u 10 * u 10) + (0 : ℝ)))))) = (bar 15 : ℝ) * (c + d * (15 : Nat)) at h15
  norm_num [bar] at h15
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
  change ((((3 : Nat) : ℝ) * u 4 * u 4 * u 5) + (0 : ℝ)) = (bar 1 : ℝ) * (c + d * (1 : Nat)) at h1
  norm_num [bar] at h1
  have h3 := h 3
  change ((((1 : Nat) : ℝ) * u 0 * u 0 * u 0) + ((((1 : Nat) : ℝ) * u 5 * u 5 * u 5) + ((((3 : Nat) : ℝ) * u 8 * u 8 * u 9) + (0 : ℝ)))) = (bar 3 : ℝ) * (c + d * (3 : Nat)) at h3
  norm_num [bar] at h3
  have h5 := h 5
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h6 := h 6
  change (-(((3 : Nat) : ℝ) * u 5 * u 5 * u 6) + ((((3 : Nat) : ℝ) * u 8 * u 8 * u 10) + ((((3 : Nat) : ℝ) * u 8 * u 9 * u 9) + (0 : ℝ)))) = (bar 6 : ℝ) * (c + d * (6 : Nat)) at h6
  norm_num [bar] at h6
  have h7 := h 7
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 2) + ((((3 : Nat) : ℝ) * u 0 * u 1 * u 1) + (-(((3 : Nat) : ℝ) * u 4 * u 4 * u 7) + (0 : ℝ)))) = (bar 7 : ℝ) * (c + d * (7 : Nat)) at h7
  norm_num [bar] at h7
  have h8 := h 8
  change (-(((3 : Nat) : ℝ) * u 0 * u 0 * u 3) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 7) + (-(((3 : Nat) : ℝ) * u 4 * u 6 * u 6) + (-(((3 : Nat) : ℝ) * u 8 * u 8 * u 11) + (0 : ℝ))))) = (bar 8 : ℝ) * (c + d * (8 : Nat)) at h8
  norm_num [bar] at h8
  have h9 := h 9
  change ((((6 : Nat) : ℝ) * u 0 * u 1 * u 2) + ((((1 : Nat) : ℝ) * u 1 * u 1 * u 1) + (-(((3 : Nat) : ℝ) * u 5 * u 5 * u 7) + ((((3 : Nat) : ℝ) * u 5 * u 6 * u 6) + ((((6 : Nat) : ℝ) * u 8 * u 9 * u 10) + ((((1 : Nat) : ℝ) * u 9 * u 9 * u 9) + (0 : ℝ))))))) = (bar 9 : ℝ) * (c + d * (9 : Nat)) at h9
  norm_num [bar] at h9
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h11 := h 11
  change ((((3 : Nat) : ℝ) * u 0 * u 2 * u 2) + ((((3 : Nat) : ℝ) * u 1 * u 1 * u 2) + (-(((6 : Nat) : ℝ) * u 4 * u 6 * u 7) + (-(((6 : Nat) : ℝ) * u 8 * u 9 * u 11) + (0 : ℝ))))) = (bar 11 : ℝ) * (c + d * (11 : Nat)) at h11
  norm_num [bar] at h11
  have h13 := h 13
  change ((((3 : Nat) : ℝ) * u 0 * u 3 * u 3) + ((((3 : Nat) : ℝ) * u 1 * u 2 * u 2) + (0 : ℝ))) = (bar 13 : ℝ) * (c + d * (13 : Nat)) at h13
  norm_num [bar] at h13
  have h14 := h 14
  change (-(((6 : Nat) : ℝ) * u 1 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 4 * u 7 * u 7) + (-(((6 : Nat) : ℝ) * u 8 * u 10 * u 11) + (-(((3 : Nat) : ℝ) * u 9 * u 9 * u 11) + (0 : ℝ))))) = (bar 14 : ℝ) * (c + d * (14 : Nat)) at h14
  norm_num [bar] at h14
  have h16 := h 16
  change (-(((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + ((((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h17 := h 17
  change ((((3 : Nat) : ℝ) * u 2 * u 3 * u 3) + (-(((6 : Nat) : ℝ) * u 9 * u 10 * u 11) + (0 : ℝ))) = (bar 17 : ℝ) * (c + d * (17 : Nat)) at h17
  norm_num [bar] at h17
  have h19 := h 19
  change ((((3 : Nat) : ℝ) * u 9 * u 11 * u 11) + (0 : ℝ)) = (bar 19 : ℝ) * (c + d * (19 : Nat)) at h19
  norm_num [bar] at h19
  have h20 := h 20
  change (-(((3 : Nat) : ℝ) * u 10 * u 10 * u 11) + (0 : ℝ)) = (bar 20 : ℝ) * (c + d * (20 : Nat)) at h20
  norm_num [bar] at h20
  have h21 := h 21
  change (-(((1 : Nat) : ℝ) * u 7 * u 7 * u 7) + (0 : ℝ)) = (bar 21 : ℝ) * (c + d * (21 : Nat)) at h21
  norm_num [bar] at h21
  have h22 := h 22
  change ((((3 : Nat) : ℝ) * u 10 * u 11 * u 11) + (0 : ℝ)) = (bar 22 : ℝ) * (c + d * (22 : Nat)) at h22
  norm_num [bar] at h22
  have h24 := h 24
  change (-(((1 : Nat) : ℝ) * u 11 * u 11 * u 11) + (0 : ℝ)) = (bar 24 : ℝ) * (c + d * (24 : Nat)) at h24
  norm_num [bar] at h24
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
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h15 := h 15
  change ((((3 : Nat) : ℝ) * u 1 * u 3 * u 3) + ((((1 : Nat) : ℝ) * u 2 * u 2 * u 2) + ((((3 : Nat) : ℝ) * u 5 * u 7 * u 7) + ((((3 : Nat) : ℝ) * u 6 * u 6 * u 7) + ((((3 : Nat) : ℝ) * u 9 * u 10 * u 10) + (0 : ℝ)))))) = (bar 15 : ℝ) * (c + d * (15 : Nat)) at h15
  norm_num [bar] at h15
  have h16 := h 16
  change ((((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h17 := h 17
  change ((((3 : Nat) : ℝ) * u 2 * u 3 * u 3) + (-(((6 : Nat) : ℝ) * u 9 * u 10 * u 11) + (0 : ℝ))) = (bar 17 : ℝ) * (c + d * (17 : Nat)) at h17
  norm_num [bar] at h17
  have h19 := h 19
  change ((((3 : Nat) : ℝ) * u 9 * u 11 * u 11) + (0 : ℝ)) = (bar 19 : ℝ) * (c + d * (19 : Nat)) at h19
  norm_num [bar] at h19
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
  change (-(((1 : Nat) : ℝ) * u 4 * u 4 * u 4) + (-(((1 : Nat) : ℝ) * u 8 * u 8 * u 8) + (0 : ℝ))) = (bar 0 : ℝ) * (c + d * (0 : Nat)) at h0
  norm_num [bar] at h0
  have h16 := h 16
  change ((((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h19 := h 19
  change ((((3 : Nat) : ℝ) * u 9 * u 11 * u 11) + (0 : ℝ)) = (bar 19 : ℝ) * (c + d * (19 : Nat)) at h19
  norm_num [bar] at h19
  have h24 := h 24
  change (-(((1 : Nat) : ℝ) * u 11 * u 11 * u 11) + (0 : ℝ)) = (bar 24 : ℝ) * (c + d * (24 : Nat)) at h24
  norm_num [bar] at h24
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
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h13 := h 13
  change ((((3 : Nat) : ℝ) * u 0 * u 3 * u 3) + ((((3 : Nat) : ℝ) * u 1 * u 2 * u 2) + (0 : ℝ))) = (bar 13 : ℝ) * (c + d * (13 : Nat)) at h13
  norm_num [bar] at h13
  have h15 := h 15
  change ((((3 : Nat) : ℝ) * u 1 * u 3 * u 3) + ((((1 : Nat) : ℝ) * u 2 * u 2 * u 2) + ((((3 : Nat) : ℝ) * u 5 * u 7 * u 7) + ((((3 : Nat) : ℝ) * u 6 * u 6 * u 7) + ((((3 : Nat) : ℝ) * u 9 * u 10 * u 10) + (0 : ℝ)))))) = (bar 15 : ℝ) * (c + d * (15 : Nat)) at h15
  norm_num [bar] at h15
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
  change (-(((1 : Nat) : ℝ) * u 4 * u 4 * u 4) + (-(((1 : Nat) : ℝ) * u 8 * u 8 * u 8) + (0 : ℝ))) = (bar 0 : ℝ) * (c + d * (0 : Nat)) at h0
  norm_num [bar] at h0
  have h16 := h 16
  change ((((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h19 := h 19
  change ((((3 : Nat) : ℝ) * u 9 * u 11 * u 11) + (0 : ℝ)) = (bar 19 : ℝ) * (c + d * (19 : Nat)) at h19
  norm_num [bar] at h19
  have h24 := h 24
  change (-(((1 : Nat) : ℝ) * u 11 * u 11 * u 11) + (0 : ℝ)) = (bar 24 : ℝ) * (c + d * (24 : Nat)) at h24
  norm_num [bar] at h24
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
  change (-(((1 : Nat) : ℝ) * u 4 * u 4 * u 4) + (-(((1 : Nat) : ℝ) * u 8 * u 8 * u 8) + (0 : ℝ))) = (bar 0 : ℝ) * (c + d * (0 : Nat)) at h0
  norm_num [bar] at h0
  have h16 := h 16
  change ((((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h19 := h 19
  change ((((3 : Nat) : ℝ) * u 9 * u 11 * u 11) + (0 : ℝ)) = (bar 19 : ℝ) * (c + d * (19 : Nat)) at h19
  norm_num [bar] at h19
  have h24 := h 24
  change (-(((1 : Nat) : ℝ) * u 11 * u 11 * u 11) + (0 : ℝ)) = (bar 24 : ℝ) * (c + d * (24 : Nat)) at h24
  norm_num [bar] at h24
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
  change (-(((1 : Nat) : ℝ) * u 4 * u 4 * u 4) + (-(((1 : Nat) : ℝ) * u 8 * u 8 * u 8) + (0 : ℝ))) = (bar 0 : ℝ) * (c + d * (0 : Nat)) at h0
  norm_num [bar] at h0
  have h7 := h 7
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 2) + ((((3 : Nat) : ℝ) * u 0 * u 1 * u 1) + (-(((3 : Nat) : ℝ) * u 4 * u 4 * u 7) + (0 : ℝ)))) = (bar 7 : ℝ) * (c + d * (7 : Nat)) at h7
  norm_num [bar] at h7
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h13 := h 13
  change ((((3 : Nat) : ℝ) * u 0 * u 3 * u 3) + ((((3 : Nat) : ℝ) * u 1 * u 2 * u 2) + (0 : ℝ))) = (bar 13 : ℝ) * (c + d * (13 : Nat)) at h13
  norm_num [bar] at h13
  have h21 := h 21
  change (-(((1 : Nat) : ℝ) * u 7 * u 7 * u 7) + (0 : ℝ)) = (bar 21 : ℝ) * (c + d * (21 : Nat)) at h21
  norm_num [bar] at h21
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
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h13 := h 13
  change ((((3 : Nat) : ℝ) * u 0 * u 3 * u 3) + ((((3 : Nat) : ℝ) * u 1 * u 2 * u 2) + (0 : ℝ))) = (bar 13 : ℝ) * (c + d * (13 : Nat)) at h13
  norm_num [bar] at h13
  have h15 := h 15
  change ((((3 : Nat) : ℝ) * u 1 * u 3 * u 3) + ((((1 : Nat) : ℝ) * u 2 * u 2 * u 2) + ((((3 : Nat) : ℝ) * u 5 * u 7 * u 7) + ((((3 : Nat) : ℝ) * u 6 * u 6 * u 7) + ((((3 : Nat) : ℝ) * u 9 * u 10 * u 10) + (0 : ℝ)))))) = (bar 15 : ℝ) * (c + d * (15 : Nat)) at h15
  norm_num [bar] at h15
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
  change ((((3 : Nat) : ℝ) * u 4 * u 4 * u 5) + (0 : ℝ)) = (bar 1 : ℝ) * (c + d * (1 : Nat)) at h1
  norm_num [bar] at h1
  have h2 := h 2
  change (-(((3 : Nat) : ℝ) * u 4 * u 5 * u 5) + (0 : ℝ)) = (bar 2 : ℝ) * (c + d * (2 : Nat)) at h2
  norm_num [bar] at h2
  have h3 := h 3
  change ((((1 : Nat) : ℝ) * u 0 * u 0 * u 0) + ((((1 : Nat) : ℝ) * u 5 * u 5 * u 5) + ((((3 : Nat) : ℝ) * u 8 * u 8 * u 9) + (0 : ℝ)))) = (bar 3 : ℝ) * (c + d * (3 : Nat)) at h3
  norm_num [bar] at h3
  have h5 := h 5
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h6 := h 6
  change (-(((3 : Nat) : ℝ) * u 5 * u 5 * u 6) + (-(((3 : Nat) : ℝ) * u 8 * u 8 * u 10) + ((((3 : Nat) : ℝ) * u 8 * u 9 * u 9) + (0 : ℝ)))) = (bar 6 : ℝ) * (c + d * (6 : Nat)) at h6
  norm_num [bar] at h6
  have h7 := h 7
  change (-(((3 : Nat) : ℝ) * u 0 * u 0 * u 2) + ((((3 : Nat) : ℝ) * u 0 * u 1 * u 1) + ((((3 : Nat) : ℝ) * u 4 * u 4 * u 7) + (0 : ℝ)))) = (bar 7 : ℝ) * (c + d * (7 : Nat)) at h7
  norm_num [bar] at h7
  have h8 := h 8
  change (-(((3 : Nat) : ℝ) * u 0 * u 0 * u 3) + (-(((6 : Nat) : ℝ) * u 4 * u 5 * u 7) + (-(((3 : Nat) : ℝ) * u 4 * u 6 * u 6) + (-(((3 : Nat) : ℝ) * u 8 * u 8 * u 11) + (0 : ℝ))))) = (bar 8 : ℝ) * (c + d * (8 : Nat)) at h8
  norm_num [bar] at h8
  have h9 := h 9
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 2) + ((((1 : Nat) : ℝ) * u 1 * u 1 * u 1) + ((((3 : Nat) : ℝ) * u 5 * u 5 * u 7) + ((((3 : Nat) : ℝ) * u 5 * u 6 * u 6) + (-(((6 : Nat) : ℝ) * u 8 * u 9 * u 10) + ((((1 : Nat) : ℝ) * u 9 * u 9 * u 9) + (0 : ℝ))))))) = (bar 9 : ℝ) * (c + d * (9 : Nat)) at h9
  norm_num [bar] at h9
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h12 := h 12
  change ((((6 : Nat) : ℝ) * u 0 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 1 * u 1 * u 3) + (-(((6 : Nat) : ℝ) * u 5 * u 6 * u 7) + (-(((1 : Nat) : ℝ) * u 6 * u 6 * u 6) + ((((3 : Nat) : ℝ) * u 8 * u 10 * u 10) + (-(((3 : Nat) : ℝ) * u 9 * u 9 * u 10) + (0 : ℝ))))))) = (bar 12 : ℝ) * (c + d * (12 : Nat)) at h12
  norm_num [bar] at h12
  have h13 := h 13
  change ((((3 : Nat) : ℝ) * u 0 * u 3 * u 3) + ((((3 : Nat) : ℝ) * u 1 * u 2 * u 2) + (0 : ℝ))) = (bar 13 : ℝ) * (c + d * (13 : Nat)) at h13
  norm_num [bar] at h13
  have h15 := h 15
  change ((((3 : Nat) : ℝ) * u 1 * u 3 * u 3) + (-(((1 : Nat) : ℝ) * u 2 * u 2 * u 2) + ((((3 : Nat) : ℝ) * u 5 * u 7 * u 7) + ((((3 : Nat) : ℝ) * u 6 * u 6 * u 7) + ((((3 : Nat) : ℝ) * u 9 * u 10 * u 10) + (0 : ℝ)))))) = (bar 15 : ℝ) * (c + d * (15 : Nat)) at h15
  norm_num [bar] at h15
  have h16 := h 16
  change (-(((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + ((((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h17 := h 17
  change (-(((3 : Nat) : ℝ) * u 2 * u 3 * u 3) + ((((6 : Nat) : ℝ) * u 9 * u 10 * u 11) + (0 : ℝ))) = (bar 17 : ℝ) * (c + d * (17 : Nat)) at h17
  norm_num [bar] at h17
  have h18 := h 18
  change (-(((1 : Nat) : ℝ) * u 3 * u 3 * u 3) + (-(((3 : Nat) : ℝ) * u 6 * u 7 * u 7) + (-(((1 : Nat) : ℝ) * u 10 * u 10 * u 10) + (0 : ℝ)))) = (bar 18 : ℝ) * (c + d * (18 : Nat)) at h18
  norm_num [bar] at h18
  have h19 := h 19
  change ((((3 : Nat) : ℝ) * u 9 * u 11 * u 11) + (0 : ℝ)) = (bar 19 : ℝ) * (c + d * (19 : Nat)) at h19
  norm_num [bar] at h19
  have h21 := h 21
  change ((((1 : Nat) : ℝ) * u 7 * u 7 * u 7) + (0 : ℝ)) = (bar 21 : ℝ) * (c + d * (21 : Nat)) at h21
  norm_num [bar] at h21
  have h24 := h 24
  change (-(((1 : Nat) : ℝ) * u 11 * u 11 * u 11) + (0 : ℝ)) = (bar 24 : ℝ) * (c + d * (24 : Nat)) at h24
  norm_num [bar] at h24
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
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h15 := h 15
  change ((((3 : Nat) : ℝ) * u 1 * u 3 * u 3) + ((((1 : Nat) : ℝ) * u 2 * u 2 * u 2) + ((((3 : Nat) : ℝ) * u 5 * u 7 * u 7) + ((((3 : Nat) : ℝ) * u 6 * u 6 * u 7) + ((((3 : Nat) : ℝ) * u 9 * u 10 * u 10) + (0 : ℝ)))))) = (bar 15 : ℝ) * (c + d * (15 : Nat)) at h15
  norm_num [bar] at h15
  have h16 := h 16
  change ((((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h17 := h 17
  change ((((3 : Nat) : ℝ) * u 2 * u 3 * u 3) + ((((6 : Nat) : ℝ) * u 9 * u 10 * u 11) + (0 : ℝ))) = (bar 17 : ℝ) * (c + d * (17 : Nat)) at h17
  norm_num [bar] at h17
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
  change (-(((1 : Nat) : ℝ) * u 4 * u 4 * u 4) + (-(((1 : Nat) : ℝ) * u 8 * u 8 * u 8) + (0 : ℝ))) = (bar 0 : ℝ) * (c + d * (0 : Nat)) at h0
  norm_num [bar] at h0
  have h16 := h 16
  change ((((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h17 := h 17
  change ((((3 : Nat) : ℝ) * u 2 * u 3 * u 3) + ((((6 : Nat) : ℝ) * u 9 * u 10 * u 11) + (0 : ℝ))) = (bar 17 : ℝ) * (c + d * (17 : Nat)) at h17
  norm_num [bar] at h17
  have h24 := h 24
  change (-(((1 : Nat) : ℝ) * u 11 * u 11 * u 11) + (0 : ℝ)) = (bar 24 : ℝ) * (c + d * (24 : Nat)) at h24
  norm_num [bar] at h24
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
  change (-(((1 : Nat) : ℝ) * u 4 * u 4 * u 4) + (-(((1 : Nat) : ℝ) * u 8 * u 8 * u 8) + (0 : ℝ))) = (bar 0 : ℝ) * (c + d * (0 : Nat)) at h0
  norm_num [bar] at h0
  have h7 := h 7
  change (-(((3 : Nat) : ℝ) * u 0 * u 0 * u 2) + (-(((3 : Nat) : ℝ) * u 0 * u 1 * u 1) + ((((3 : Nat) : ℝ) * u 4 * u 4 * u 7) + (0 : ℝ)))) = (bar 7 : ℝ) * (c + d * (7 : Nat)) at h7
  norm_num [bar] at h7
  have h14 := h 14
  change (-(((6 : Nat) : ℝ) * u 1 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 4 * u 7 * u 7) + (-(((6 : Nat) : ℝ) * u 8 * u 10 * u 11) + (-(((3 : Nat) : ℝ) * u 9 * u 9 * u 11) + (0 : ℝ))))) = (bar 14 : ℝ) * (c + d * (14 : Nat)) at h14
  norm_num [bar] at h14
  have h21 := h 21
  change ((((1 : Nat) : ℝ) * u 7 * u 7 * u 7) + (0 : ℝ)) = (bar 21 : ℝ) * (c + d * (21 : Nat)) at h21
  norm_num [bar] at h21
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
  change (-(((1 : Nat) : ℝ) * u 4 * u 4 * u 4) + (-(((1 : Nat) : ℝ) * u 8 * u 8 * u 8) + (0 : ℝ))) = (bar 0 : ℝ) * (c + d * (0 : Nat)) at h0
  norm_num [bar] at h0
  have h16 := h 16
  change ((((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h19 := h 19
  change ((((3 : Nat) : ℝ) * u 9 * u 11 * u 11) + (0 : ℝ)) = (bar 19 : ℝ) * (c + d * (19 : Nat)) at h19
  norm_num [bar] at h19
  have h24 := h 24
  change (-(((1 : Nat) : ℝ) * u 11 * u 11 * u 11) + (0 : ℝ)) = (bar 24 : ℝ) * (c + d * (24 : Nat)) at h24
  norm_num [bar] at h24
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
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h13 := h 13
  change ((((3 : Nat) : ℝ) * u 0 * u 3 * u 3) + ((((3 : Nat) : ℝ) * u 1 * u 2 * u 2) + (0 : ℝ))) = (bar 13 : ℝ) * (c + d * (13 : Nat)) at h13
  norm_num [bar] at h13
  have h15 := h 15
  change ((((3 : Nat) : ℝ) * u 1 * u 3 * u 3) + ((((1 : Nat) : ℝ) * u 2 * u 2 * u 2) + ((((3 : Nat) : ℝ) * u 5 * u 7 * u 7) + ((((3 : Nat) : ℝ) * u 6 * u 6 * u 7) + ((((3 : Nat) : ℝ) * u 9 * u 10 * u 10) + (0 : ℝ)))))) = (bar 15 : ℝ) * (c + d * (15 : Nat)) at h15
  norm_num [bar] at h15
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
  change (-(((1 : Nat) : ℝ) * u 4 * u 4 * u 4) + (-(((1 : Nat) : ℝ) * u 8 * u 8 * u 8) + (0 : ℝ))) = (bar 0 : ℝ) * (c + d * (0 : Nat)) at h0
  norm_num [bar] at h0
  have h1 := h 1
  change ((((3 : Nat) : ℝ) * u 4 * u 4 * u 5) + (0 : ℝ)) = (bar 1 : ℝ) * (c + d * (1 : Nat)) at h1
  norm_num [bar] at h1
  have h2 := h 2
  change (-(((3 : Nat) : ℝ) * u 4 * u 5 * u 5) + (0 : ℝ)) = (bar 2 : ℝ) * (c + d * (2 : Nat)) at h2
  norm_num [bar] at h2
  have h3 := h 3
  change ((((1 : Nat) : ℝ) * u 0 * u 0 * u 0) + ((((1 : Nat) : ℝ) * u 5 * u 5 * u 5) + ((((3 : Nat) : ℝ) * u 8 * u 8 * u 9) + (0 : ℝ)))) = (bar 3 : ℝ) * (c + d * (3 : Nat)) at h3
  norm_num [bar] at h3
  have h4 := h 4
  change (-(((3 : Nat) : ℝ) * u 4 * u 4 * u 6) + (0 : ℝ)) = (bar 4 : ℝ) * (c + d * (4 : Nat)) at h4
  norm_num [bar] at h4
  have h5 := h 5
  change ((((3 : Nat) : ℝ) * u 0 * u 0 * u 1) + ((((6 : Nat) : ℝ) * u 4 * u 5 * u 6) + (0 : ℝ))) = (bar 5 : ℝ) * (c + d * (5 : Nat)) at h5
  norm_num [bar] at h5
  have h8 := h 8
  change (-(((3 : Nat) : ℝ) * u 0 * u 0 * u 3) + (-(((6 : Nat) : ℝ) * u 4 * u 5 * u 7) + (-(((3 : Nat) : ℝ) * u 4 * u 6 * u 6) + (-(((3 : Nat) : ℝ) * u 8 * u 8 * u 11) + (0 : ℝ))))) = (bar 8 : ℝ) * (c + d * (8 : Nat)) at h8
  norm_num [bar] at h8
  have h10 := h 10
  change (-(((6 : Nat) : ℝ) * u 0 * u 1 * u 3) + (0 : ℝ)) = (bar 10 : ℝ) * (c + d * (10 : Nat)) at h10
  norm_num [bar] at h10
  have h12 := h 12
  change ((((6 : Nat) : ℝ) * u 0 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 1 * u 1 * u 3) + (-(((6 : Nat) : ℝ) * u 5 * u 6 * u 7) + (-(((1 : Nat) : ℝ) * u 6 * u 6 * u 6) + (-(((3 : Nat) : ℝ) * u 8 * u 10 * u 10) + (-(((3 : Nat) : ℝ) * u 9 * u 9 * u 10) + (0 : ℝ))))))) = (bar 12 : ℝ) * (c + d * (12 : Nat)) at h12
  norm_num [bar] at h12
  have h13 := h 13
  change ((((3 : Nat) : ℝ) * u 0 * u 3 * u 3) + ((((3 : Nat) : ℝ) * u 1 * u 2 * u 2) + (0 : ℝ))) = (bar 13 : ℝ) * (c + d * (13 : Nat)) at h13
  norm_num [bar] at h13
  have h16 := h 16
  change (-(((3 : Nat) : ℝ) * u 2 * u 2 * u 3) + (-(((3 : Nat) : ℝ) * u 8 * u 11 * u 11) + (0 : ℝ))) = (bar 16 : ℝ) * (c + d * (16 : Nat)) at h16
  norm_num [bar] at h16
  have h18 := h 18
  change (-(((1 : Nat) : ℝ) * u 3 * u 3 * u 3) + (-(((3 : Nat) : ℝ) * u 6 * u 7 * u 7) + (-(((1 : Nat) : ℝ) * u 10 * u 10 * u 10) + (0 : ℝ)))) = (bar 18 : ℝ) * (c + d * (18 : Nat)) at h18
  norm_num [bar] at h18
  have h21 := h 21
  change ((((1 : Nat) : ℝ) * u 7 * u 7 * u 7) + (0 : ℝ)) = (bar 21 : ℝ) * (c + d * (21 : Nat)) at h21
  norm_num [bar] at h21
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
end PEqualNP.Outside.L_gct_238.SquarePencil
