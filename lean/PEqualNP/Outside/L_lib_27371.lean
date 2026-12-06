import Mathlib.Data.Fin.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27371_aux

theorem fin3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def f (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem finj : ∀ x y z w : Fin 3, x ≠ y → z ≠ w → f x y z ≠ f x y w := by decide

theorem fx : ∀ x y : Fin 3, f x y x = 0 := by decide

theorem fy : ∀ x y : Fin 3, x ≠ y → f x y y = 1 := by decide

set_option maxHeartbeats 0 in
theorem tree (col : ℕ → Fin 3) (e0 : col 0 ≠ col 6) (e1 : col 0 ≠ col 7) (e2 : col 0 ≠ col 25) (e3 : col 1 ≠ col 4) (e4 : col 1 ≠ col 7) (e5 : col 1 ≠ col 13) (e6 : col 1 ≠ col 14) (e7 : col 2 ≠ col 8) (e8 : col 2 ≠ col 11) (e9 : col 2 ≠ col 19) (e10 : col 2 ≠ col 30) (e11 : col 3 ≠ col 9) (e12 : col 3 ≠ col 17) (e13 : col 3 ≠ col 24) (e14 : col 3 ≠ col 26) (e15 : col 3 ≠ col 27) (e16 : col 4 ≠ col 16) (e17 : col 4 ≠ col 25) (e18 : col 5 ≠ col 9) (e19 : col 5 ≠ col 13) (e20 : col 5 ≠ col 16) (e21 : col 5 ≠ col 28) (e22 : col 5 ≠ col 29) (e23 : col 6 ≠ col 13) (e24 : col 6 ≠ col 14) (e25 : col 6 ≠ col 16) (e26 : col 7 ≠ col 16) (e27 : col 7 ≠ col 21) (e28 : col 8 ≠ col 10) (e29 : col 8 ≠ col 15) (e30 : col 8 ≠ col 20) (e31 : col 9 ≠ col 23) (e32 : col 10 ≠ col 11) (e33 : col 10 ≠ col 12) (e34 : col 10 ≠ col 23) (e35 : col 11 ≠ col 17) (e36 : col 11 ≠ col 27) (e37 : col 12 ≠ col 15) (e38 : col 12 ≠ col 28) (e39 : col 12 ≠ col 30) (e40 : col 13 ≠ col 21) (e41 : col 14 ≠ col 25) (e42 : col 15 ≠ col 18) (e43 : col 15 ≠ col 29) (e44 : col 17 ≠ col 23) (e45 : col 18 ≠ col 19) (e46 : col 18 ≠ col 22) (e47 : col 18 ≠ col 30) (e48 : col 19 ≠ col 24) (e49 : col 19 ≠ col 27) (e50 : col 20 ≠ col 28) (e51 : col 20 ≠ col 29) (e52 : col 20 ≠ col 30) (e53 : col 21 ≠ col 25) (e54 : col 22 ≠ col 24) (e55 : col 22 ≠ col 26) (e56 : col 22 ≠ col 29) (e57 : col 23 ≠ col 28) (e58 : col 25 ≠ col 26) (h1 : col 1 = 0) (h4 : col 4 = 1) : False := by
  rcases fin3 (col 25) with h25 | h25 | h25
  rcases fin3 (col 7) with h7 | h7 | h7
  exact e4 (h1.trans h7.symm)
  rcases fin3 (col 0) with h0 | h0 | h0
  exact e2 (h0.trans h25.symm)
  exact e1 (h0.trans h7.symm)
  rcases fin3 (col 21) with h21 | h21 | h21
  exact e53 (h21.trans h25.symm)
  exact e27 (h7.trans h21.symm)
  rcases fin3 (col 13) with h13 | h13 | h13
  exact e5 (h1.trans h13.symm)
  rcases fin3 (col 6) with h6 | h6 | h6
  rcases fin3 (col 16) with h16 | h16 | h16
  exact e25 (h6.trans h16.symm)
  exact e16 (h4.trans h16.symm)
  rcases fin3 (col 5) with h5 | h5 | h5
  rcases fin3 (col 28) with h28 | h28 | h28
  exact e21 (h5.trans h28.symm)
  rcases fin3 (col 12) with h12 | h12 | h12
  rcases fin3 (col 10) with h10 | h10 | h10
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e13 (h3.trans h24.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e55 (h22.trans h26.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  exact e52 (h20.trans h30.symm)
  exact e51 (h20.trans h29.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e48 (h19.trans h24.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  exact e14 (h3.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e47 (h18.trans h30.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  exact e14 (h3.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e13 (h3.trans h24.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  exact e12 (h3.trans h17.symm)
  exact e11 (h3.trans h9.symm)
  exact e55 (h22.trans h26.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e52 (h20.trans h30.symm)
  exact e51 (h20.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e42 (h15.trans h18.symm)
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  exact e12 (h3.trans h17.symm)
  exact e32 (h10.trans h11.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e13 (h3.trans h24.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  exact e12 (h3.trans h17.symm)
  exact e11 (h3.trans h9.symm)
  exact e55 (h22.trans h26.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e10 (h2.trans h30.symm)
  exact e43 (h15.trans h29.symm)
  exact e28 (h8.trans h10.symm)
  exact e57 (h23.trans h28.symm)
  exact e34 (h10.trans h23.symm)
  exact e38 (h12.trans h28.symm)
  rcases fin3 (col 10) with h10 | h10 | h10
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e57 (h23.trans h28.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e7 (h2.trans h8.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e37 (h12.trans h15.symm)
  exact e47 (h18.trans h30.symm)
  exact e45 (h18.trans h19.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e8 (h2.trans h11.symm)
  exact e36 (h11.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e39 (h12.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  exact e29 (h8.trans h15.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e46 (h18.trans h22.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e46 (h18.trans h22.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e39 (h12.trans h30.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e14 (h3.trans h26.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  exact e51 (h20.trans h29.symm)
  exact e37 (h12.trans h15.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e48 (h19.trans h24.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  exact e14 (h3.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e45 (h18.trans h19.symm)
  exact e29 (h8.trans h15.symm)
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e39 (h12.trans h30.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 12) with h12 | h12 | h12
  rcases fin3 (col 10) with h10 | h10 | h10
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e51 (h20.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  exact e14 (h3.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e43 (h15.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e42 (h15.trans h18.symm)
  exact e45 (h18.trans h19.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e46 (h18.trans h22.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e14 (h3.trans h26.symm)
  exact e11 (h3.trans h9.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  exact e14 (h3.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e29 (h8.trans h15.symm)
  exact e34 (h10.trans h23.symm)
  exact e57 (h23.trans h28.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e51 (h20.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e14 (h3.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  exact e8 (h2.trans h11.symm)
  exact e32 (h10.trans h11.symm)
  exact e10 (h2.trans h30.symm)
  exact e43 (h15.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e54 (h22.trans h24.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e54 (h22.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e42 (h15.trans h18.symm)
  exact e32 (h10.trans h11.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e13 (h3.trans h24.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  exact e12 (h3.trans h17.symm)
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e55 (h22.trans h26.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e10 (h2.trans h30.symm)
  exact e43 (h15.trans h29.symm)
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 10) with h10 | h10 | h10
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e42 (h15.trans h18.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e43 (h15.trans h29.symm)
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  exact e29 (h8.trans h15.symm)
  exact e45 (h18.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e49 (h19.trans h27.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  exact e7 (h2.trans h8.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  exact e47 (h18.trans h30.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e42 (h15.trans h18.symm)
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  exact e47 (h18.trans h30.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e42 (h15.trans h18.symm)
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  exact e43 (h15.trans h29.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e7 (h2.trans h8.symm)
  exact e10 (h2.trans h30.symm)
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e49 (h19.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  exact e45 (h18.trans h19.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e7 (h2.trans h8.symm)
  exact e37 (h12.trans h15.symm)
  exact e29 (h8.trans h15.symm)
  exact e11 (h3.trans h9.symm)
  exact e57 (h23.trans h28.symm)
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  exact e51 (h20.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e54 (h22.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e47 (h18.trans h30.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e54 (h22.trans h24.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e54 (h22.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e58 (h25.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e42 (h15.trans h18.symm)
  exact e43 (h15.trans h29.symm)
  exact e32 (h10.trans h11.symm)
  exact e7 (h2.trans h8.symm)
  exact e10 (h2.trans h30.symm)
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  exact e28 (h8.trans h10.symm)
  exact e38 (h12.trans h28.symm)
  exact e19 (h5.trans h13.symm)
  exact e20 (h5.trans h16.symm)
  exact e23 (h6.trans h13.symm)
  exact e0 (h0.trans h6.symm)
  exact e40 (h13.trans h21.symm)
  rcases fin3 (col 16) with h16 | h16 | h16
  rcases fin3 (col 0) with h0 | h0 | h0
  exact e2 (h0.trans h25.symm)
  rcases fin3 (col 6) with h6 | h6 | h6
  exact e25 (h6.trans h16.symm)
  exact e0 (h0.trans h6.symm)
  rcases fin3 (col 13) with h13 | h13 | h13
  exact e5 (h1.trans h13.symm)
  rcases fin3 (col 21) with h21 | h21 | h21
  exact e53 (h21.trans h25.symm)
  exact e40 (h13.trans h21.symm)
  exact e27 (h7.trans h21.symm)
  exact e23 (h6.trans h13.symm)
  exact e1 (h0.trans h7.symm)
  exact e16 (h4.trans h16.symm)
  exact e26 (h7.trans h16.symm)
  exact e17 (h4.trans h25.symm)
  rcases fin3 (col 14) with h14 | h14 | h14
  exact e6 (h1.trans h14.symm)
  rcases fin3 (col 6) with h6 | h6 | h6
  rcases fin3 (col 16) with h16 | h16 | h16
  exact e25 (h6.trans h16.symm)
  exact e16 (h4.trans h16.symm)
  rcases fin3 (col 7) with h7 | h7 | h7
  exact e4 (h1.trans h7.symm)
  rcases fin3 (col 0) with h0 | h0 | h0
  exact e0 (h0.trans h6.symm)
  exact e1 (h0.trans h7.symm)
  exact e2 (h0.trans h25.symm)
  exact e26 (h7.trans h16.symm)
  exact e24 (h6.trans h14.symm)
  rcases fin3 (col 13) with h13 | h13 | h13
  exact e5 (h1.trans h13.symm)
  rcases fin3 (col 16) with h16 | h16 | h16
  rcases fin3 (col 5) with h5 | h5 | h5
  exact e20 (h5.trans h16.symm)
  exact e19 (h5.trans h13.symm)
  rcases fin3 (col 21) with h21 | h21 | h21
  rcases fin3 (col 7) with h7 | h7 | h7
  exact e4 (h1.trans h7.symm)
  rcases fin3 (col 0) with h0 | h0 | h0
  rcases fin3 (col 28) with h28 | h28 | h28
  rcases fin3 (col 12) with h12 | h12 | h12
  exact e38 (h12.trans h28.symm)
  rcases fin3 (col 10) with h10 | h10 | h10
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e54 (h22.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e48 (h19.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e13 (h3.trans h24.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e54 (h22.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e8 (h2.trans h11.symm)
  exact e39 (h12.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  exact e51 (h20.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e30 (h8.trans h20.symm)
  exact e37 (h12.trans h15.symm)
  exact e29 (h8.trans h15.symm)
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e57 (h23.trans h28.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e42 (h15.trans h18.symm)
  exact e9 (h2.trans h19.symm)
  exact e49 (h19.trans h27.symm)
  exact e8 (h2.trans h11.symm)
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e46 (h18.trans h22.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e46 (h18.trans h22.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e8 (h2.trans h11.symm)
  exact e39 (h12.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  exact e28 (h8.trans h10.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  exact e28 (h8.trans h10.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e22 (h5.trans h29.symm)
  exact e7 (h2.trans h8.symm)
  exact e37 (h12.trans h15.symm)
  exact e42 (h15.trans h18.symm)
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e9 (h2.trans h19.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e32 (h10.trans h11.symm)
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  exact e31 (h9.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 10) with h10 | h10 | h10
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e39 (h12.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e54 (h22.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e47 (h18.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e48 (h19.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e13 (h3.trans h24.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e8 (h2.trans h11.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  exact e7 (h2.trans h8.symm)
  exact e52 (h20.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  exact e29 (h8.trans h15.symm)
  exact e51 (h20.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e57 (h23.trans h28.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e46 (h18.trans h22.symm)
  exact e58 (h25.trans h26.symm)
  exact e18 (h5.trans h9.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e45 (h18.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  exact e49 (h19.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e15 (h3.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e37 (h12.trans h15.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  exact e7 (h2.trans h8.symm)
  exact e52 (h20.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  exact e29 (h8.trans h15.symm)
  exact e51 (h20.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e30 (h8.trans h20.symm)
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 12) with h12 | h12 | h12
  rcases fin3 (col 10) with h10 | h10 | h10
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e12 (h3.trans h17.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  exact e52 (h20.trans h30.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e51 (h20.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e46 (h18.trans h22.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e46 (h18.trans h22.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e8 (h2.trans h11.symm)
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e49 (h19.trans h27.symm)
  exact e32 (h10.trans h11.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e10 (h2.trans h30.symm)
  exact e28 (h8.trans h10.symm)
  exact e58 (h25.trans h26.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e45 (h18.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e7 (h2.trans h8.symm)
  exact e42 (h15.trans h18.symm)
  exact e10 (h2.trans h30.symm)
  exact e49 (h19.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e32 (h10.trans h11.symm)
  exact e12 (h3.trans h17.symm)
  exact e18 (h5.trans h9.symm)
  exact e57 (h23.trans h28.symm)
  exact e34 (h10.trans h23.symm)
  exact e38 (h12.trans h28.symm)
  rcases fin3 (col 10) with h10 | h10 | h10
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e57 (h23.trans h28.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e39 (h12.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e46 (h18.trans h22.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e8 (h2.trans h11.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e51 (h20.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e39 (h12.trans h30.symm)
  exact e43 (h15.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e22 (h5.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e10 (h2.trans h30.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e12 (h3.trans h17.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e37 (h12.trans h15.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e51 (h20.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e14 (h3.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e39 (h12.trans h30.symm)
  exact e43 (h15.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e22 (h5.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e33 (h10.trans h12.symm)
  exact e21 (h5.trans h28.symm)
  exact e1 (h0.trans h7.symm)
  exact e0 (h0.trans h6.symm)
  rcases fin3 (col 28) with h28 | h28 | h28
  rcases fin3 (col 12) with h12 | h12 | h12
  exact e38 (h12.trans h28.symm)
  rcases fin3 (col 10) with h10 | h10 | h10
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e54 (h22.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e48 (h19.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e13 (h3.trans h24.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e54 (h22.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e8 (h2.trans h11.symm)
  exact e39 (h12.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  exact e51 (h20.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e30 (h8.trans h20.symm)
  exact e37 (h12.trans h15.symm)
  exact e29 (h8.trans h15.symm)
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e57 (h23.trans h28.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e42 (h15.trans h18.symm)
  exact e9 (h2.trans h19.symm)
  exact e49 (h19.trans h27.symm)
  exact e8 (h2.trans h11.symm)
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e46 (h18.trans h22.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e46 (h18.trans h22.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e8 (h2.trans h11.symm)
  exact e39 (h12.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  exact e28 (h8.trans h10.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  exact e28 (h8.trans h10.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e22 (h5.trans h29.symm)
  exact e7 (h2.trans h8.symm)
  exact e37 (h12.trans h15.symm)
  exact e42 (h15.trans h18.symm)
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e9 (h2.trans h19.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e32 (h10.trans h11.symm)
  exact e44 (h17.trans h23.symm)
  exact e12 (h3.trans h17.symm)
  exact e31 (h9.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 10) with h10 | h10 | h10
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e39 (h12.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e54 (h22.trans h24.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e47 (h18.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e48 (h19.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e13 (h3.trans h24.symm)
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e8 (h2.trans h11.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  exact e7 (h2.trans h8.symm)
  exact e52 (h20.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  exact e29 (h8.trans h15.symm)
  exact e51 (h20.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e57 (h23.trans h28.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e46 (h18.trans h22.symm)
  exact e58 (h25.trans h26.symm)
  exact e18 (h5.trans h9.symm)
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e45 (h18.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  exact e49 (h19.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e15 (h3.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e37 (h12.trans h15.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  exact e7 (h2.trans h8.symm)
  exact e52 (h20.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  exact e29 (h8.trans h15.symm)
  exact e51 (h20.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e30 (h8.trans h20.symm)
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 12) with h12 | h12 | h12
  rcases fin3 (col 10) with h10 | h10 | h10
  exact e33 (h10.trans h12.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e12 (h3.trans h17.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  exact e52 (h20.trans h30.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e51 (h20.trans h29.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 23) with h23 | h23 | h23
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e31 (h9.trans h23.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e46 (h18.trans h22.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e46 (h18.trans h22.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e8 (h2.trans h11.symm)
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  exact e49 (h19.trans h27.symm)
  exact e32 (h10.trans h11.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e9 (h2.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  exact e10 (h2.trans h30.symm)
  exact e28 (h8.trans h10.symm)
  exact e58 (h25.trans h26.symm)
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e44 (h17.trans h23.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  exact e10 (h2.trans h30.symm)
  exact e52 (h20.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e45 (h18.trans h19.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e46 (h18.trans h22.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e7 (h2.trans h8.symm)
  exact e42 (h15.trans h18.symm)
  exact e10 (h2.trans h30.symm)
  exact e49 (h19.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e32 (h10.trans h11.symm)
  exact e12 (h3.trans h17.symm)
  exact e18 (h5.trans h9.symm)
  exact e57 (h23.trans h28.symm)
  exact e34 (h10.trans h23.symm)
  exact e38 (h12.trans h28.symm)
  rcases fin3 (col 10) with h10 | h10 | h10
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e34 (h10.trans h23.symm)
  exact e57 (h23.trans h28.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e43 (h15.trans h29.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e10 (h2.trans h30.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e39 (h12.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e55 (h22.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  exact e45 (h18.trans h19.symm)
  exact e9 (h2.trans h19.symm)
  exact e46 (h18.trans h22.symm)
  exact e14 (h3.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e36 (h11.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e35 (h11.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e8 (h2.trans h11.symm)
  exact e22 (h5.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e37 (h12.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e51 (h20.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e12 (h3.trans h17.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e44 (h17.trans h23.symm)
  exact e18 (h5.trans h9.symm)
  exact e14 (h3.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e39 (h12.trans h30.symm)
  exact e43 (h15.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e22 (h5.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  rcases fin3 (col 8) with h8 | h8 | h8
  rcases fin3 (col 15) with h15 | h15 | h15
  exact e29 (h8.trans h15.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  exact e30 (h8.trans h20.symm)
  exact e50 (h20.trans h28.symm)
  rcases fin3 (col 29) with h29 | h29 | h29
  rcases fin3 (col 2) with h2 | h2 | h2
  exact e7 (h2.trans h8.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e47 (h18.trans h30.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e48 (h19.trans h24.symm)
  exact e54 (h22.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e35 (h11.trans h17.symm)
  exact e8 (h2.trans h11.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e13 (h3.trans h24.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e9 (h2.trans h19.symm)
  exact e45 (h18.trans h19.symm)
  exact e10 (h2.trans h30.symm)
  exact e39 (h12.trans h30.symm)
  rcases fin3 (col 11) with h11 | h11 | h11
  rcases fin3 (col 18) with h18 | h18 | h18
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e45 (h18.trans h19.symm)
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 9) with h9 | h9 | h9
  exact e11 (h3.trans h9.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e13 (h3.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e46 (h18.trans h22.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e14 (h3.trans h26.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e54 (h22.trans h24.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  exact e15 (h3.trans h27.symm)
  exact e10 (h2.trans h30.symm)
  exact e9 (h2.trans h19.symm)
  exact e42 (h15.trans h18.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  exact e56 (h22.trans h29.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  rcases fin3 (col 3) with h3 | h3 | h3
  exact e14 (h3.trans h26.symm)
  rcases fin3 (col 9) with h9 | h9 | h9
  rcases fin3 (col 23) with h23 | h23 | h23
  exact e31 (h9.trans h23.symm)
  exact e34 (h10.trans h23.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  exact e12 (h3.trans h17.symm)
  exact e44 (h17.trans h23.symm)
  exact e11 (h3.trans h9.symm)
  exact e18 (h5.trans h9.symm)
  rcases fin3 (col 17) with h17 | h17 | h17
  exact e35 (h11.trans h17.symm)
  rcases fin3 (col 24) with h24 | h24 | h24
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e36 (h11.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e15 (h3.trans h27.symm)
  exact e9 (h2.trans h19.symm)
  exact e54 (h22.trans h24.symm)
  exact e13 (h3.trans h24.symm)
  exact e12 (h3.trans h17.symm)
  exact e55 (h22.trans h26.symm)
  exact e58 (h25.trans h26.symm)
  exact e46 (h18.trans h22.symm)
  exact e32 (h10.trans h11.symm)
  exact e8 (h2.trans h11.symm)
  exact e43 (h15.trans h29.symm)
  exact e22 (h5.trans h29.symm)
  exact e37 (h12.trans h15.symm)
  exact e28 (h8.trans h10.symm)
  rcases fin3 (col 20) with h20 | h20 | h20
  rcases fin3 (col 29) with h29 | h29 | h29
  exact e51 (h20.trans h29.symm)
  rcases fin3 (col 15) with h15 | h15 | h15
  rcases fin3 (col 30) with h30 | h30 | h30
  exact e52 (h20.trans h30.symm)
  rcases fin3 (col 2) with h2 | h2 | h2
  rcases fin3 (col 11) with h11 | h11 | h11
  exact e8 (h2.trans h11.symm)
  exact e32 (h10.trans h11.symm)
  rcases fin3 (col 18) with h18 | h18 | h18
  exact e42 (h15.trans h18.symm)
  exact e47 (h18.trans h30.symm)
  rcases fin3 (col 19) with h19 | h19 | h19
  exact e9 (h2.trans h19.symm)
  rcases fin3 (col 22) with h22 | h22 | h22
  rcases fin3 (col 24) with h24 | h24 | h24
  exact e54 (h22.trans h24.symm)
  exact e48 (h19.trans h24.symm)
  rcases fin3 (col 26) with h26 | h26 | h26
  exact e55 (h22.trans h26.symm)
  rcases fin3 (col 3) with h3 | h3 | h3
  rcases fin3 (col 27) with h27 | h27 | h27
  exact e15 (h3.trans h27.symm)
  exact e49 (h19.trans h27.symm)
  exact e36 (h11.trans h27.symm)
  exact e14 (h3.trans h26.symm)
  exact e13 (h3.trans h24.symm)
  exact e58 (h25.trans h26.symm)
  exact e56 (h22.trans h29.symm)
  exact e46 (h18.trans h22.symm)
  exact e45 (h18.trans h19.symm)
  exact e10 (h2.trans h30.symm)
  exact e7 (h2.trans h8.symm)
  exact e39 (h12.trans h30.symm)
  exact e43 (h15.trans h29.symm)
  exact e29 (h8.trans h15.symm)
  exact e22 (h5.trans h29.symm)
  exact e50 (h20.trans h28.symm)
  exact e30 (h8.trans h20.symm)
  exact e33 (h10.trans h12.symm)
  exact e21 (h5.trans h28.symm)
  exact e40 (h13.trans h21.symm)
  exact e53 (h21.trans h25.symm)
  exact e16 (h4.trans h16.symm)
  exact e25 (h6.trans h16.symm)
  exact e23 (h6.trans h13.symm)
  exact e41 (h14.trans h25.symm)

end PEqualNP.Outside.L_lib_27371_aux

open PEqualNP.Outside.L_lib_27371_aux in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27371 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 7), (0, 25), (1, 4), (1, 7), (1, 13), (1, 14), (2, 8), (2, 11), (2, 19), (2, 30), (3, 9), (3, 17), (3, 24), (3, 26), (3, 27), (4, 16), (4, 25), (5, 9), (5, 13), (5, 16), (5, 28), (5, 29), (6, 13), (6, 14), (6, 16), (7, 16), (7, 21), (8, 10), (8, 15), (8, 20), (9, 23), (10, 11), (10, 12), (10, 23), (11, 17), (11, 27), (12, 15), (12, 28), (12, 30), (13, 21), (14, 25), (15, 18), (15, 29), (17, 23), (18, 19), (18, 22), (18, 30), (19, 24), (19, 27), (20, 28), (20, 29), (20, 30), (21, 25), (22, 24), (22, 26), (22, 29), (23, 28), (25, 26)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have e0 : col 0 ≠ col 6 := hcol (0, 6) (by simp)
  have e1 : col 0 ≠ col 7 := hcol (0, 7) (by simp)
  have e2 : col 0 ≠ col 25 := hcol (0, 25) (by simp)
  have e3 : col 1 ≠ col 4 := hcol (1, 4) (by simp)
  have e4 : col 1 ≠ col 7 := hcol (1, 7) (by simp)
  have e5 : col 1 ≠ col 13 := hcol (1, 13) (by simp)
  have e6 : col 1 ≠ col 14 := hcol (1, 14) (by simp)
  have e7 : col 2 ≠ col 8 := hcol (2, 8) (by simp)
  have e8 : col 2 ≠ col 11 := hcol (2, 11) (by simp)
  have e9 : col 2 ≠ col 19 := hcol (2, 19) (by simp)
  have e10 : col 2 ≠ col 30 := hcol (2, 30) (by simp)
  have e11 : col 3 ≠ col 9 := hcol (3, 9) (by simp)
  have e12 : col 3 ≠ col 17 := hcol (3, 17) (by simp)
  have e13 : col 3 ≠ col 24 := hcol (3, 24) (by simp)
  have e14 : col 3 ≠ col 26 := hcol (3, 26) (by simp)
  have e15 : col 3 ≠ col 27 := hcol (3, 27) (by simp)
  have e16 : col 4 ≠ col 16 := hcol (4, 16) (by simp)
  have e17 : col 4 ≠ col 25 := hcol (4, 25) (by simp)
  have e18 : col 5 ≠ col 9 := hcol (5, 9) (by simp)
  have e19 : col 5 ≠ col 13 := hcol (5, 13) (by simp)
  have e20 : col 5 ≠ col 16 := hcol (5, 16) (by simp)
  have e21 : col 5 ≠ col 28 := hcol (5, 28) (by simp)
  have e22 : col 5 ≠ col 29 := hcol (5, 29) (by simp)
  have e23 : col 6 ≠ col 13 := hcol (6, 13) (by simp)
  have e24 : col 6 ≠ col 14 := hcol (6, 14) (by simp)
  have e25 : col 6 ≠ col 16 := hcol (6, 16) (by simp)
  have e26 : col 7 ≠ col 16 := hcol (7, 16) (by simp)
  have e27 : col 7 ≠ col 21 := hcol (7, 21) (by simp)
  have e28 : col 8 ≠ col 10 := hcol (8, 10) (by simp)
  have e29 : col 8 ≠ col 15 := hcol (8, 15) (by simp)
  have e30 : col 8 ≠ col 20 := hcol (8, 20) (by simp)
  have e31 : col 9 ≠ col 23 := hcol (9, 23) (by simp)
  have e32 : col 10 ≠ col 11 := hcol (10, 11) (by simp)
  have e33 : col 10 ≠ col 12 := hcol (10, 12) (by simp)
  have e34 : col 10 ≠ col 23 := hcol (10, 23) (by simp)
  have e35 : col 11 ≠ col 17 := hcol (11, 17) (by simp)
  have e36 : col 11 ≠ col 27 := hcol (11, 27) (by simp)
  have e37 : col 12 ≠ col 15 := hcol (12, 15) (by simp)
  have e38 : col 12 ≠ col 28 := hcol (12, 28) (by simp)
  have e39 : col 12 ≠ col 30 := hcol (12, 30) (by simp)
  have e40 : col 13 ≠ col 21 := hcol (13, 21) (by simp)
  have e41 : col 14 ≠ col 25 := hcol (14, 25) (by simp)
  have e42 : col 15 ≠ col 18 := hcol (15, 18) (by simp)
  have e43 : col 15 ≠ col 29 := hcol (15, 29) (by simp)
  have e44 : col 17 ≠ col 23 := hcol (17, 23) (by simp)
  have e45 : col 18 ≠ col 19 := hcol (18, 19) (by simp)
  have e46 : col 18 ≠ col 22 := hcol (18, 22) (by simp)
  have e47 : col 18 ≠ col 30 := hcol (18, 30) (by simp)
  have e48 : col 19 ≠ col 24 := hcol (19, 24) (by simp)
  have e49 : col 19 ≠ col 27 := hcol (19, 27) (by simp)
  have e50 : col 20 ≠ col 28 := hcol (20, 28) (by simp)
  have e51 : col 20 ≠ col 29 := hcol (20, 29) (by simp)
  have e52 : col 20 ≠ col 30 := hcol (20, 30) (by simp)
  have e53 : col 21 ≠ col 25 := hcol (21, 25) (by simp)
  have e54 : col 22 ≠ col 24 := hcol (22, 24) (by simp)
  have e55 : col 22 ≠ col 26 := hcol (22, 26) (by simp)
  have e56 : col 22 ≠ col 29 := hcol (22, 29) (by simp)
  have e57 : col 23 ≠ col 28 := hcol (23, 28) (by simp)
  have e58 : col 25 ≠ col 26 := hcol (25, 26) (by simp)
  exact tree (fun v => f (col 1) (col 4) (col v)) (finj _ _ _ _ e3 e0) (finj _ _ _ _ e3 e1) (finj _ _ _ _ e3 e2) (finj _ _ _ _ e3 e3) (finj _ _ _ _ e3 e4) (finj _ _ _ _ e3 e5) (finj _ _ _ _ e3 e6) (finj _ _ _ _ e3 e7) (finj _ _ _ _ e3 e8) (finj _ _ _ _ e3 e9) (finj _ _ _ _ e3 e10) (finj _ _ _ _ e3 e11) (finj _ _ _ _ e3 e12) (finj _ _ _ _ e3 e13) (finj _ _ _ _ e3 e14) (finj _ _ _ _ e3 e15) (finj _ _ _ _ e3 e16) (finj _ _ _ _ e3 e17) (finj _ _ _ _ e3 e18) (finj _ _ _ _ e3 e19) (finj _ _ _ _ e3 e20) (finj _ _ _ _ e3 e21) (finj _ _ _ _ e3 e22) (finj _ _ _ _ e3 e23) (finj _ _ _ _ e3 e24) (finj _ _ _ _ e3 e25) (finj _ _ _ _ e3 e26) (finj _ _ _ _ e3 e27) (finj _ _ _ _ e3 e28) (finj _ _ _ _ e3 e29) (finj _ _ _ _ e3 e30) (finj _ _ _ _ e3 e31) (finj _ _ _ _ e3 e32) (finj _ _ _ _ e3 e33) (finj _ _ _ _ e3 e34) (finj _ _ _ _ e3 e35) (finj _ _ _ _ e3 e36) (finj _ _ _ _ e3 e37) (finj _ _ _ _ e3 e38) (finj _ _ _ _ e3 e39) (finj _ _ _ _ e3 e40) (finj _ _ _ _ e3 e41) (finj _ _ _ _ e3 e42) (finj _ _ _ _ e3 e43) (finj _ _ _ _ e3 e44) (finj _ _ _ _ e3 e45) (finj _ _ _ _ e3 e46) (finj _ _ _ _ e3 e47) (finj _ _ _ _ e3 e48) (finj _ _ _ _ e3 e49) (finj _ _ _ _ e3 e50) (finj _ _ _ _ e3 e51) (finj _ _ _ _ e3 e52) (finj _ _ _ _ e3 e53) (finj _ _ _ _ e3 e54) (finj _ _ _ _ e3 e55) (finj _ _ _ _ e3 e56) (finj _ _ _ _ e3 e57) (finj _ _ _ _ e3 e58) (fx _ _) (fy _ _ e3)
