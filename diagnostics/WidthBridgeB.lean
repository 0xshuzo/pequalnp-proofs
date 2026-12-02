import PEqualNP.Defs

-- Rational certificates for the trinomials of exponent width five.
noncomputable section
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


open Polynomial
abbrev P := ℝ[X]
def profile : Array (Array Nat) := #[#[0, 1, 2], #[0, 1, 3], #[0, 1, 4], #[0, 1, 5], #[0, 2, 3], #[0, 2, 4], #[0, 2, 5], #[0, 3, 4], #[0, 3, 5], #[0, 4, 5], #[1, 2, 3], #[1, 2, 4], #[1, 2, 5], #[1, 3, 4], #[1, 3, 5], #[1, 4, 5], #[2, 3, 4], #[2, 3, 5], #[2, 4, 5], #[3, 4, 5]]
def triples : Array (Nat × Nat × Nat) := #[(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 1, 2), (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
noncomputable def values (s : Nat → ℝ) (c : Nat → Nat → ℝ) (k : Nat) : ℝ :=
  let p := k/10
  let t := triples[k%10]!
  s p * c p t.1 * c p t.2.1 * c p t.2.2
theorem cubicalValues (s : Nat → ℝ) (c : Nat → Nat → ℝ) : Cubical (values s c) := by
  intro j
  fin_cases j <;> norm_num [rels,values,triples] <;> ring
noncomputable def polynomial (a b c : Nat) (v : Nat → ℝ) (l : List Nat) : P :=
  l.foldr (fun k p => C ((weights[k%10]! : ℝ) * v k) * X^(degree a b c k) + p) 0
theorem coefficient (a b c e : Nat) (v : Nat → ℝ) (l : List Nat) :
    (polynomial a b c v l).coeff e =
      weighted v (l.filterMap (fun k => if degree a b c k = e then some (k,weights[k%10]!) else none)) := by
  induction l with
  | nil => simp [polynomial,weighted]
  | cons k ks ih =>
    change (C ((weights[k%10]! : ℝ) * v k) * X^(degree a b c k) + polynomial a b c v ks).coeff e = _
    rw [coeff_add,coeff_C_mul,coeff_X_pow,ih]
    by_cases h : degree a b c k = e
    · simp [h,weighted]
    · have h' := Ne.symm h
      simp [h,h',weighted]
noncomputable def targetPoly : P := C desired[0]! * X^0 + C desired[1]! * X^1 + C desired[2]! * X^2 + C desired[3]! * X^3 + C desired[4]! * X^4 + C desired[5]! * X^5 + C desired[6]! * X^6 + C desired[7]! * X^7 + C desired[8]! * X^8 + C desired[9]! * X^9 + C desired[10]! * X^10 + C desired[11]! * X^11 + C desired[12]! * X^12 + C desired[13]! * X^13 + C desired[14]! * X^14 + C desired[15]! * X^15
theorem targetPolyPower : targetPoly = (X-C 1)^15 := by
  norm_num [targetPoly,desired] <;> simp only [(show (C (3:ℝ) : P) = (3:P) from Polynomial.C_eq_natCast 3), (show (C (6:ℝ) : P) = (6:P) from Polynomial.C_eq_natCast 6), (show (C (15:ℝ) : P) = (15:P) from Polynomial.C_eq_natCast 15), (show (C (105:ℝ) : P) = (105:P) from Polynomial.C_eq_natCast 105), (show (C (455:ℝ) : P) = (455:P) from Polynomial.C_eq_natCast 455), (show (C (1365:ℝ) : P) = (1365:P) from Polynomial.C_eq_natCast 1365), (show (C (3003:ℝ) : P) = (3003:P) from Polynomial.C_eq_natCast 3003), (show (C (5005:ℝ) : P) = (5005:P) from Polynomial.C_eq_natCast 5005), (show (C (6435:ℝ) : P) = (6435:P) from Polynomial.C_eq_natCast 6435)] <;> ring
theorem targetCoeff : ∀ e : Fin 16, targetPoly.coeff e.val = desired[e.val]! := by
  intro e
  simp only [targetPoly,coeff_add,coeff_C_mul,coeff_X_pow]
  fin_cases e <;> norm_num [desired]
theorem agreesOfEq (a b c : Nat) (v : Nat → ℝ)
    (h : polynomial a b c v (List.range 30) = (X-C 1)^15) : Agrees a b c v := by
  intro e
  rw [← targetPolyPower] at h
  have cmp := congrArg (fun p : P => p.coeff e.val) h
  simpa only [coefficient, targetCoeff, termRow] using cmp

noncomputable def input (j : Nat) (z : Nat → ℝ) : P :=
  C (z 0)*X^(profile[j]!)[0]! + C (z 1)*X^(profile[j]!)[1]! + C (z 2)*X^(profile[j]!)[2]!
private theorem expTable : ∀ j : Fin 20, ∀ t : Fin 10, (exponents[j.val]!)[t.val]! =
    (profile[j.val]!)[(triples[t.val]!).1]! + (profile[j.val]!)[(triples[t.val]!).2.1]! +
    (profile[j.val]!)[(triples[t.val]!).2.2]! := by decide +kernel

theorem physical (a b c : Fin 20) (s : Nat → ℝ) (v : Nat → Nat → ℝ) :
   polynomial a.val b.val c.val (values s v) (List.range 30) =
       C (s 0)*(input a.val (v 0))^3 + C (s 1)*(input b.val (v 1))^3 + C (s 2)*(input c.val (v 2))^3 := by
  change C ((1 : ℝ)*(s 0 * v 0 0 * v 0 0 * v 0 0)) * X^((exponents[a.val]!)[0]!) + (C ((3 : ℝ)*(s 0 * v 0 0 * v 0 0 * v 0 1)) * X^((exponents[a.val]!)[1]!) + (C ((3 : ℝ)*(s 0 * v 0 0 * v 0 0 * v 0 2)) * X^((exponents[a.val]!)[2]!) + (C ((3 : ℝ)*(s 0 * v 0 0 * v 0 1 * v 0 1)) * X^((exponents[a.val]!)[3]!) + (C ((6 : ℝ)*(s 0 * v 0 0 * v 0 1 * v 0 2)) * X^((exponents[a.val]!)[4]!) + (C ((3 : ℝ)*(s 0 * v 0 0 * v 0 2 * v 0 2)) * X^((exponents[a.val]!)[5]!) + (C ((1 : ℝ)*(s 0 * v 0 1 * v 0 1 * v 0 1)) * X^((exponents[a.val]!)[6]!) + (C ((3 : ℝ)*(s 0 * v 0 1 * v 0 1 * v 0 2)) * X^((exponents[a.val]!)[7]!) + (C ((3 : ℝ)*(s 0 * v 0 1 * v 0 2 * v 0 2)) * X^((exponents[a.val]!)[8]!) + (C ((1 : ℝ)*(s 0 * v 0 2 * v 0 2 * v 0 2)) * X^((exponents[a.val]!)[9]!) + (C ((1 : ℝ)*(s 1 * v 1 0 * v 1 0 * v 1 0)) * X^((exponents[b.val]!)[0]!) + (C ((3 : ℝ)*(s 1 * v 1 0 * v 1 0 * v 1 1)) * X^((exponents[b.val]!)[1]!) + (C ((3 : ℝ)*(s 1 * v 1 0 * v 1 0 * v 1 2)) * X^((exponents[b.val]!)[2]!) + (C ((3 : ℝ)*(s 1 * v 1 0 * v 1 1 * v 1 1)) * X^((exponents[b.val]!)[3]!) + (C ((6 : ℝ)*(s 1 * v 1 0 * v 1 1 * v 1 2)) * X^((exponents[b.val]!)[4]!) + (C ((3 : ℝ)*(s 1 * v 1 0 * v 1 2 * v 1 2)) * X^((exponents[b.val]!)[5]!) + (C ((1 : ℝ)*(s 1 * v 1 1 * v 1 1 * v 1 1)) * X^((exponents[b.val]!)[6]!) + (C ((3 : ℝ)*(s 1 * v 1 1 * v 1 1 * v 1 2)) * X^((exponents[b.val]!)[7]!) + (C ((3 : ℝ)*(s 1 * v 1 1 * v 1 2 * v 1 2)) * X^((exponents[b.val]!)[8]!) + (C ((1 : ℝ)*(s 1 * v 1 2 * v 1 2 * v 1 2)) * X^((exponents[b.val]!)[9]!) + (C ((1 : ℝ)*(s 2 * v 2 0 * v 2 0 * v 2 0)) * X^((exponents[c.val]!)[0]!) + (C ((3 : ℝ)*(s 2 * v 2 0 * v 2 0 * v 2 1)) * X^((exponents[c.val]!)[1]!) + (C ((3 : ℝ)*(s 2 * v 2 0 * v 2 0 * v 2 2)) * X^((exponents[c.val]!)[2]!) + (C ((3 : ℝ)*(s 2 * v 2 0 * v 2 1 * v 2 1)) * X^((exponents[c.val]!)[3]!) + (C ((6 : ℝ)*(s 2 * v 2 0 * v 2 1 * v 2 2)) * X^((exponents[c.val]!)[4]!) + (C ((3 : ℝ)*(s 2 * v 2 0 * v 2 2 * v 2 2)) * X^((exponents[c.val]!)[5]!) + (C ((1 : ℝ)*(s 2 * v 2 1 * v 2 1 * v 2 1)) * X^((exponents[c.val]!)[6]!) + (C ((3 : ℝ)*(s 2 * v 2 1 * v 2 1 * v 2 2)) * X^((exponents[c.val]!)[7]!) + (C ((3 : ℝ)*(s 2 * v 2 1 * v 2 2 * v 2 2)) * X^((exponents[c.val]!)[8]!) + (C ((1 : ℝ)*(s 2 * v 2 2 * v 2 2 * v 2 2)) * X^((exponents[c.val]!)[9]!) + (0)))))))))))))))))))))))))))))) = _
  have Ea0 : (exponents[a.val]!)[0]! = (profile[a.val]!)[0]! + (profile[a.val]!)[0]! + (profile[a.val]!)[0]! := expTable a 0
  have Ea1 : (exponents[a.val]!)[1]! = (profile[a.val]!)[0]! + (profile[a.val]!)[0]! + (profile[a.val]!)[1]! := expTable a 1
  have Ea2 : (exponents[a.val]!)[2]! = (profile[a.val]!)[0]! + (profile[a.val]!)[0]! + (profile[a.val]!)[2]! := expTable a 2
  have Ea3 : (exponents[a.val]!)[3]! = (profile[a.val]!)[0]! + (profile[a.val]!)[1]! + (profile[a.val]!)[1]! := expTable a 3
  have Ea4 : (exponents[a.val]!)[4]! = (profile[a.val]!)[0]! + (profile[a.val]!)[1]! + (profile[a.val]!)[2]! := expTable a 4
  have Ea5 : (exponents[a.val]!)[5]! = (profile[a.val]!)[0]! + (profile[a.val]!)[2]! + (profile[a.val]!)[2]! := expTable a 5
  have Ea6 : (exponents[a.val]!)[6]! = (profile[a.val]!)[1]! + (profile[a.val]!)[1]! + (profile[a.val]!)[1]! := expTable a 6
  have Ea7 : (exponents[a.val]!)[7]! = (profile[a.val]!)[1]! + (profile[a.val]!)[1]! + (profile[a.val]!)[2]! := expTable a 7
  have Ea8 : (exponents[a.val]!)[8]! = (profile[a.val]!)[1]! + (profile[a.val]!)[2]! + (profile[a.val]!)[2]! := expTable a 8
  have Ea9 : (exponents[a.val]!)[9]! = (profile[a.val]!)[2]! + (profile[a.val]!)[2]! + (profile[a.val]!)[2]! := expTable a 9
  have Eb0 : (exponents[b.val]!)[0]! = (profile[b.val]!)[0]! + (profile[b.val]!)[0]! + (profile[b.val]!)[0]! := expTable b 0
  have Eb1 : (exponents[b.val]!)[1]! = (profile[b.val]!)[0]! + (profile[b.val]!)[0]! + (profile[b.val]!)[1]! := expTable b 1
  have Eb2 : (exponents[b.val]!)[2]! = (profile[b.val]!)[0]! + (profile[b.val]!)[0]! + (profile[b.val]!)[2]! := expTable b 2
  have Eb3 : (exponents[b.val]!)[3]! = (profile[b.val]!)[0]! + (profile[b.val]!)[1]! + (profile[b.val]!)[1]! := expTable b 3
  have Eb4 : (exponents[b.val]!)[4]! = (profile[b.val]!)[0]! + (profile[b.val]!)[1]! + (profile[b.val]!)[2]! := expTable b 4
  have Eb5 : (exponents[b.val]!)[5]! = (profile[b.val]!)[0]! + (profile[b.val]!)[2]! + (profile[b.val]!)[2]! := expTable b 5
  have Eb6 : (exponents[b.val]!)[6]! = (profile[b.val]!)[1]! + (profile[b.val]!)[1]! + (profile[b.val]!)[1]! := expTable b 6
  have Eb7 : (exponents[b.val]!)[7]! = (profile[b.val]!)[1]! + (profile[b.val]!)[1]! + (profile[b.val]!)[2]! := expTable b 7
  have Eb8 : (exponents[b.val]!)[8]! = (profile[b.val]!)[1]! + (profile[b.val]!)[2]! + (profile[b.val]!)[2]! := expTable b 8
  have Eb9 : (exponents[b.val]!)[9]! = (profile[b.val]!)[2]! + (profile[b.val]!)[2]! + (profile[b.val]!)[2]! := expTable b 9
  have Ec0 : (exponents[c.val]!)[0]! = (profile[c.val]!)[0]! + (profile[c.val]!)[0]! + (profile[c.val]!)[0]! := expTable c 0
  have Ec1 : (exponents[c.val]!)[1]! = (profile[c.val]!)[0]! + (profile[c.val]!)[0]! + (profile[c.val]!)[1]! := expTable c 1
  have Ec2 : (exponents[c.val]!)[2]! = (profile[c.val]!)[0]! + (profile[c.val]!)[0]! + (profile[c.val]!)[2]! := expTable c 2
  have Ec3 : (exponents[c.val]!)[3]! = (profile[c.val]!)[0]! + (profile[c.val]!)[1]! + (profile[c.val]!)[1]! := expTable c 3
  have Ec4 : (exponents[c.val]!)[4]! = (profile[c.val]!)[0]! + (profile[c.val]!)[1]! + (profile[c.val]!)[2]! := expTable c 4
  have Ec5 : (exponents[c.val]!)[5]! = (profile[c.val]!)[0]! + (profile[c.val]!)[2]! + (profile[c.val]!)[2]! := expTable c 5
  have Ec6 : (exponents[c.val]!)[6]! = (profile[c.val]!)[1]! + (profile[c.val]!)[1]! + (profile[c.val]!)[1]! := expTable c 6
  have Ec7 : (exponents[c.val]!)[7]! = (profile[c.val]!)[1]! + (profile[c.val]!)[1]! + (profile[c.val]!)[2]! := expTable c 7
  have Ec8 : (exponents[c.val]!)[8]! = (profile[c.val]!)[1]! + (profile[c.val]!)[2]! + (profile[c.val]!)[2]! := expTable c 8
  have Ec9 : (exponents[c.val]!)[9]! = (profile[c.val]!)[2]! + (profile[c.val]!)[2]! + (profile[c.val]!)[2]! := expTable c 9
  simp only [Ea0, Ea1, Ea2, Ea3, Ea4, Ea5, Ea6, Ea7, Ea8, Ea9, Eb0, Eb1, Eb2, Eb3, Eb4, Eb5, Eb6, Eb7, Eb8, Eb9, Ec0, Ec1, Ec2, Ec3, Ec4, Ec5, Ec6, Ec7, Ec8, Ec9]
  simp [input,pow_add] <;> simp only [(show (C (3:ℝ) : P) = (3:P) from Polynomial.C_eq_natCast 3), (show (C (6:ℝ) : P) = (6:P) from Polynomial.C_eq_natCast 6), (show (C (15:ℝ) : P) = (15:P) from Polynomial.C_eq_natCast 15), (show (C (105:ℝ) : P) = (105:P) from Polynomial.C_eq_natCast 105), (show (C (455:ℝ) : P) = (455:P) from Polynomial.C_eq_natCast 455), (show (C (1365:ℝ) : P) = (1365:P) from Polynomial.C_eq_natCast 1365), (show (C (3003:ℝ) : P) = (3003:P) from Polynomial.C_eq_natCast 3003), (show (C (5005:ℝ) : P) = (5005:P) from Polynomial.C_eq_natCast 5005), (show (C (6435:ℝ) : P) = (6435:P) from Polynomial.C_eq_natCast 6435)] <;> ring

theorem fromPhysical (a b c : Fin 20) (s : Nat → ℝ) (v : Nat → Nat → ℝ)
    (exclude : ∀ z, Agrees a.val b.val c.val z → Cubical z → False) :
    C (s 0)*(input a.val (v 0))^3 + C (s 1)*(input b.val (v 1))^3 + C (s 2)*(input c.val (v 2))^3 ≠ (X-C 1)^15 := by
  intro h
  exact exclude _ (agreesOfEq _ _ _ _ ((physical a b c s v).trans h)) (cubicalValues s v)

end PEqualNP.Outside.L_gct_236.Width
