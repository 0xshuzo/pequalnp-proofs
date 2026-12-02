import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.FiveAxesPrices

def u : ℤ := 12005
def v : ℤ := -379

def intercept (t c : ℕ) : ℤ :=
  if t=0 then 647800 else if t=1 then
    (if c=0 then 639229 else 529036)
  else if c=0 then 638128 else if c=1 then 529927 else 415954

def heavyCost (t : ℕ) : ℤ :=
  if t=0 then -507697 else if t=1 then -512440 else -492637

def loadCost (t : ℕ) : ℤ :=
  if t=0 then -3418 else if t=1 then -2134 else -1913

def fee (t c h d : ℕ) : ℤ :=
  intercept t c + heavyCost t*h +
    loadCost t*(if t=2 ∧ h=1 then (2:ℤ) else 1)*d

def numer (t c n d : ℕ) : ℤ :=
  (10*u+49*v*c)^2*((n:ℤ)+d)^2

def denom (t n d e : ℕ) : ℤ :=
  (u+v*t)*u*((u+v*t)*((n:ℤ)+2*d+e)+v*((n:ℤ)+d)^2)

def test (t c h d : ℕ) : Bool :=
  if c ≤ t then
    let n := 25+c-t
    let m := if h=0 then 1 else 9
    let z := denom t n d (min (d*d) (m*d))
    if d ≤ n*m then decide (0 < z ∧ fee t c h d*z ≤ 1000000*numer t c n d) else true
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem profilePrice : ∀ (t c : Fin 3) (h : Fin 2) (d : Fin 246),
    test t c h d = true := by
  intro t
  fin_cases t <;> decide +kernel

theorem threeCosts :
  17000000 < 31*intercept 0 0 + 4*heavyCost 0 + 245*loadCost 0 ∧
  17000000 < 25*intercept 1 0 + 6*intercept 1 1 + 3*heavyCost 1 + 245*loadCost 1 ∧
  17000000 < 20*intercept 2 0 + 10*intercept 2 1 + intercept 2 2 +
    2*heavyCost 2 + 245*loadCost 2 := by decide

end PEqualNP.Outside.L_meta_10008.FiveAxesPrices
