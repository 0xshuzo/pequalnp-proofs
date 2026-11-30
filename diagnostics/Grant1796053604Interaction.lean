import PEqualNP.Defs
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace RestoreInteraction
abbrev K := BitVec 2
abbrev W := BitVec 8
def bank (k : K) : List W :=
  if k = 0 then [0, 15, 240, 255] else
  if k = 1 then [0, 5, 10, 15, 80, 85, 95, 160, 170, 175, 240, 245, 250, 255] else
  if k = 2 then [0, 3, 12, 15, 48, 51, 63, 192, 204, 207, 240, 243, 252, 255] else
  [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 31, 32, 34, 35, 42, 47, 48, 49, 50, 51, 53, 55, 58, 59, 63, 64, 68, 69, 76, 79, 80, 81, 83, 84, 85, 87, 92, 93, 95, 112, 115, 117, 119, 127, 128, 136, 138, 140, 143, 160, 162, 163, 168, 170, 171, 172, 174, 175, 176, 179, 186, 187, 191, 192, 196, 197, 200, 202, 204, 205, 206, 207, 208, 213, 220, 221, 223, 224, 234, 236, 238, 239, 240, 241, 242, 243, 244, 245, 247, 248, 250, 251, 252, 253, 254, 255]

def invOK (i : K) : Bool := (bank i).all fun a => decide ((~~~a) ∈ bank i)
def pairOK (i j : K) : Bool := (bank i).all fun a => (bank j).all fun b =>
  decide ((a &&& b) ∈ bank (i ||| j) ∧ (a ||| b) ∈ bank (i ||| j))
theorem inverseOK : ∀ i : K, invOK i = true := by decide
theorem pairedOK : ∀ i j : K, i &&& j = 0 → pairOK i j = true := by decide
theorem exclude : ∀ i : K, (232 : W) ∉ bank i := by decide

inductive Expr where
  | u | v | env (lo hi : Bool) | neg (t : Expr) | meet (l r : Expr) | join (l r : Expr)

def Expr.tag : Expr → K
  | .u => 1 | .v => 2 | .env _ _ => 0 | .neg t => t.tag
  | .meet l r | .join l r => l.tag ||| r.tag

def Expr.word : Expr → W
  | .u => 170 | .v => 204 | .env lo hi => (if lo then 15 else 0) ||| (if hi then 240 else 0)
  | .neg t => ~~~t.word | .meet l r => l.word &&& r.word | .join l r => l.word ||| r.word

def Expr.linear : Expr → Prop
  | .u | .v | .env _ _ => True
  | .neg t => t.linear
  | .meet l r | .join l r => l.linear ∧ r.linear ∧ l.tag &&& r.tag = 0

theorem paired {i j : K} {a b : W} (dis : i &&& j = 0)
    (ha : a ∈ bank i) (hb : b ∈ bank j) :
    (a &&& b) ∈ bank (i ||| j) ∧ (a ||| b) ∈ bank (i ||| j) := by
  have hh := List.all_eq_true.mp (pairedOK i j dis) a ha
  exact of_decide_eq_true (List.all_eq_true.mp hh b hb)

theorem accepted (e : Expr) (h : e.linear) : e.word ∈ bank e.tag := by
  induction e with
  | u => decide
  | v => decide
  | env lo hi => cases lo <;> cases hi <;> decide
  | neg t ih =>
    exact of_decide_eq_true (List.all_eq_true.mp (inverseOK t.tag) t.word (ih h))
  | meet l r il ir => exact (paired h.2.2 (il h.1) (ir h.2.1)).1
  | join l r il ir => exact (paired h.2.2 (il h.1) (ir h.2.1)).2

-- Row index u + 2*v + 4*context. The lower half is AND and the upper half is OR.
theorem switchWord : ((170 : W) &&& 204 &&& 15) ||| ((170 ||| 204) &&& 240) = 232 := by decide
theorem no_switch (e : Expr) (h : e.linear) : e.word ≠ 232 := by
  intro he
  exact exclude e.tag (he ▸ accepted e h)
end RestoreInteraction
