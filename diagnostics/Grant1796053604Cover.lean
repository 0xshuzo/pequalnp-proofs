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
namespace RestoreInteraction
inductive Form (α : Type) where
  | leaf (x : α)
  | inv (t : Form α)
  | conj (l r : Form α)
  | disj (l r : Form α)

def Form.val (w : α → W) : Form α → W
  | .leaf x => w x
  | .inv t => ~~~(t.val w)
  | .conj l r => l.val w &&& r.val w
  | .disj l r => l.val w ||| r.val w

def Form.num [DecidableEq α] (x : α) : Form α → Nat
  | .leaf y => if x = y then 1 else 0
  | .inv t => t.num x
  | .conj l r | .disj l r => l.num x + r.num x

def code (u v : Nat) : K := (if u = 0 then 0 else 1) ||| (if v = 0 then 0 else 2)

private theorem splitCodes (x y x' y' : Nat) (hu : x+x' ≤ 1) (hv : y+y' ≤ 1) :
    code x y &&& code x' y' = 0 ∧ code (x+x') (y+y') = code x y ||| code x' y' := by
  have xh : x=0 ∨ x=1 := by omega
  have yh : y=0 ∨ y=1 := by omega
  have xh' : x'=0 ∨ x'=1 := by omega
  have yh' : y'=0 ∨ y'=1 := by omega
  rcases xh with rfl|rfl <;> rcases yh with rfl|rfl <;> rcases xh' with rfl|rfl <;>
    rcases yh' with rfl|rfl <;> first | decide | omega

theorem formBudget [DecidableEq α] (f : Form α) (u v : α) (uv : u ≠ v) (w : α → W)
    (hu : w u = 170) (hv : w v = 204) (he : ∀ x, x ≠ u → x ≠ v → w x ∈ bank 0)
    (pu : f.num u ≤ 1) (pv : f.num v ≤ 1) : f.val w ∈ bank (code (f.num u) (f.num v)) := by
  induction f with
  | leaf x =>
    by_cases su : x=u
    · subst x
      simpa [Form.val,Form.num,uv,Ne.symm uv,hu,code] using (show (170 : W) ∈ bank 1 by decide)
    by_cases sv : x=v
    · subst x
      simpa [Form.val,Form.num,uv,Ne.symm uv,hv,code] using (show (204 : W) ∈ bank 2 by decide)
    simpa [Form.val,Form.num,Ne.symm su,Ne.symm sv,code] using he x su sv
  | inv t it =>
    exact of_decide_eq_true (List.all_eq_true.mp (inverseOK _) _ (it pu pv))
  | conj l r il ir =>
    change l.num u + r.num u ≤ 1 at pu
    change l.num v + r.num v ≤ 1 at pv
    obtain ⟨dis,eq⟩ := splitCodes _ _ _ _ pu pv
    change l.val w &&& r.val w ∈ bank (code (l.num u + r.num u) (l.num v + r.num v))
    rw [eq]
    exact (paired dis (il (by omega) (by omega)) (ir (by omega) (by omega))).1
  | disj l r il ir =>
    change l.num u + r.num u ≤ 1 at pu
    change l.num v + r.num v ≤ 1 at pv
    obtain ⟨dis,eq⟩ := splitCodes _ _ _ _ pu pv
    change l.val w ||| r.val w ∈ bank (code (l.num u + r.num u) (l.num v + r.num v))
    rw [eq]
    exact (paired dis (il (by omega) (by omega)) (ir (by omega) (by omega))).2

-- Each edge chart is an eight-row restriction, allowing arbitrary constant/context
-- signals at all other raw vertices. The same unfolded gate formula is used on all edges.
theorem repeatedCover [DecidableEq α] (f : Form α) (G : SimpleGraph α)
    (chart : ∀ u v, G.Adj u v → ∃ w : α → W, w u = 170 ∧ w v = 204 ∧
      (∀ x, x ≠ u → x ≠ v → w x ∈ bank 0) ∧ f.val w = 232) :
    ∀ u v, G.Adj u v → 2 ≤ f.num u ∨ 2 ≤ f.num v := by
  intro u v adj
  obtain ⟨w,hu,hv,others,result⟩ := chart u v adj
  by_contra! contrary
  have bound := formBudget f u v adj.ne w hu hv others (by omega) (by omega)
  rw [result] at bound
  exact exclude _ bound
end RestoreInteraction
