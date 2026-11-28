import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_166.ExitHulls
variable {V : Type}
inductive Tree (V : Type) where
  | leaf
  | node (v : V) (left right : Tree V)

def path (t : Tree V) (x : V → Bool) : List Bool :=
  match t with
  | .leaf => []
  | .node v l r => x v :: (if x v then path r x else path l x)

def inHull (A : Set (V → Bool)) (x : V → Bool) := ∀ v, ∃ a ∈ A, x v = a v

theorem path_hull (t : Tree V) (A : Set (V → Bool)) (x r : V → Bool)
    (h : inHull A x) (same : ∀ a ∈ A, path t a = path t r) : path t x = path t r := by
  induction t with
  | leaf => rfl
  | node v l rtree il ir =>
    have side (a) (ha : a ∈ A) : a v = r v := (List.cons.inj (same a ha)).1
    obtain ⟨a,ha,eq⟩ := h v
    have xeq := eq.trans (side a ha)
    cases b : r v with
    | false =>
      have rest (w) (hw : w ∈ A) : path l w = path l r := by
        simpa [path,side w hw,b] using (same w hw)
      simpa [path,xeq,b] using il rest
    | true =>
      have rest (w) (hw : w ∈ A) : path rtree w = path rtree r := by
        simpa [path,side w hw,b] using (same w hw)
      simpa [path,xeq,b] using ir rest

theorem two_exits (t : Tree V) (A : Set (V → Bool)) (r x y b : V → Bool)
    (hr : ∀ a ∈ A, path t a = path t r)
    (bridge : inHull A b) (mix : ∀ v, b v = x v ∨ b v = y v)
    (diff : path t x ≠ path t r) : path t x ≠ path t y := by
  intro eq
  have pair : inHull ({x,y} : Set (V → Bool)) b := by
    intro v
    rcases mix v with q|q
    · exact ⟨x,by simp,q⟩
    · exact ⟨y,by simp,q⟩
  have join : ∀ a ∈ ({x,y} : Set (V → Bool)), path t a = path t x := by
    intro a member
    rcases (show a=x ∨ a=y by simpa using member) with h|h
    · rw [h]
    · rw [h,eq]
  exact diff ((path_hull t _ b x pair join).symm.trans (path_hull t _ b r bridge hr))
end PEqualNP.Outside.L_pcx_166.ExitHulls

namespace PEqualNP.Outside.L_pcx_166.ColumnProfile
open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_166.ExitHulls
abbrev V := Fin 5 × Fin 4
abbrev B := V → Bool
def val (a : Nat) (v : V) := a.testBit (4*v.1.val+v.2.val)
def tableS : Array Nat := #[141377,139652,140312,280609,278914,279064,558113,557378,557588]
def tableR : Array Nat := #[541201,295441,533521,164881,272401,149521,540961,295201,532801,164161,270721,147841,529441,268321,528961,137281,266881,136321,99361,84001,98881,75841,82561,74881,540946,295186,532756,164116,270616,147736]
def family (f t : Fin 3) : B := val (tableS[3*f.val+t.val]!)
def target (f : Fin 5) (t : Fin 6) : B := val (tableR[6*f.val+t.val]!)
def left (p : Fin 3) : Fin 3 := if p=2 then 1 else 0
def right (p : Fin 3) : Fin 3 := if p=0 then 1 else 2
def reference (p : Fin 3) : Fin 5 := if p=0 then 1 else if p=1 then 0 else 4
def bridgeTable : Array Nat := #[139521,139281,139536,278785,278545,278800,557313,557073,557328]
def bridge (f p : Fin 3) : B := val (bridgeTable[3*f.val+p.val]!)
theorem witness : ∀ (f p : Fin 3) (v : V),
    (bridge f p v = family f (left p) v ∨ bridge f p v = family f (right p) v) ∧
    ∃ q : Fin 6, bridge f p v = target (reference p) q v := by decide +kernel

theorem distinct_exits (t : Tree V) (f p : Fin 3)
    (unique : ∀ q : Fin 6, path t (target (reference p) q) = path t (target (reference p) 0))
    (far : path t (family f (left p)) ≠ path t (target (reference p) 0)) :
    path t (family f (left p)) ≠ path t (family f (right p)) := by
  apply two_exits t (Set.range (target (reference p))) (target (reference p) 0) _ _ (bridge f p)
  · rintro a ⟨q,rfl⟩
    exact unique q
  · intro v
    obtain ⟨q,hit⟩ := (witness f p v).2
    exact ⟨_,⟨q,rfl⟩,hit⟩
  · intro v
    exact (witness f p v).1
  · exact far

def conflictTable : Array Nat := #[0,0,0,0,0,0,0,0,0,10,4,4,4,4,4,4,4,28,8,2,8,2,2,2,2,2,26,10,4,4,4,4,4,4,4,28,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,24,8,2,2,2,2,2,8,2,26,6,0,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0]
def cutIdx (f g i j : Fin 3) := conflictTable[27*f.val+9*g.val+3*i.val+j.val]!
def badBoard (f g i j : Fin 3) : B := val (tableR[cutIdx f g i j]!)
theorem cross : ∀ f g i j : Fin 3, f≠g → ∀ v : V,
    badBoard f g i j v=family f (left i) v ∨ badBoard f g i j v=family f (right i) v ∨
    badBoard f g i j v=family g (left j) v ∨ badBoard f g i j v=family g (right j) v := by decide +kernel

theorem falseHull (C : Clause V) (Q : List B) (x : B)
    (allFalse : ∀ y∈Q, ¬ ClauseSat y C) (inRange : ∀ v, ∃ y∈Q, x v=y v) : ¬ ClauseSat x C := by
  rintro ⟨l,hl,truth⟩
  obtain ⟨y,hy,eq⟩ := inRange l.1
  exact allFalse y hy ⟨l,hl,eq.symm.trans truth⟩

theorem incompatible (C : Clause V) (f g i j : Fin 3) (ne : f≠g)
    (a : ¬ ClauseSat (family f (left i)) C) (b : ¬ ClauseSat (family f (right i)) C)
    (c : ¬ ClauseSat (family g (left j)) C) (d : ¬ ClauseSat (family g (right j)) C) :
    ¬ ClauseSat (badBoard f g i j) C := by
  rintro ⟨l,hl,truth⟩
  rcases cross f g i j ne l.1 with e|e|e|e
  · exact a ⟨l,hl,e.symm.trans truth⟩
  · exact b ⟨l,hl,e.symm.trans truth⟩
  · exact c ⟨l,hl,e.symm.trans truth⟩
  · exact d ⟨l,hl,e.symm.trans truth⟩
end PEqualNP.Outside.L_pcx_166.ColumnProfile
