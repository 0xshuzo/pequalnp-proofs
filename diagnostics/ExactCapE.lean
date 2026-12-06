import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25852_aux
abbrev R := Fin 18
abbrev J := Fin 3
abbrev V := Fin 15
abbrev S := Fin 20
abbrev Pt := S × J
abbrev Q := R × J
def board : List (List ℕ) := [[0, 3, 4], [5, 7, 8], [11, 13, 15], [16, 13, 18], [21, 1, 15], [23, 24, 15], [0, 19, 10], [16, 8, 6], [26, 10, 17], [28, 19, 24], [28, 8, 20], [3, 9, 5], [13, 27, 19], [4, 20, 16], [29, 14, 13], [21, 29, 19], [18, 8, 22], [2, 29, 5]]
def lit (p : Q) := (board.getD p.1.val []).getD p.2.val 0
def owner (p : Q) : V := ⟨lit p / 2 % 15, Nat.mod_lt _ (by decide)⟩
def signed (b : Bool) (p : Q) := b != (lit p % 2 == 1)
def parent (a b : R) (s : S) : R :=
  if h:s.val<18 then ⟨s.val,h⟩ else if s.val=18 then a else b
def atPort (a b : R) (p : Pt) : Q := (parent a b p.1,p.2)
def pos (v : V) (c : R) : J :=
  if owner (c,0)=v then 0 else if owner (c,1)=v then 1 else 2
def cells (a b : R) (v : V) : List Pt :=
  ((List.finRange 20).filter (fun s=>owner (parent a b s,pos v (parent a b s))=v)).map
    (fun s=>(s,pos v (parent a b s)))
theorem owners : ∀p : Q,(owner p).val = lit p/2 := by decide +kernel
theorem separate : ∀c : R,Function.Injective (fun j:J=>owner (c,j)) := by decide +kernel
theorem widths : ∀c : R,(board.getD c.val []).length=3 := by decide +kernel
theorem mem_cells (a b : R) (v : V) (p : Pt) : p∈cells a b v ↔ owner (atPort a b p)=v := by
  obtain ⟨s,j⟩:=p
  have base : ∀c:R,∀ j:J,owner (c,pos (owner (c,j)) c)=owner (c,j) := by decide +kernel
  constructor
  · intro h
    obtain ⟨t,ht,e⟩:=List.mem_map.mp h
    have vv:owner (parent a b t,pos v (parent a b t))=v := by simpa using (List.mem_filter.mp ht).2
    rw [←e]
    exact vv
  · intro h
    change owner (parent a b s,j)=v at h
    apply List.mem_map.mpr
    have eqp : pos v (parent a b s)=j := separate _ (by rw [←h];apply base)
    exact ⟨s,List.mem_filter.mpr ⟨List.mem_finRange _,by simpa [eqp] using h⟩,by simp [eqp]⟩

structure Link where
  v : V
  r : R
  s : R
  mask : ℕ
  deriving Inhabited, DecidableEq
def links : List Link := [⟨0, 0, 6, 4829⟩, ⟨0, 4, 6, 5848⟩, ⟨1, 0, 11, 27936⟩, ⟨1, 11, 17, 24724⟩, ⟨2, 0, 13, 4829⟩, ⟨2, 1, 11, 7720⟩, ⟨2, 1, 13, 23247⟩, ⟨2, 1, 17, 7791⟩, ⟨2, 11, 13, 21215⟩, ⟨2, 13, 17, 8039⟩, ⟨3, 1, 7, 23247⟩, ⟨4, 1, 11, 11552⟩, ⟨4, 1, 16, 25043⟩, ⟨4, 7, 11, 11560⟩, ⟨4, 7, 16, 25051⟩, ⟨4, 11, 16, 25047⟩, ⟨5, 2, 6, 5848⟩, ⟨5, 2, 8, 23527⟩, ⟨6, 2, 3, 23527⟩, ⟨6, 2, 14, 4788⟩, ⟨6, 3, 12, 1080⟩, ⟨6, 3, 14, 9368⟩, ⟨7, 2, 5, 5752⟩, ⟨7, 2, 14, 23527⟩, ⟨7, 4, 5, 5849⟩, ⟨7, 5, 14, 27079⟩, ⟨8, 3, 7, 23463⟩, ⟨8, 3, 13, 23467⟩, ⟨8, 7, 8, 9272⟩, ⟨8, 7, 13, 24728⟩, ⟨8, 8, 13, 23499⟩, ⟨9, 3, 6, 27431⟩, ⟨9, 3, 9, 31142⟩, ⟨9, 3, 16, 25479⟩, ⟨9, 9, 12, 1080⟩, ⟨9, 12, 16, 25543⟩, ⟨10, 4, 13, 5849⟩, ⟨10, 10, 13, 24728⟩, ⟨10, 13, 15, 8660⟩, ⟨11, 5, 16, 24966⟩, ⟨12, 5, 9, 5753⟩, ⟨13, 8, 12, 1080⟩, ⟨14, 10, 14, 9368⟩, ⟨14, 14, 17, 27979⟩, ⟨14, 15, 17, 24107⟩]
def linksAt (v:V) : List Link :=
  match v.val with
  | 0 => [⟨0, 0, 6, 4829⟩, ⟨0, 4, 6, 5848⟩]
  | 1 => [⟨1, 0, 11, 27936⟩, ⟨1, 11, 17, 24724⟩]
  | 2 => [⟨2, 0, 13, 4829⟩, ⟨2, 1, 11, 7720⟩, ⟨2, 1, 13, 23247⟩, ⟨2, 1, 17, 7791⟩, ⟨2, 11, 13, 21215⟩, ⟨2, 13, 17, 8039⟩]
  | 3 => [⟨3, 1, 7, 23247⟩]
  | 4 => [⟨4, 1, 11, 11552⟩, ⟨4, 1, 16, 25043⟩, ⟨4, 7, 11, 11560⟩, ⟨4, 7, 16, 25051⟩, ⟨4, 11, 16, 25047⟩]
  | 5 => [⟨5, 2, 6, 5848⟩, ⟨5, 2, 8, 23527⟩]
  | 6 => [⟨6, 2, 3, 23527⟩, ⟨6, 2, 14, 4788⟩, ⟨6, 3, 12, 1080⟩, ⟨6, 3, 14, 9368⟩]
  | 7 => [⟨7, 2, 5, 5752⟩, ⟨7, 2, 14, 23527⟩, ⟨7, 4, 5, 5849⟩, ⟨7, 5, 14, 27079⟩]
  | 8 => [⟨8, 3, 7, 23463⟩, ⟨8, 3, 13, 23467⟩, ⟨8, 7, 8, 9272⟩, ⟨8, 7, 13, 24728⟩, ⟨8, 8, 13, 23499⟩]
  | 9 => [⟨9, 3, 6, 27431⟩, ⟨9, 3, 9, 31142⟩, ⟨9, 3, 16, 25479⟩, ⟨9, 9, 12, 1080⟩, ⟨9, 12, 16, 25543⟩]
  | 10 => [⟨10, 4, 13, 5849⟩, ⟨10, 10, 13, 24728⟩, ⟨10, 13, 15, 8660⟩]
  | 11 => [⟨11, 5, 16, 24966⟩]
  | 12 => [⟨12, 5, 9, 5753⟩]
  | 13 => [⟨13, 8, 12, 1080⟩]
  | 14 => [⟨14, 10, 14, 9368⟩, ⟨14, 14, 17, 27979⟩, ⟨14, 15, 17, 24107⟩]
  | _ => []
theorem link_subset : ∀v:V,∀e∈linksAt v,e∈links := by decide +kernel
def paint (e : Link) (q : Q) : Option Bool :=
  if owner q=e.v then
    if q.1=e.r then some (signed false q) else if q.1=e.s then some (signed true q) else none
  else some (signed (e.mask.testBit (owner q).val) q)
set_option maxRecDepth 10000 in
theorem link_check : ∀e∈links,e.r≠e.s ∧ (owner (e.r,pos e.v e.r)=e.v ∧ owner (e.s,pos e.v e.s)=e.v) ∧
    ∀ c:R,∃p q : J,paint e (c,p)=some false ∧ paint e (c,q)=some true := by decide +kernel

structure Tab where
  v : V
  rows : List R
  weights : List ℕ
  deriving Inhabited, DecidableEq
def coreRows (v:V) : List R :=
  match v.val with
  | 0 => [0, 4, 6]
  | 1 => [0, 11, 17]
  | 2 => [0, 1, 11, 13, 17]
  | 3 => [1, 7]
  | 4 => [1, 7, 10, 11, 16]
  | 5 => [2, 6, 8]
  | 6 => [2, 3, 12, 14]
  | 7 => [2, 4, 5, 14]
  | 8 => [3, 7, 8, 13]
  | 9 => [3, 6, 9, 12, 15, 16]
  | 10 => [4, 10, 13, 15]
  | 11 => [5, 16]
  | 12 => [5, 9]
  | 13 => [8, 12]
  | 14 => [9, 10, 14, 15, 17]
  | _ => []
def groupTabs (v:V) : List Tab :=
  match v.val with
  | 0 => [⟨0, [0, 4, 6, 0, 0], [1, 0, 1, 1, 1]⟩, ⟨0, [0, 4, 6, 0], [0, 0, 0, 2]⟩, ⟨0, [0, 4, 6, 0, 4], [2, 0, 0, 2, 0]⟩, ⟨0, [0, 4, 6, 0, 6], [0, 0, 2, 0, 2]⟩, ⟨0, [0, 4, 6], [0, 0, 2]⟩, ⟨0, [0, 4, 6, 4], [0, 0, 0, 2]⟩, ⟨0, [0, 4, 6, 6], [2, 2, 0, 0]⟩, ⟨0, [0, 4, 6, 4, 0], [2, 0, 0, 0, 2]⟩, ⟨0, [0, 4, 6, 4, 4], [0, 1, 1, 1, 1]⟩, ⟨0, [0, 4, 6, 4, 6], [0, 0, 2, 0, 2]⟩, ⟨0, [0, 4, 6, 6, 0], [0, 0, 2, 2, 0]⟩, ⟨0, [0, 4, 6, 6, 4], [0, 0, 2, 2, 0]⟩, ⟨0, [0, 4, 6, 6, 6], [1, 1, 1, 1, 1]⟩]
  | 1 => [⟨1, [0, 11, 17, 0, 0], [1, 0, 1, 1, 1]⟩, ⟨1, [0, 11, 17, 0], [0, 0, 0, 2]⟩, ⟨1, [0, 11, 17, 0, 11], [0, 2, 0, 0, 2]⟩, ⟨1, [0, 11, 17, 0, 17], [0, 0, 2, 0, 2]⟩, ⟨1, [0, 11, 17], [0, 0, 2]⟩, ⟨1, [0, 11, 17, 11], [2, 0, 2, 0]⟩, ⟨1, [0, 11, 17, 17], [0, 0, 0, 2]⟩, ⟨1, [0, 11, 17, 11, 0], [0, 2, 0, 2, 0]⟩, ⟨1, [0, 11, 17, 11, 11], [1, 1, 1, 1, 1]⟩, ⟨1, [0, 11, 17, 11, 17], [0, 2, 0, 2, 0]⟩, ⟨1, [0, 11, 17, 17, 0], [0, 0, 2, 2, 0]⟩, ⟨1, [0, 11, 17, 17, 11], [0, 2, 0, 0, 2]⟩, ⟨1, [0, 11, 17, 17, 17], [0, 1, 1, 1, 1]⟩]
  | 2 => [⟨2, [0, 1, 11, 13, 17, 0, 0], [1, 0, 0, 0, 1, 1, 1]⟩, ⟨2, [0, 1, 11, 13, 17, 0, 1], [2, 0, 0, 0, 0, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 0], [0, 0, 0, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 0, 11], [0, 0, 2, 0, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 0, 13], [0, 0, 0, 2, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 0, 17], [0, 0, 0, 0, 2, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 1, 0], [2, 0, 0, 0, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 1, 1], [0, 1, 0, 0, 1, 1, 1]⟩, ⟨2, [0, 1, 11, 13, 17, 1], [0, 0, 0, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 1, 11], [0, 0, 2, 0, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 1, 13], [0, 0, 0, 2, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 1, 17], [0, 0, 0, 0, 2, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17], [0, 0, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 11], [0, 0, 0, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 13], [2, 0, 0, 0, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 17], [0, 0, 0, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 11, 0], [0, 0, 2, 0, 0, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 11, 1], [0, 0, 2, 0, 0, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 11, 11], [0, 0, 1, 0, 1, 1, 1]⟩, ⟨2, [0, 1, 11, 13, 17, 11, 13], [0, 0, 0, 2, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 11, 17], [0, 0, 0, 0, 2, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 13, 0], [0, 0, 0, 2, 0, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 13, 1], [0, 0, 0, 2, 0, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 13, 11], [0, 0, 0, 2, 0, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 13, 13], [1, 0, 0, 1, 1, 1, 1]⟩, ⟨2, [0, 1, 11, 13, 17, 13, 17], [0, 0, 0, 2, 0, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 17, 0], [0, 0, 0, 0, 2, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 17, 1], [0, 0, 0, 0, 2, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 17, 11], [0, 0, 0, 0, 2, 2, 0]⟩, ⟨2, [0, 1, 11, 13, 17, 17, 13], [0, 0, 0, 2, 0, 0, 2]⟩, ⟨2, [0, 1, 11, 13, 17, 17, 17], [0, 0, 0, 1, 1, 1, 1]⟩]
  | 3 => [⟨3, [1, 7], [0, 2]⟩, ⟨3, [1, 7, 1], [0, 0, 2]⟩, ⟨3, [1, 7, 7], [0, 0, 2]⟩, ⟨3, [1, 7, 1, 1], [1, 1, 1, 1]⟩, ⟨3, [1, 7, 1, 7], [2, 0, 2, 0]⟩, ⟨3, [1, 7, 7, 1], [2, 0, 0, 2]⟩, ⟨3, [1, 7, 7, 7], [1, 1, 1, 1]⟩]
  | 4 => [⟨4, [1, 7, 10, 11, 16], [0, 0, 0, 0, 2]⟩, ⟨4, [1, 7, 10, 11, 16, 1], [2, 0, 0, 0, 0, 2]⟩, ⟨4, [1, 7, 10, 11, 16, 7], [0, 0, 2, 0, 2, 0]⟩, ⟨4, [1, 7, 10, 11, 16, 10], [0, 0, 0, 0, 2, 2]⟩, ⟨4, [1, 7, 10, 11, 16, 11], [0, 0, 2, 0, 2, 0]⟩, ⟨4, [1, 7, 10, 11, 16, 16], [0, 0, 2, 2, 0, 0]⟩, ⟨4, [1, 7, 10, 11, 16, 1, 1], [1, 0, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 1, 7], [1, 1, 1, 0, 0, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 1, 10], [1, 0, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 1, 11], [1, 0, 1, 1, 0, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 1, 16], [1, 0, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 7, 1], [1, 1, 1, 0, 0, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 7, 7], [0, 1, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 7, 10], [0, 1, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 7, 11], [0, 1, 1, 1, 0, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 7, 16], [0, 1, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 10, 1], [1, 0, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 10, 7], [0, 1, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 10, 10], [0, 0, 1, 0, 2, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 10, 11], [0, 0, 1, 1, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 10, 16], [0, 0, 1, 1, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 11, 1], [1, 0, 1, 1, 0, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 11, 7], [0, 1, 1, 1, 0, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 11, 10], [0, 0, 1, 1, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 11, 11], [0, 0, 1, 1, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 11, 16], [0, 0, 1, 1, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 16, 1], [1, 0, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 16, 7], [0, 1, 1, 0, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 16, 10], [0, 0, 1, 1, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 16, 11], [0, 0, 1, 1, 1, 1, 1]⟩, ⟨4, [1, 7, 10, 11, 16, 16, 16], [0, 0, 1, 1, 1, 1, 1]⟩]
  | 5 => [⟨5, [2, 6, 8], [0, 0, 2]⟩, ⟨5, [2, 6, 8, 2], [2, 0, 0, 2]⟩, ⟨5, [2, 6, 8, 6], [0, 0, 0, 2]⟩, ⟨5, [2, 6, 8, 8], [0, 0, 0, 2]⟩, ⟨5, [2, 6, 8, 2, 2], [1, 1, 1, 1, 1]⟩, ⟨5, [2, 6, 8, 2, 6], [2, 0, 0, 2, 0]⟩, ⟨5, [2, 6, 8, 2, 8], [2, 0, 0, 2, 0]⟩, ⟨5, [2, 6, 8, 6, 2], [2, 0, 0, 0, 2]⟩, ⟨5, [2, 6, 8, 6, 6], [0, 1, 1, 1, 1]⟩, ⟨5, [2, 6, 8, 6, 8], [0, 0, 2, 0, 2]⟩, ⟨5, [2, 6, 8, 8, 2], [2, 0, 0, 0, 2]⟩, ⟨5, [2, 6, 8, 8, 6], [0, 0, 2, 2, 0]⟩, ⟨5, [2, 6, 8, 8, 8], [0, 1, 1, 1, 1]⟩]
  | 6 => [⟨6, [2, 3, 12, 14], [0, 0, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 2], [0, 0, 0, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 3], [0, 0, 2, 2, 0]⟩, ⟨6, [2, 3, 12, 14, 12], [0, 0, 0, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 14], [0, 0, 0, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 2, 2], [1, 0, 0, 1, 1, 1]⟩, ⟨6, [2, 3, 12, 14, 2, 3], [0, 2, 0, 0, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 2, 12], [0, 0, 2, 0, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 2, 14], [0, 0, 0, 2, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 3, 2], [0, 2, 0, 0, 2, 0]⟩, ⟨6, [2, 3, 12, 14, 3, 3], [0, 1, 1, 1, 1, 1]⟩, ⟨6, [2, 3, 12, 14, 3, 12], [0, 2, 0, 0, 2, 0]⟩, ⟨6, [2, 3, 12, 14, 3, 14], [0, 2, 0, 0, 2, 0]⟩, ⟨6, [2, 3, 12, 14, 12, 2], [0, 0, 2, 0, 2, 0]⟩, ⟨6, [2, 3, 12, 14, 12, 3], [0, 2, 0, 0, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 12, 12], [0, 0, 1, 1, 1, 1]⟩, ⟨6, [2, 3, 12, 14, 12, 14], [0, 0, 0, 2, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 14, 2], [0, 0, 0, 2, 2, 0]⟩, ⟨6, [2, 3, 12, 14, 14, 3], [0, 2, 0, 0, 0, 2]⟩, ⟨6, [2, 3, 12, 14, 14, 12], [0, 0, 0, 2, 2, 0]⟩, ⟨6, [2, 3, 12, 14, 14, 14], [0, 0, 1, 1, 1, 1]⟩]
  | 7 => [⟨7, [2, 4, 5, 14], [0, 0, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 2], [0, 0, 0, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 4], [0, 0, 0, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 5], [0, 2, 0, 2, 0]⟩, ⟨7, [2, 4, 5, 14, 14], [0, 0, 0, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 2, 2], [1, 0, 0, 1, 1, 1]⟩, ⟨7, [2, 4, 5, 14, 2, 4], [2, 0, 0, 0, 2, 0]⟩, ⟨7, [2, 4, 5, 14, 2, 5], [0, 0, 2, 0, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 2, 14], [0, 0, 0, 2, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 4, 2], [2, 0, 0, 0, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 4, 4], [0, 1, 0, 1, 1, 1]⟩, ⟨7, [2, 4, 5, 14, 4, 5], [0, 0, 2, 0, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 4, 14], [0, 0, 0, 2, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 5, 2], [0, 0, 2, 0, 2, 0]⟩, ⟨7, [2, 4, 5, 14, 5, 4], [0, 0, 2, 0, 2, 0]⟩, ⟨7, [2, 4, 5, 14, 5, 5], [0, 1, 1, 1, 1, 1]⟩, ⟨7, [2, 4, 5, 14, 5, 14], [0, 0, 2, 0, 2, 0]⟩, ⟨7, [2, 4, 5, 14, 14, 2], [0, 0, 0, 2, 2, 0]⟩, ⟨7, [2, 4, 5, 14, 14, 4], [0, 0, 0, 2, 2, 0]⟩, ⟨7, [2, 4, 5, 14, 14, 5], [0, 0, 2, 0, 0, 2]⟩, ⟨7, [2, 4, 5, 14, 14, 14], [0, 0, 1, 1, 1, 1]⟩]
  | 8 => [⟨8, [3, 7, 8, 13], [0, 0, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 3], [0, 0, 0, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 7], [0, 0, 0, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 8], [0, 0, 0, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 13], [0, 0, 0, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 3, 3], [1, 0, 0, 1, 1, 1]⟩, ⟨8, [3, 7, 8, 13, 3, 7], [2, 0, 0, 0, 2, 0]⟩, ⟨8, [3, 7, 8, 13, 3, 8], [0, 0, 2, 0, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 3, 13], [0, 0, 0, 2, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 7, 3], [2, 0, 0, 0, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 7, 7], [0, 1, 0, 1, 1, 1]⟩, ⟨8, [3, 7, 8, 13, 7, 8], [0, 0, 2, 0, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 7, 13], [0, 2, 0, 0, 2, 0]⟩, ⟨8, [3, 7, 8, 13, 8, 3], [0, 0, 2, 0, 2, 0]⟩, ⟨8, [3, 7, 8, 13, 8, 7], [0, 0, 2, 0, 2, 0]⟩, ⟨8, [3, 7, 8, 13, 8, 8], [0, 0, 1, 1, 1, 1]⟩, ⟨8, [3, 7, 8, 13, 8, 13], [0, 0, 0, 2, 0, 2]⟩, ⟨8, [3, 7, 8, 13, 13, 3], [0, 0, 0, 2, 2, 0]⟩, ⟨8, [3, 7, 8, 13, 13, 7], [0, 0, 0, 2, 2, 0]⟩, ⟨8, [3, 7, 8, 13, 13, 8], [0, 0, 0, 2, 2, 0]⟩, ⟨8, [3, 7, 8, 13, 13, 13], [0, 0, 1, 1, 1, 1]⟩]
  | 9 => [⟨9, [3, 6, 9, 12, 15, 16], [0, 0, 0, 0, 0, 2]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 3], [2, 0, 0, 0, 0, 0, 2]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 6], [0, 0, 0, 0, 2, 2, 0]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 9], [0, 0, 0, 0, 2, 2, 0]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 12], [0, 0, 0, 0, 2, 2, 0]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 15], [0, 0, 0, 0, 0, 2, 2]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 16], [0, 0, 0, 2, 2, 0, 0]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 3, 3], [2, 0, 0, 0, 0, 0, 2, 2]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 3, 6], [2, 0, 0, 0, 2, 0, 2, 0]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 3, 9], [1, 1, 1, 0, 1, 0, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 3, 12], [1, 1, 0, 1, 1, 0, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 3, 15], [2, 0, 0, 0, 0, 0, 2, 2]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 3, 16], [1, 1, 0, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 6, 3], [1, 1, 0, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 6, 6], [0, 1, 0, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 6, 9], [0, 1, 1, 0, 1, 0, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 6, 12], [0, 1, 0, 1, 1, 0, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 6, 15], [0, 1, 0, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 6, 16], [0, 1, 0, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 9, 3], [2, 0, 0, 0, 2, 0, 0, 2]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 9, 6], [0, 1, 1, 0, 1, 0, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 9, 9], [0, 0, 1, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 9, 12], [0, 0, 1, 1, 1, 0, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 9, 15], [0, 0, 1, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 9, 16], [0, 0, 1, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 12, 3], [2, 0, 0, 0, 2, 0, 0, 2]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 12, 6], [0, 1, 0, 1, 1, 0, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 12, 9], [0, 0, 1, 1, 1, 0, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 12, 12], [0, 0, 0, 1, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 12, 15], [0, 0, 0, 1, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 12, 16], [0, 0, 0, 1, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 15, 3], [1, 1, 0, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 15, 6], [0, 1, 0, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 15, 9], [0, 0, 1, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 15, 12], [0, 0, 0, 1, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 15, 15], [0, 0, 0, 0, 1, 2, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 15, 16], [0, 0, 0, 1, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 16, 3], [2, 0, 0, 0, 2, 0, 0, 2]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 16, 6], [0, 1, 0, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 16, 9], [0, 0, 1, 0, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 16, 12], [0, 0, 0, 1, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 16, 15], [0, 0, 0, 1, 1, 1, 1, 1]⟩, ⟨9, [3, 6, 9, 12, 15, 16, 16, 16], [0, 0, 0, 1, 1, 1, 1, 1]⟩]
  | 10 => [⟨10, [4, 10, 13, 15], [0, 0, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 4], [0, 0, 0, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 10], [0, 0, 0, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 13], [0, 0, 2, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 15], [0, 0, 0, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 4, 4], [1, 0, 0, 1, 1, 1]⟩, ⟨10, [4, 10, 13, 15, 4, 10], [2, 0, 0, 0, 2, 0]⟩, ⟨10, [4, 10, 13, 15, 4, 13], [0, 0, 2, 0, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 4, 15], [0, 0, 0, 2, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 10, 4], [2, 0, 0, 0, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 10, 10], [0, 1, 0, 1, 1, 1]⟩, ⟨10, [4, 10, 13, 15, 10, 13], [0, 0, 2, 0, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 10, 15], [0, 0, 0, 2, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 13, 4], [0, 0, 2, 0, 2, 0]⟩, ⟨10, [4, 10, 13, 15, 13, 10], [0, 0, 2, 0, 2, 0]⟩, ⟨10, [4, 10, 13, 15, 13, 13], [0, 0, 2, 0, 2, 2]⟩, ⟨10, [4, 10, 13, 15, 13, 15], [0, 0, 2, 0, 2, 0]⟩, ⟨10, [4, 10, 13, 15, 15, 4], [0, 0, 0, 2, 2, 0]⟩, ⟨10, [4, 10, 13, 15, 15, 10], [0, 0, 0, 2, 2, 0]⟩, ⟨10, [4, 10, 13, 15, 15, 13], [0, 0, 2, 0, 0, 2]⟩, ⟨10, [4, 10, 13, 15, 15, 15], [0, 0, 1, 1, 1, 1]⟩]
  | 11 => [⟨11, [5, 16], [0, 2]⟩, ⟨11, [5, 16, 5], [0, 0, 2]⟩, ⟨11, [5, 16, 16], [0, 0, 2]⟩, ⟨11, [5, 16, 5, 5], [1, 1, 1, 1]⟩, ⟨11, [5, 16, 5, 16], [2, 0, 2, 0]⟩, ⟨11, [5, 16, 16, 5], [2, 0, 0, 2]⟩, ⟨11, [5, 16, 16, 16], [1, 1, 1, 1]⟩]
  | 12 => [⟨12, [5, 9], [0, 2]⟩, ⟨12, [5, 9, 5], [0, 0, 2]⟩, ⟨12, [5, 9, 9], [0, 0, 2]⟩, ⟨12, [5, 9, 5, 5], [1, 1, 1, 1]⟩, ⟨12, [5, 9, 5, 9], [2, 0, 2, 0]⟩, ⟨12, [5, 9, 9, 5], [2, 0, 0, 2]⟩, ⟨12, [5, 9, 9, 9], [1, 1, 1, 1]⟩]
  | 13 => [⟨13, [8, 12], [0, 2]⟩, ⟨13, [8, 12, 8], [0, 0, 2]⟩, ⟨13, [8, 12, 12], [0, 0, 2]⟩, ⟨13, [8, 12, 8, 8], [1, 1, 1, 1]⟩, ⟨13, [8, 12, 8, 12], [2, 0, 2, 0]⟩, ⟨13, [8, 12, 12, 8], [2, 0, 0, 2]⟩, ⟨13, [8, 12, 12, 12], [1, 1, 1, 1]⟩]
  | 14 => [⟨14, [9, 10, 14, 15, 17], [0, 0, 0, 0, 2]⟩, ⟨14, [9, 10, 14, 15, 17, 9], [0, 0, 0, 0, 2, 2]⟩, ⟨14, [9, 10, 14, 15, 17, 10], [2, 0, 0, 0, 2, 0]⟩, ⟨14, [9, 10, 14, 15, 17, 14], [0, 0, 2, 0, 0, 2]⟩, ⟨14, [9, 10, 14, 15, 17, 15], [2, 0, 0, 0, 2, 0]⟩, ⟨14, [9, 10, 14, 15, 17, 17], [0, 0, 0, 0, 2, 2]⟩, ⟨14, [9, 10, 14, 15, 17, 9, 9], [1, 0, 0, 0, 2, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 9, 10], [1, 1, 0, 0, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 9, 14], [0, 0, 2, 0, 0, 2, 2]⟩, ⟨14, [9, 10, 14, 15, 17, 9, 15], [1, 0, 0, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 9, 17], [1, 0, 1, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 10, 9], [1, 1, 0, 0, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 10, 10], [1, 1, 0, 0, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 10, 14], [1, 1, 1, 0, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 10, 15], [1, 1, 0, 1, 0, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 10, 17], [2, 0, 0, 0, 2, 0, 2]⟩, ⟨14, [9, 10, 14, 15, 17, 14, 9], [2, 0, 2, 0, 0, 2, 0]⟩, ⟨14, [9, 10, 14, 15, 17, 14, 10], [1, 1, 1, 0, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 14, 14], [0, 0, 2, 0, 0, 2, 2]⟩, ⟨14, [9, 10, 14, 15, 17, 14, 15], [1, 1, 1, 1, 0, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 14, 17], [1, 1, 1, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 15, 9], [1, 0, 0, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 15, 10], [1, 1, 0, 1, 0, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 15, 14], [1, 1, 1, 1, 0, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 15, 15], [1, 0, 0, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 15, 17], [1, 0, 1, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 17, 9], [1, 0, 1, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 17, 10], [1, 1, 0, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 17, 14], [1, 1, 1, 1, 1, 1, 1]⟩, ⟨14, [9, 10, 14, 15, 17, 17, 15], [2, 0, 0, 0, 2, 2, 0]⟩, ⟨14, [9, 10, 14, 15, 17, 17, 17], [1, 0, 1, 1, 1, 1, 1]⟩]
  | _ => []
def tagRows (v:V) : List ℕ :=
  match v.val with
  | 0 => [1, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 1 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3]
  | 2 => [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 5]
  | 3 => [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 4, 0, 0, 0, 0, 5, 0]
  | 5 => [0, 0, 1, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0]
  | 7 => [0, 0, 1, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0]
  | 8 => [0, 0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 0, 0, 4, 0, 0, 0, 0]
  | 9 => [0, 0, 0, 1, 0, 0, 2, 0, 0, 3, 0, 0, 4, 0, 0, 5, 6, 0]
  | 10 => [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 4, 0, 0]
  | 11 => [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]
  | 12 => [0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
  | 13 => [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0]
  | 14 => [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 3, 4, 0, 5]
  | _ => []
def chartGrid (v:V) : List (List ℕ) :=
  match v.val with
  | 0 => [[4, 1, 5, 6], [1, 0, 2, 3], [5, 7, 8, 9], [6, 10, 11, 12]]
  | 1 => [[4, 1, 5, 6], [1, 0, 2, 3], [5, 7, 8, 9], [6, 10, 11, 12]]
  | 2 => [[12, 2, 8, 13, 14, 15], [2, 0, 1, 3, 4, 5], [8, 6, 7, 9, 10, 11], [13, 16, 17, 18, 19, 20], [14, 21, 22, 23, 24, 25], [15, 26, 27, 28, 29, 30]]
  | 3 => [[0, 1, 2], [1, 3, 4], [2, 5, 6]]
  | 4 => [[0, 1, 2, 3, 4, 5], [1, 6, 7, 8, 9, 10], [2, 11, 12, 13, 14, 15], [3, 16, 17, 18, 19, 20], [4, 21, 22, 23, 24, 25], [5, 26, 27, 28, 29, 30]]
  | 5 => [[0, 1, 2, 3], [1, 4, 5, 6], [2, 7, 8, 9], [3, 10, 11, 12]]
  | 6 => [[0, 1, 2, 3, 4], [1, 5, 6, 7, 8], [2, 9, 10, 11, 12], [3, 13, 14, 15, 16], [4, 17, 18, 19, 20]]
  | 7 => [[0, 1, 2, 3, 4], [1, 5, 6, 7, 8], [2, 9, 10, 11, 12], [3, 13, 14, 15, 16], [4, 17, 18, 19, 20]]
  | 8 => [[0, 1, 2, 3, 4], [1, 5, 6, 7, 8], [2, 9, 10, 11, 12], [3, 13, 14, 15, 16], [4, 17, 18, 19, 20]]
  | 9 => [[0, 1, 2, 3, 4, 5, 6], [1, 7, 8, 9, 10, 11, 12], [2, 13, 14, 15, 16, 17, 18], [3, 19, 20, 21, 22, 23, 24], [4, 25, 26, 27, 28, 29, 30], [5, 31, 32, 33, 34, 35, 36], [6, 37, 38, 39, 40, 41, 42]]
  | 10 => [[0, 1, 2, 3, 4], [1, 5, 6, 7, 8], [2, 9, 10, 11, 12], [3, 13, 14, 15, 16], [4, 17, 18, 19, 20]]
  | 11 => [[0, 1, 2], [1, 3, 4], [2, 5, 6]]
  | 12 => [[0, 1, 2], [1, 3, 4], [2, 5, 6]]
  | 13 => [[0, 1, 2], [1, 3, 4], [2, 5, 6]]
  | 14 => [[0, 1, 2, 3, 4, 5], [1, 6, 7, 8, 9, 10], [2, 11, 12, 13, 14, 15], [3, 16, 17, 18, 19, 20], [4, 21, 22, 23, 24, 25], [5, 26, 27, 28, 29, 30]]
  | _ => []
def priceGrid (v:V) : List (List ℕ) :=
  match v.val with
  | 0 => [[1, 1, 1, 2], [1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2, 2]]
  | 1 => [[1, 1, 2, 1], [1, 2, 2, 2], [2, 2, 2, 2], [1, 2, 2, 2]]
  | 2 => [[1, 1, 1, 1, 2, 1], [1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2]]
  | 3 => [[1, 1, 1], [1, 2, 2], [1, 2, 2]]
  | 4 => [[1, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2]]
  | 5 => [[1, 2, 1, 1], [2, 2, 2, 2], [1, 2, 2, 2], [1, 2, 2, 2]]
  | 6 => [[1, 1, 2, 1, 1], [1, 2, 2, 2, 2], [2, 2, 2, 2, 2], [1, 2, 2, 2, 2], [1, 2, 2, 2, 2]]
  | 7 => [[1, 1, 1, 2, 1], [1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [2, 2, 2, 2, 2], [1, 2, 2, 2, 2]]
  | 8 => [[1, 1, 1, 1, 1], [1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [1, 2, 2, 2, 2]]
  | 9 => [[1, 2, 2, 2, 2, 2, 2], [2, 3, 3, 3, 3, 3, 3], [2, 3, 2, 2, 2, 2, 2], [2, 3, 2, 2, 2, 2, 2], [2, 3, 2, 2, 2, 2, 2], [2, 3, 2, 2, 2, 2, 2], [2, 3, 2, 2, 2, 2, 2]]
  | 10 => [[1, 1, 1, 2, 1], [1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [2, 2, 2, 3, 2], [1, 2, 2, 2, 2]]
  | 11 => [[1, 1, 1], [1, 2, 2], [1, 2, 2]]
  | 12 => [[1, 1, 1], [1, 2, 2], [1, 2, 2]]
  | 13 => [[1, 1, 1], [1, 2, 2], [1, 2, 2]]
  | 14 => [[1, 2, 2, 2, 2, 2], [2, 2, 2, 3, 2, 3], [2, 2, 2, 3, 2, 3], [2, 3, 3, 3, 3, 3], [2, 2, 2, 3, 2, 3], [2, 3, 3, 3, 3, 3]]
  | _ => []
def tag (v:V) (r:R) := (tagRows v).getD r.val 0
def gridCell (g:List (List ℕ)) (x y:ℕ) := (g.getD x []).getD y 0
def chart (v:V) (x y:ℕ) := (groupTabs v).getD (gridCell (chartGrid v) x y) default
def tab (v:V) (a b:R) := chart v (tag v a) (tag v b)
def cap (v:V) (a b:R) := gridCell (priceGrid v) (tag v a) (tag v b)
def present (v:V) (r:R) : Bool := decide (owner (r,pos v r)=v)
def extra (v:V) (i:ℕ) : List R := if i=0 then [] else [(coreRows v).getD (i-1) 0]

theorem core_ok : ∀v:V,coreRows v=(List.finRange 18).filter (present v) := by decide +kernel
theorem tag_ok : ∀v:V,∀r:R,tag v r<(coreRows v).length+1 ∧
    extra v (tag v r)=(if present v r then [r] else []) := by decide +kernel

theorem move_filter {α β:Type} (xs:List α) (f:α→β) (t:β→Bool) :
    (xs.filter (fun x=>t (f x))).map f = (xs.map f).filter t := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:t (f x) <;> simp [h,ih]

theorem cell_rows (v:V) (a b:R) :
    (cells a b v).map (fun p=>parent a b p.1) =
    coreRows v ++ (if present v a then [a] else []) ++ (if present v b then [b] else []) := by
  unfold cells
  rw [List.map_map]
  change ((List.finRange 20).filter (fun s=>present v (parent a b s))).map (parent a b)=_
  have base : (List.finRange 20).map (parent a b)=List.finRange 18 ++ [a,b] := by rfl
  rw [move_filter,base,List.filter_append,←core_ok v]
  cases ha:present v a <;> cases hb:present v b <;> simp [ha,hb]

def massFlag : List Bool → List ℕ → ℕ
  | x::xs,w::ws => (if x then w else 0)+massFlag xs ws
  | _,_=>0
def has (r : R) (bit : Bool) (ts : List (R × Bool)) :=
  ts.any (fun p=>p.1==r && p.2==bit)
def goodPair (t : Tab) (bs : List Bool) (e : Link) : Bool :=
  let z := t.rows.zip bs
  e.v != t.v || (has e.r false z && has e.s false z) || (has e.r true z && has e.s true z)
def adm (t : Tab) (bs : List Bool) : Bool :=
  decide (2≤bs.count true) && decide (bs.count false≠1) && (linksAt t.v).all (goodPair t bs)
def pats : ℕ → List (List Bool)
  | 0=>[[]]
  | n+1 => let xs:=pats n;xs.map (false::·) ++ xs.map (true::·)
theorem is_pattern (bs : List Bool) : bs∈pats bs.length := by
  induction bs with
  | nil=>simp [pats]
  | cons b s ih=>cases b <;> simp [pats,ih]
def paid (t : Tab) : Bool :=
  (pats t.rows.length).all (fun bs=> decide (2≤massFlag bs t.weights) || !adm t bs)
def ChartOK (v:V) : Prop :=
  ∀i j:Fin ((coreRows v).length+1),paid (chart v i.val j.val)=true ∧
    (chart v i.val j.val).v=v ∧
    (chart v i.val j.val).rows=coreRows v ++ extra v i.val ++ extra v j.val ∧
    (chart v i.val j.val).weights.sum/2=gridCell (priceGrid v) i.val j.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase0 : ChartOK 0 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase1 : ChartOK 1 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase2 : ChartOK 2 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase3 : ChartOK 3 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase4 : ChartOK 4 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase5 : ChartOK 5 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase6 : ChartOK 6 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase7 : ChartOK 7 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase8 : ChartOK 8 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase9 : ChartOK 9 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase10 : ChartOK 10 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase11 : ChartOK 11 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase12 : ChartOK 12 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase13 : ChartOK 13 := by
  unfold ChartOK
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem costCase14 : ChartOK 14 := by
  unfold ChartOK
  decide +kernel
theorem chart_ok (v:V) : ChartOK v := by
  fin_cases v
  · exact costCase0
  · exact costCase1
  · exact costCase2
  · exact costCase3
  · exact costCase4
  · exact costCase5
  · exact costCase6
  · exact costCase7
  · exact costCase8
  · exact costCase9
  · exact costCase10
  · exact costCase11
  · exact costCase12
  · exact costCase13
  · exact costCase14

theorem metadata (v:V) (a b:R) : paid (tab v a b)=true ∧ (tab v a b).v=v ∧
    (tab v a b).rows=(cells a b v).map (fun p=>parent a b p.1) := by
  have hit:=chart_ok v ⟨tag v a,(tag_ok v a).1⟩ ⟨tag v b,(tag_ok v b).1⟩
  refine ⟨hit.1,hit.2.1,?_⟩
  change (chart v (tag v a) (tag v b)).rows=_
  rw [cell_rows,←(tag_ok v a).2,←(tag_ok v b).2]
  exact hit.2.2.1

theorem cap_eq (v:V) (a b:R) : (tab v a b).weights.sum/2=cap v a b :=
  (chart_ok v ⟨tag v a,(tag_ok v a).1⟩ ⟨tag v b,(tag_ok v b).1⟩).2.2.2

def fares (a b : R) := List.ofFn (fun v:V=>cap v a b)
def faresExcept (a b : R) (u : V) :=
  List.ofFn (fun v:V=>if v=u then 1 else cap v a b)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem totals : (fares 0 8).sum<18 ∧ (∀u:R,(fares 0 u).sum<19) ∧
  ∀a b:R, (fares a b).sum<20 ∨
  (((a=3 ∧ b=13) ∨ (a=13 ∧ b=3)) ∧ (faresExcept a b 2).sum<20 ∧ (faresExcept a b 8).sum<20) := by decide +kernel

theorem cost (v : V) (a b : R) (bs : List Bool) (len : bs.length=(tab v a b).rows.length)
    (valid : adm (tab v a b) bs=true) : 2≤massFlag bs (tab v a b).weights := by
  have pt:=(metadata v a b).1
  have sub:=is_pattern bs
  rw [len] at sub
  have test:=List.all_eq_true.mp pt bs sub
  simpa [valid] using test
end PEqualNP.Outside.L_lib_25852_aux

namespace PEqualNP.Outside.L_lib_25852_aux

structure Model (n : ℕ) (a b : R) where
  src : Pt → Fin n
  own : Fin n → V
  maps : ∀p, own (src p)=owner (atPort a b p)
  twice : ∀u,∃i j : Pt,i≠j ∧ src i=u ∧ src j=u
  bad : ¬∃A : Fin n→Bool,∀r:S,∃p q:J,
    signed (A (src (r,p))) (atPort a b (r,p)) ≠ signed (A (src (r,q))) (atPort a b (r,q))

theorem shared {n : ℕ} {a b:R} (M : Model n a b) (e:Link) (me:e∈links) :
    ∃i j : Pt, parent a b i.1=e.r ∧ parent a b j.1=e.s ∧
      M.own (M.src i)=e.v ∧ M.src i=M.src j := by
  classical
  by_contra no
  let First (u : Fin n) := ∃i:Pt,parent a b i.1=e.r ∧ M.src i=u
  let A (u : Fin n) := if M.own u=e.v then decide (¬First u) else e.mask.testBit (M.own u).val
  have val (i : Pt) (t:Bool) (ht : paint e (atPort a b i)=some t) :
      signed (A (M.src i)) (atPort a b i)=t := by
    let q:=atPort a b i
    change paint e q=some t at ht
    change signed (A (M.src i)) q=t
    have hown : M.own (M.src i)=owner q:=M.maps i
    by_cases hv : owner q=e.v
    · by_cases hr : q.1=e.r
      · have yes : First (M.src i):=⟨i,hr,rfl⟩
        simpa [A,hown,hv,yes,paint,hr] using ht
      by_cases hs:q.1=e.s
      · have nf : ¬First (M.src i):=by
          rintro ⟨j,hj,eq⟩
          exact no ⟨j,i,hj,hs,(congrArg M.own eq).trans (hown.trans hv),eq⟩
        have sr : e.s≠e.r := Ne.symm (link_check e me).1
        simpa [A,hown,hv,nf,paint,hr,hs,sr] using ht
      · simp [paint,hv,hr,hs] at ht
    · simpa [A,hown,paint,hv] using ht
  apply M.bad
  refine ⟨A,?_⟩
  intro r
  obtain ⟨p,q,hp,hq⟩:=(link_check e me).2.2 (parent a b r)
  exact ⟨p,q,by simp [val (r,p) false hp,val (r,q) true hq]⟩

theorem count_map_filter {α : Type} (xs : List α) (f : α→Bool) (b : Bool) :
    (xs.map f).count b=(xs.filter (fun i=>f i==b)).length := by
  induction xs with
  | nil=>rfl
  | cons i l ih=>cases h:f i <;> cases b <;> simp_all [List.count_cons]

theorem two_mem {α : Type} [DecidableEq α] (xs : List α) (f : α→Bool) (bit : Bool)
    {i j:α} (hi:i∈xs) (hj:j∈xs) (ne:i≠j) (fi:f i=bit) (fj:f j=bit) :
    2≤(xs.map f).count bit := by
  rw [count_map_filter]
  let ys:=xs.filter (fun i=>f i==bit)
  have sub : ({i,j}:Finset α)⊆ys.toFinset := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · simp [ys,hi,fi]
    · simp [ys,hj,fj]
  have h:=Finset.card_le_card sub
  simpa [ne] using h.trans (List.toFinset_card_le ys)

def flags {n : ℕ} {a b:R} (M:Model n a b) (v:V) (u:Fin n) :=
  (cells a b v).map (fun p=>decide (M.src p=u))

theorem occurrence {n : ℕ} {a b:R} (M:Model n a b) (u:Fin n) :
    ∃p q:Pt,p∈cells a b (M.own u) ∧ q∈cells a b (M.own u) ∧ p≠q ∧ M.src p=u ∧ M.src q=u := by
  obtain ⟨p,q,ne,hp,hq⟩:=M.twice u
  exact ⟨p,q,(mem_cells ..).mpr ((M.maps p).symm.trans (congrArg M.own hp)),
             (mem_cells ..).mpr ((M.maps q).symm.trans (congrArg M.own hq)),ne,hp,hq⟩

theorem zipped {α β γ : Type} (l:List α) (f:α→β) (g:α→γ) :
    (l.map f).zip (l.map g)=l.map (fun i=>(f i,g i)) := by
  induction l with
  | nil=>rfl
  | cons x xs ih=>simp [ih]

theorem flags_ok {n : ℕ} {a b:R} (M:Model n a b) (u:Fin n) :
    adm (tab (M.own u) a b) (flags M (M.own u) u)=true := by
  classical
  let v:=M.own u
  let l:=cells a b v
  let f (p:Pt):=decide (M.src p=u)
  let bs:=flags M v u
  have pos : 2≤bs.count true := by
    obtain ⟨p,q,hp,hq,ne,ep,eq⟩:=occurrence M u
    exact two_mem l f true hp hq ne (by simp [f,ep]) (by simp [f,eq])
  have neg : bs.count false≠1 := by
    by_cases h:∃p∈l,M.src p≠u
    · obtain ⟨p,inl,other⟩:=h
      have hv : M.own (M.src p)=v := (M.maps p).trans ((mem_cells ..).mp inl)
      obtain ⟨i,j,hi,hj,ne,ei,ej⟩:=occurrence M (M.src p)
      rw [hv] at hi hj
      have lb : 2≤bs.count false:=two_mem l f false hi hj ne (by simp [f,ei,other]) (by simp [f,ej,other])
      omega
    · have empty : false∉bs := by
        intro mem
        obtain ⟨p,hp,eq⟩:=List.mem_map.mp mem
        exact h ⟨p,hp,by simpa using eq⟩
      have z:=List.count_eq_zero.mpr empty
      omega
  have pair (e:Link) (me:e∈links) : goodPair (tab v a b) bs e=true := by
    obtain ⟨_,tv,rows⟩:=metadata v a b
    by_cases ev:e.v=v
    · obtain ⟨i,j,hi,hj,ov,eq⟩:=shared M e me
      have il:i∈l:=(mem_cells ..).mpr ((M.maps i).symm.trans (ov.trans ev))
      have jl:j∈l:=(mem_cells ..).mpr ((M.maps j).symm.trans ((congrArg M.own eq).symm.trans (ov.trans ev)))
      have bind (p:Pt) (pm:p∈l) : has (parent a b p.1) (f p) ((tab v a b).rows.zip bs)=true := by
        change has _ _ ((tab v a b).rows.zip (l.map f))=true
        rw [rows,zipped]
        apply List.any_eq_true.mpr
        exact ⟨(parent a b p.1,f p),List.mem_map_of_mem pm (f:=fun x:Pt=>(parent a b x.1,f x)),by simp⟩
      have first:=bind i il
      have second:=bind j jl
      have same:f j=f i :=by simp [f,eq]
      rw [hi] at first
      rw [hj,same] at second
      cases fb:f i <;> simp_all [goodPair,ev,tv]
    · simp [goodPair,tv,ev]
  change adm (tab v a b) bs=true
  simpa only [adm,decide_eq_true pos,decide_eq_true neg,Bool.true_and] using (List.all_eq_true.mpr (fun e he=>pair e (link_subset _ e he)))

def ballast {α:Type} [DecidableEq α] (l:List α) (w:List ℕ) (x:α) :=
  massFlag (l.map (fun p=>decide (p=x))) w

theorem ballast_sum {α:Type} [DecidableEq α] (l:List α) (s:Finset α) (w:List ℕ) :
    (∑ x∈s,ballast l w x)≤w.sum := by
  induction l generalizing w with
  | nil=>simp [ballast,massFlag]
  | cons y l ih=>
    cases w with
    | nil=>simp [ballast,massFlag]
    | cons t w=>
      have ea (x:α):ballast (y::l) (t::w) x=(if y=x then t else 0)+ballast l w x:=by simp [ballast,massFlag]
      simp only [ea,Finset.sum_add_distrib,List.sum_cons]
      have h:=ih w
      by_cases mem:y∈s <;> simpa [mem] using (show (if y∈s then t else 0)+(∑x∈s,ballast l w x)≤t+w.sum by split <;> omega)

def fiber {n} {a b:R} (M:Model n a b) (v:V) := Finset.univ.filter (fun u=>M.own u=v)

theorem budget {n} {a b:R} (M:Model n a b) (v:V) : (fiber M v).card≤cap v a b := by
  classical
  let ws:=(tab v a b).weights
  let xs:=(cells a b v).map M.src
  have mincost (u:Fin n) (mem:u∈fiber M v) : 2≤ballast xs ws u := by
    have e : M.own u=v :=(Finset.mem_filter.mp mem).2
    have ok:=flags_ok M u
    rw [e] at ok
    have len : (flags M v u).length=(tab v a b).rows.length := by
      rw [(metadata v a b).2.2]
      simp [flags]
    simpa [ballast,xs,flags,List.map_map,Function.comp_def,ws] using cost v a b _ len ok
  have sum:=Finset.sum_le_sum mincost
  have up:=ballast_sum xs (fiber M v) ws
  simp only [Finset.sum_const,nsmul_eq_mul] at sum
  have bound : (fiber M v).card*2 ≤ ws.sum := sum.trans up
  rw [←cap_eq v a b]
  change (fiber M v).card≤ws.sum/2
  omega

theorem sum_fiber {n} {a b:R} (M:Model n a b) : ∑v:V,(fiber M v).card=n := by
  simp only [fiber,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

end PEqualNP.Outside.L_lib_25852_aux
namespace PEqualNP.Outside.L_lib_25852_aux

def masks : List ℕ := [5077, 8036, 17359, 27942, 37841, 40800, 50123, 60706]
def lookup (a b:R) (v:V) (bs:List Bool) (p:Pt) := bs.getD ((cells a b v).idxOf p) false
def choice (a b:R) (s t:List Bool) (p:Pt) : ℕ :=
  let v:=owner (atPort a b p)
  if v=2 ∧ lookup a b 2 s p=true then 15
  else if v=8 ∧ lookup a b 8 t p=true then 16 else v.val
def exColor (a b:R) (s t:List Bool) (m:ℕ) (p:Pt) :=
  signed (m.testBit (choice a b s t p)) (atPort a b p)
def rowPass (x:S→J→Bool) : Bool :=
  (List.finRange 20).all (fun r=>(x r 0 != x r 1) || (x r 0 != x r 2))

theorem rowPass_sound (x:S→J→Bool) (ok:rowPass x=true) (r:S) :
    ∃j k:J,x r j≠x r k := by
  have test := List.all_eq_true.mp ok r (List.mem_finRange r)
  change ((x r 0 != x r 1) || (x r 0 != x r 2))=true at test
  by_cases one : x r 0=x r 1
  · by_cases two : x r 0=x r 2
    · simp [←one,←two] at test
    · exact ⟨0,2,two⟩
  · exact ⟨0,1,one⟩

def works (a b:R) (s t:List Bool) (m:ℕ) : Bool :=
  rowPass (fun r j=>exColor a b s t m (r,j))
def options (k:Tab) :=
  (pats k.rows.length).filter (fun s=>adm k s && decide (2≤s.count false))
def done (a b:R) := (options (tab 2 a b)).all (fun s=>
    (options (tab 8 a b)).all (fun t=>masks.any (works a b s t)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem exc_ok : done 3 13=true ∧ done 13 3=true := by decide +kernel

theorem read_mask {n} {a b:R} (M:Model n a b) (u:Fin n) (v:V) (p:Pt)
    (h:owner (atPort a b p)=v) : lookup a b v (flags M v u) p=decide (M.src p=u) := by
  have mem: p∈cells a b v := (mem_cells ..).mpr h
  have inb:=List.idxOf_lt_length_of_mem mem
  unfold lookup flags
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem inb,
    Option.map_some,Option.getD_some,List.getElem_idxOf]

theorem splitting {n} {a b:R} (M:Model n a b) (v:V) (big:1<(fiber M v).card) :
    ∃u:Fin n,M.own u=v ∧ flags M v u∈options (tab v a b) := by
  obtain ⟨u,hu,w,hw,ne⟩:=Finset.one_lt_card.mp big
  have ownu : M.own u=v:= (Finset.mem_filter.mp hu).2
  have ownw : M.own w=v:= (Finset.mem_filter.mp hw).2
  obtain ⟨i,j,mi,mj,diff,ei,ej⟩:=occurrence M w
  rw [ownw] at mi mj
  have cnt : 2≤(flags M v u).count false :=
    two_mem (cells a b v) (fun p=>decide (M.src p=u)) false mi mj diff
      (by simp [ei,Ne.symm ne]) (by simp [ej,Ne.symm ne])
  have ad:=flags_ok M u
  rw [ownu] at ad
  refine ⟨u,ownu,List.mem_filter.mpr ⟨?_,by simp [ad,cnt]⟩⟩
  have mem:=is_pattern (flags M v u)
  simpa [flags,(metadata v a b).2.2] using mem

theorem usable_mask (a b:R) (s t:List Bool) (H:done a b=true)
    (hs:s∈options (tab 2 a b)) (ht:t∈options (tab 8 a b)) :
    ∃m:ℕ,∀r:S,∃j k:J,exColor a b s t m (r,j)≠exColor a b s t m (r,k) := by
  have obs : masks.any (works a b s t)=true :=
    List.all_eq_true.mp (List.all_eq_true.mp H s hs) t ht
  obtain ⟨m,_,ok⟩:=List.any_eq_true.mp obs
  exact ⟨m,rowPass_sound (fun r j=>exColor a b s t m (r,j)) ok⟩

set_option maxHeartbeats 2000000 in
theorem except {n} {a b:R} (M:Model n a b) (H:done a b=true)
    (two:1<(fiber M 2).card) (eight:1<(fiber M 8).card) : False := by
  obtain ⟨u,hu,mu⟩:=splitting M 2 two
  obtain ⟨v,hv,mv⟩:=splitting M 8 eight
  obtain ⟨m,wc⟩:=usable_mask a b (flags M 2 u) (flags M 8 v) H mu mv
  let color (z:Fin n) := m.testBit (if M.own z=2 ∧ z=u then 15 else if M.own z=8 ∧ z=v then 16 else (M.own z).val)
  have val (p:Pt) : exColor a b (flags M 2 u) (flags M 8 v) m p=signed (color (M.src p)) (atPort a b p) := by
    by_cases h:owner (atPort a b p)=2
    · have neg:owner (atPort a b p)≠8:=by rw [h];decide
      simp [exColor,choice,color,M.maps,h,neg,read_mask M u 2 p h]
    · by_cases h':owner (atPort a b p)=8
      · simp [exColor,choice,color,M.maps,h,h',read_mask M v 8 p h']
      · simp [exColor,choice,color,M.maps,h,h']
  apply M.bad
  refine ⟨color,?_⟩
  intro r
  obtain ⟨j,k,diff⟩:=wc r
  exact ⟨j,k,by simpa only [val] using diff⟩

theorem impossible_model {n} {a b:R} (M:Model n a b)
    (cover:(n=18 ∧ a=0 ∧ b=8) ∨ (n=19 ∧ a=0) ∨ n=20) : False := by
  have all : n≤(fares a b).sum := by
    rw [←sum_fiber M]
    rw [fares,List.sum_ofFn]
    exact
      (Finset.sum_le_sum (s:=Finset.univ) (fun v _=>budget M v))
  have clamped (u:V) (sparse:(fiber M u).card≤1) : n≤(faresExcept a b u).sum := by
    rw [←sum_fiber M]
    have le (v:V) : (fiber M v).card≤(if v=u then 1 else cap v a b) := by
      by_cases e:v=u
      · simpa [e] using sparse
      · simpa [e] using budget M v
    rw [faresExcept,List.sum_ofFn]
    exact
      (Finset.sum_le_sum (s:=Finset.univ) (fun v _=>le v))
  rcases cover with ⟨sz,ha,hb⟩|⟨sz,ha⟩|sz
  · subst a;subst b;have := totals.1;omega
  · subst a;have := totals.2.1 b;omega
  rcases totals.2.2 a b with lo|⟨shape,l2,l8⟩
  · omega
  have two : 1<(fiber M 2).card := by by_contra! small;have:=clamped 2 small;omega
  have eight : 1<(fiber M 8).card := by by_contra! small;have:=clamped 8 small;omega
  apply except M _ two eight
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exc_ok.1
  · exact exc_ok.2

end PEqualNP.Outside.L_lib_25852_aux
namespace PEqualNP.Outside.L_lib_25852_aux

theorem layout {n:ℕ} (d:Fin n→R) (onto:Function.Surjective d) (lim:n≤20) :
    ∃a b:R,∃sel:S→Fin n,Function.Surjective sel ∧
    (∀s,d (sel s)=parent a b s) ∧ ((n=18 ∧ a=0 ∧ b=8) ∨ (n=19 ∧ a=0) ∨ n=20) := by
  classical
  choose seed back using onto
  have inj : Function.Injective seed := fun x y h=>by simpa only [back] using congrArg d h
  let used:=Finset.univ.image seed
  let rest:=Finset.univ \ used
  have cnt : rest.toList.length+18=n := by
    have sz : used.card=18:=by simp [used,Finset.card_image_of_injective _ inj,R]
    have sub := Finset.card_le_card (Finset.subset_univ used)
    simp only [Finset.card_univ,Fintype.card_fin] at sub
    simp only [rest,Finset.length_toList,Finset.card_sdiff_of_subset (Finset.subset_univ used),
      Finset.card_univ,Fintype.card_fin,sz]
    omega
  have either (i:Fin n) : (∃r,seed r=i) ∨ i∈rest.toList := by
    by_cases h:i∈used
    · obtain ⟨r,_,eq⟩:=Finset.mem_image.mp h
      exact Or.inl ⟨r,eq⟩
    · exact Or.inr (by simpa [rest,h])
  have build (x y:Fin n) (all : ∀i:Fin n,(∃r,seed r=i) ∨ i=x ∨ i=y) :
      ∃sel:S→Fin n,Function.Surjective sel ∧ ∀s,d (sel s)=parent (d x) (d y) s := by
    let sel (s:S) := if h:s.val<18 then seed ⟨s.val,h⟩ else if s.val=18 then x else y
    refine ⟨sel,?_,?_⟩
    · intro i
      rcases all i with ⟨r,rfl⟩|rfl|rfl
      · refine ⟨⟨r.val,by have:=r.isLt;omega⟩,?_⟩
        simp [sel,r.isLt]
      · exact ⟨18,by simp [sel]⟩
      · exact ⟨19,by simp [sel]⟩
    · intro s
      by_cases h:s.val<18
      · simp [sel,parent,h,back]
      · by_cases j:s.val=18 <;> simp [sel,parent,h,j]
  cases eq:rest.toList with
  | nil=>
    obtain ⟨s,sur,h⟩:=build (seed 0) (seed 8) (fun i=>by
      have h:=either i
      rcases h with h|h
      · exact Or.inl h
      · simp [eq] at h)
    refine ⟨0,8,s,sur,by simpa [back] using h,Or.inl ⟨?_,rfl,rfl⟩⟩
    simpa [eq] using cnt.symm
  | cons x l=>
    cases el:l with
    | nil=>
      obtain ⟨s,sur,h⟩:=build (seed 0) x (fun i=>by
        rcases either i with v|v
        · exact Or.inl v
        · exact Or.inr (Or.inr (by simpa [eq,el] using v)))
      refine ⟨0,d x,s,sur,by simpa [back] using h,Or.inr (Or.inl ⟨?_,rfl⟩)⟩
      simpa [eq,el] using cnt.symm
    | cons y more=>
      have empty : more=[]:=by
        have len:=cnt
        simp [eq,el] at len
        apply List.length_eq_zero_iff.mp
        omega
      obtain ⟨s,sur,h⟩:=build x y (fun i=>by
        rcases either i with v|v
        · exact Or.inl v
        · exact Or.inr (by simpa [eq,el,empty] using v))
      exact ⟨d x,d y,s,sur,h,Or.inr (Or.inr (by simpa [eq,el,empty] using cnt.symm))⟩

theorem signing (b:Bool) (q:Q) : signed (b != (lit q % 2==1)) q=b := by
  unfold signed
  cases b <;> cases (lit q % 2==1) <;> rfl

theorem actual_twice {n:ℕ} (d:Fin n→R) (src:Fin n×J→Fin n) (sur:Function.Surjective src)
    (neg:¬∃A:Fin n→Bool,∀r:Fin n,∃p q:J,
      signed (A (src (r,p))) (d r,p) ≠ signed (A (src (r,q))) (d r,q))
    (del:∀c:Fin n,∃A:Fin n→Bool,∀r:Fin n,r≠c→∃p q:J,
      signed (A (src (r,p))) (d r,p) ≠ signed (A (src (r,q))) (d r,q)) :
    ∀u,∃i j:Fin n×J,i≠j ∧ src i=u ∧ src j=u := by
  classical
  intro u
  obtain ⟨⟨r,p⟩,atp⟩:=sur u
  by_contra no
  have single (i:Fin n×J) (diff:i≠(r,p)) : src i≠u := fun eq=>no ⟨i,(r,p),diff,eq,atp⟩
  let q:J:=if p=0 then 1 else 0
  have qp:q≠p := by
    by_cases e:p=0
    · simp [q,e]
    · simpa only [q,if_neg e] using Ne.symm e
  have other:src (r,q)≠u:=single (r,q) (by intro e;exact qp (congrArg Prod.snd e))
  obtain ⟨A,good⟩:=del r
  let old:=signed (A (src (r,q))) (d r,q)
  let B (w:Fin n):=if w=u then ((!old)!=(lit (d r,p) % 2==1)) else A w
  apply neg
  refine ⟨B,?_⟩
  intro c
  by_cases cr:c=r
  · subst c
    refine ⟨p,q,?_⟩
    simp only [B,atp,if_pos rfl,if_neg other,signing]
    change (!old)≠old
    cases old <;> decide
  · obtain ⟨i,j,ne⟩:=good c cr
    have ni:=single (c,i) (by intro e;exact cr (congrArg Prod.fst e))
    have nj:=single (c,j) (by intro e;exact cr (congrArg Prod.fst e))
    exact ⟨i,j,by simpa only [B,if_neg ni,if_neg nj] using ne⟩

theorem liftModel {n:ℕ} (d:Fin n→R) (onto:Function.Surjective d) (lim:n≤20)
    (src:Fin n×J→Fin n) (own:Fin n→V) (maps:∀i:Fin n×J,own (src i)=owner (d i.1,i.2))
    (sur:Function.Surjective src)
    (neg:¬∃A:Fin n→Bool,∀r:Fin n,∃p q:J,
      signed (A (src (r,p))) (d r,p) ≠ signed (A (src (r,q))) (d r,q))
    (del:∀c:Fin n,∃A:Fin n→Bool,∀r:Fin n,r≠c→∃p q:J,
      signed (A (src (r,p))) (d r,p) ≠ signed (A (src (r,q))) (d r,q)) : False := by
  obtain ⟨a,b,sel,all,par,cover⟩:=layout d onto lim
  apply impossible_model (a:=a) (b:=b) (n:=n) _ cover
  refine {src:=fun i=>src (sel i.1,i.2),own:=own,maps:=?_,twice:=?_,bad:=?_}
  · intro i
    simpa [atPort,par] using maps (sel i.1,i.2)
  · intro u
    obtain ⟨⟨i,j⟩,⟨k,l⟩,diff,first,second⟩:=actual_twice d src sur neg del u
    obtain ⟨x,hx⟩:=all i
    obtain ⟨y,hy⟩:=all k
    refine ⟨(x,j),(y,l),?_,by simpa [hx] using first,by simpa [hy] using second⟩
    intro eq
    apply diff
    simpa [hx,hy] using congrArg (fun p:Pt=>(sel p.1,p.2)) eq
  · rintro ⟨A,yes⟩
    apply neg
    refine ⟨A,?_⟩
    intro r
    obtain ⟨s,hr⟩:=all r
    obtain ⟨j,k,h⟩:=yes s
    refine ⟨j,k,?_⟩
    simpa only [atPort,←par,hr] using h

end PEqualNP.Outside.L_lib_25852_aux
namespace PEqualNP.Outside.L_lib_25852_aux

def delMasks : List ℕ := [27938, 9520, 9240, 1112, 26918, 27014, 5848, 9528, 9272, 1592, 25752, 11552, 1080, 11556, 9368, 8660, 7736, 24724]
set_option maxRecDepth 10000 in
theorem deletions : ∀r c:R,c≠r→∃p q:J,
    signed ((delMasks.getD r.val 0).testBit (owner (c,p)).val) (c,p) ≠
    signed ((delMasks.getD r.val 0).testBit (owner (c,q)).val) (c,q) := by decide +kernel

def img (f : ℕ→ℕ) (l : ℕ) := 2*(f (l/2)/2)+(f (l/2) % 2+l % 2) % 2
def twist (f : ℕ→ℕ) (A : ℕ→Bool) (u : ℕ) := A u != (f u % 2==1)
def NAE (L : List ℕ) (A : ℕ→Bool) : Prop :=
  ∃p : ℕ,p<L.length ∧ ∃q : ℕ,q<L.length ∧
    (A (L.getD p 0/2) != (L.getD p 0 % 2==1)) ≠
    (A (L.getD q 0/2) != (L.getD q 0 % 2==1))
theorem untwist (f : ℕ→ℕ) (A : ℕ→Bool) (l : ℕ) :
    (twist f A (l/2) != (l % 2==1)) = (A (l/2) != (img f l % 2==1)) := by
  have rem : img f l % 2=(f (l/2) % 2+l % 2) % 2 := by unfold img;omega
  have ha : f (l/2) % 2=0 ∨ f (l/2) % 2=1 := by omega
  have hb : l % 2=0 ∨ l % 2=1 := by omega
  rw [rem]
  unfold twist
  rcases ha with a|a <;> rcases hb with b|b <;> rw [a,b] <;> cases A (l/2) <;> decide

theorem twiceTwist (f:ℕ→ℕ) (A:ℕ→Bool) (u:ℕ) : twist f (twist f A) u=A u := by
  unfold twist;cases A u <;> cases (f u % 2==1) <;> rfl

theorem impossible (C : List (List ℕ)) (f : ℕ→ℕ) (cap : C.length≤20)
    (bounds : ∀c : ℕ,c<C.length → ∀p : ℕ,p<(C.getD c []).length → (C.getD c []).getD p 0/2<C.length)
    (occurs : ∀v : ℕ,v<C.length → ∃ c : ℕ,c<C.length ∧ ∃p : ℕ,p<(C.getD c []).length ∧
      (C.getD c []).getD p 0/2=v)
    (bad : ¬∃A : ℕ→Bool,∀c : ℕ,c<C.length → NAE (C.getD c []) A)
    (minimal : ∀c:ℕ,c<C.length→∃A:ℕ→Bool,∀r:ℕ,r<C.length → r≠c → NAE (C.getD r []) A)
    (onto : ∀c : ℕ,c<C.length → ∃d : ℕ,d<board.length ∧ (C.getD c []).map (img f)=board.getD d []) : False := by
  classical
  have has (c : Fin C.length) : ∃r : R,(C.getD c.val []).map (img f)=board.getD r.val [] := by
    obtain ⟨r,hr,e⟩:=onto c.val c.isLt
    exact ⟨⟨r,hr⟩,e⟩
  choose d mapped using has
  have width (c : Fin C.length) : (C.getD c.val []).length=3 := by
    have he:=congrArg List.length (mapped c)
    simpa only [List.length_map,widths] using he
  let raw (c : Fin C.length) (p : J) := (C.getD c.val []).getD p.val 0
  have commute (L : List ℕ) (i : ℕ) (hi : i<L.length) :
      img f (L.getD i 0)=(L.map (img f)).getD i 0 := by
    have atidx : L[i]?=some L[i] := List.getElem?_eq_getElem hi
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,atidx,Option.map_some,Option.getD_some]
  have img_at (c : Fin C.length) (p : J) : img f (raw c p)=lit (d c,p) := by
    have hp : p.val<(C.getD c.val []).length:=by rw [width];exact p.isLt
    change img f ((C.getD c.val []).getD p.val 0)=(board.getD (d c).val []).getD p.val 0
    rw [←mapped c]
    exact commute _ _ hp
  let own (u:Fin C.length) : V := ⟨(f u.val/2) % 15,Nat.mod_lt _ (by decide)⟩
  let src (i : Fin C.length×J) : Fin C.length := ⟨raw i.1 i.2/2,bounds _ i.1.isLt _ (by rw [width];exact i.2.isLt)⟩
  have maps (i:Fin C.length×J) : own (src i)=owner (d i.1,i.2) := by
    have sig:=img_at i.1 i.2
    unfold img at sig
    have eq : f (raw i.1 i.2/2)/2=lit (d i.1,i.2)/2 := by omega
    exact Fin.ext (congrArg (· % 15) eq)
  have srcSurj : Function.Surjective src := by
    intro u
    obtain ⟨r,hr,j,hj,m⟩:=occurs u.val u.isLt
    have ln : (C.getD r []).length=3:=width ⟨r,hr⟩
    exact ⟨(⟨r,hr⟩,⟨j,by omega⟩),Fin.ext m⟩
  have signed_at (B:ℕ→Bool) (c:Fin C.length) (p:J) :
      signed (twist f B (src (c,p)).val) (d c,p)=(B (raw c p/2) != (raw c p % 2==1)) := by
    have eq:=untwist f (twist f B) (raw c p)
    rw [twiceTwist,img_at] at eq
    exact eq.symm
  have conv (B:ℕ→Bool) (c:Fin C.length) :
      NAE (C.getD c.val []) B ↔ ∃p q:J,signed (twist f B (src (c,p)).val) (d c,p) ≠
        signed (twist f B (src (c,q)).val) (d c,q) := by
    constructor
    · rintro ⟨i,hi,j,hj,h⟩
      rw [width c] at hi hj
      exact ⟨⟨i,hi⟩,⟨j,hj⟩,by rw [signed_at,signed_at];exact h⟩
    · rintro ⟨p,q,h⟩
      rw [signed_at,signed_at] at h
      exact ⟨p.val,by rw [width];exact p.isLt,q.val,by rw [width];exact q.isLt,h⟩
  have neg : ¬∃A:Fin C.length→Bool,∀r:Fin C.length,∃p q:J,
      signed (A (src (r,p))) (d r,p)≠signed (A (src (r,q))) (d r,q) := by
    rintro ⟨A,h⟩
    let old (u:ℕ) := if hu:u<C.length then A ⟨u,hu⟩ else false
    apply bad
    refine ⟨twist f old,?_⟩
    intro i hi
    let c:Fin C.length:=⟨i,hi⟩
    apply (conv _ c).mpr
    obtain ⟨p,q,h⟩:=h c
    exact ⟨p,q,by simpa only [twiceTwist,old,dif_pos (src (c,p)).isLt,dif_pos (src (c,q)).isLt] using h⟩
  have del (c:Fin C.length) : ∃A:Fin C.length→Bool,∀r:Fin C.length,r≠c→∃p q:J,
      signed (A (src (r,p))) (d r,p)≠signed (A (src (r,q))) (d r,q) := by
    obtain ⟨B,h⟩:=minimal c.val c.isLt
    refine ⟨fun u=>twist f B u.val,?_⟩
    intro r ne
    exact (conv B r).mp (h r.val r.isLt (fun e=>ne (Fin.ext e)))
  have surj : Function.Surjective d := by
    intro r
    by_contra no
    apply neg
    refine ⟨fun u=>(delMasks.getD r.val 0).testBit (own u).val,?_⟩
    intro c
    obtain ⟨p,q,h⟩:=deletions r (d c) (fun eq=>no ⟨c,eq⟩)
    exact ⟨p,q,by simpa only [maps] using h⟩
  exact liftModel d surj cap src own maps srcSurj neg del

theorem exact_refutation : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [5, 7, 8], [11, 13, 15], [16, 13, 18], [21, 1, 15], [23, 24, 15], [0, 19, 10], [16, 8, 6], [26, 10, 17], [28, 19, 24], [28, 8, 20], [3, 9, 5], [13, 27, 19], [4, 20, 16], [29, 14, 13], [21, 29, 19], [18, 8, 22], [2, 29, 5]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 20) := by
  intro h
  obtain ⟨C,f,hf,sz⟩:=h board rfl
  exact impossible C f sz hf.1.1 hf.1.2 hf.2.1 hf.2.2.1 hf.2.2.2

end PEqualNP.Outside.L_lib_25852_aux
