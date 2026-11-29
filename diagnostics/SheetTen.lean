import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9246.NineBoard
abbrev P := Fin 5
abbrev H := Fin 4
abbrev V := P × H
abbrev X := P → H
def bit (x : X) (r : V) : Bool := decide (x r.1 = r.2)
def onto (x : X) : Bool := (List.finRange 4).all fun h => (List.finRange 5).any fun p => x p == h
def U : Finset X := Finset.univ.filter (fun x => onto x)
def twin (x : X) (r : V) : Bool := (List.finRange 5).any (fun q => decide (q≠r.1) && bit x (q,r.2))
def imm (r : V) := U.filter (fun x => bit x r && twin x r)
def caught : List V → X → Bool
  | [], _ => false
  | r::rs, x => bit x r && (twin x r || caught rs x)
def S (ch : List V) := U.filter (fun x => caught ch x = true)
def canonical : List V := [(0,0),(1,1),(2,2),(3,3)]
def outside : X := ![0,1,3,3,2]
end PEqualNP.Outside.L_meta_9246.NineBoard
namespace PEqualNP.Outside.L_meta_9246.SheetTen
open NineBoard
def liveCol (x : X) (h : H) : Bool :=
  (List.finRange 5).any (fun p => bit x (p,h) && twin x (p,h))
def key (x : X) : H := if liveCol x 0 then 0 else if liveCol x 1 then 1 else if liveCol x 2 then 2 else 3
def sector (h : H) (s : Finset P) : Finset X :=
  U.filter (fun x => key x=h ∧ ∀p∈s,bit x (p,h)=false)
def col (used : Finset V) (h : H) : Finset P := Finset.univ.filter (fun p => (p,h)∈used)
def heads (used : Finset V) : Finset X := used.biUnion imm
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
theorem key0 : ∀ (p:P) (x:X), x∈imm (p,0) → key x=0 := by decide +kernel
theorem tab0 : ∀s:Finset P,(sector 0 s).card=6*Nat.choose (5-s.card) 2 := by decide +kernel
theorem key1 : ∀ (p:P) (x:X), x∈imm (p,1) → key x=1 := by decide +kernel
theorem tab1 : ∀s:Finset P,(sector 1 s).card=6*Nat.choose (5-s.card) 2 := by decide +kernel
theorem key2 : ∀ (p:P) (x:X), x∈imm (p,2) → key x=2 := by decide +kernel
theorem tab2 : ∀s:Finset P,(sector 2 s).card=6*Nat.choose (5-s.card) 2 := by decide +kernel
theorem key3 : ∀ (p:P) (x:X), x∈imm (p,3) → key x=3 := by decide +kernel
theorem tab3 : ∀s:Finset P,(sector 3 s).card=6*Nat.choose (5-s.card) 2 := by decide +kernel

theorem keq (v:V) (x:X) (mm:x∈imm v) : key x=v.2 := by
  obtain ⟨p,h⟩ := v
  fin_cases h
  · exact key0 p x mm
  · exact key1 p x mm
  · exact key2 p x mm
  · exact key3 p x mm
theorem count (h:H) (s:Finset P) : (sector h s).card=6*Nat.choose (5-s.card) 2 := by
  fin_cases h
  · exact tab0 s
  · exact tab1 s
  · exact tab2 s
  · exact tab3 s
theorem far (hs : Finset H) (used : Finset V) :
    ∑ h∈hs, (sector h (col used h)).card ≤ (U \ heads used).card := by
  classical
  let f := fun h : H => sector h (col used h)
  have dis : ∀ a b, a≠b → Disjoint (f a) (f b) := by
    intro a b ne
    apply Finset.disjoint_left.mpr
    intro x ax bx
    exact ne ((Finset.mem_filter.mp ax).2.1.symm.trans (Finset.mem_filter.mp bx).2.1)
  have sumUnion : ∀ t : Finset H,(t.biUnion f).card=∑h∈t,(f h).card := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a ts na ih =>
      have dj : Disjoint (f a) (ts.biUnion f) := by
        apply Finset.disjoint_left.mpr
        intro x ax tx
        obtain ⟨b,bh,bx⟩ := Finset.mem_biUnion.mp tx
        exact (Finset.disjoint_left.mp (dis a b (fun e => na (e.symm ▸ bh)))) ax bx
      rw [Finset.biUnion_insert,Finset.card_union_of_disjoint dj,ih,Finset.sum_insert na]
  rw [←show (hs.biUnion f).card=∑h∈hs,(sector h (col used h)).card from sumUnion hs]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨h,_,xm⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨xu,eq,avoid⟩ := Finset.mem_filter.mp xm
  refine Finset.mem_sdiff.mpr ⟨xu,?_⟩
  intro inside
  obtain ⟨v,mem,vx⟩ := Finset.mem_biUnion.mp inside
  obtain ⟨p,g⟩ := v
  have e : key x=g := keq (p,g) x vx
  have gh : g=h := e.symm.trans eq
  subst g
  have yes : bit x (p,h)=true := ((show bit x (p,h)=true ∧ twin x (p,h)=true by simpa only [Bool.and_eq_true] using (Finset.mem_filter.mp vx).2)).1
  have no := avoid p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩)
  simp [yes] at no
end PEqualNP.Outside.L_meta_9246.SheetTen
