import PEqualNP.Defs
namespace CrossTriple9737
abbrev Term := Nat × Nat
def lit (p : Term) (x : Nat → Bool) : Prop := x p.1 = true ∧ x p.2 = true
def fire (E : List Term) (x : Nat → Bool) : Prop := ∃ p ∈ E, lit p x
def pins (a b c : Term) : List Nat := [a.1,a.2,b.1,b.2,c.1,c.2]
def check (E A B C : List Term) : Bool :=
  A.all fun a => B.all fun b => C.all fun c =>
    E.any fun p => decide (p.1 ∈ pins a b c ∧ p.2 ∈ pins a b c)

theorem compiled (E A B C : List Term) (h : check E A B C = true) (x : Nat → Bool) :
    ((fire E x ∨ fire A x) ∧ (fire E x ∨ fire B x) ∧ (fire E x ∨ fire C x)) ↔ fire E x := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    rcases h1 with e|⟨a,ha,aa,ab⟩
    · exact e
    rcases h2 with e|⟨b,hb,ba,bb⟩
    · exact e
    rcases h3 with e|⟨c,hc,ca,cb⟩
    · exact e
    obtain ⟨d,hd,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb) c hc)
    have vals (v : Nat) (mem : v ∈ pins a b c) : x v = true := by
      simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with h|h|h|h|h|h
      · rw [h]; exact aa
      · rw [h]; exact ab
      · rw [h]; exact ba
      · rw [h]; exact bb
      · rw [h]; exact ca
      · rw [h]; exact cb
    have hd' : d.1 ∈ pins a b c ∧ d.2 ∈ pins a b c := of_decide_eq_true yes
    exact ⟨d,hd,vals _ hd'.1,vals _ hd'.2⟩
  · intro h
    exact ⟨Or.inl h,Or.inl h,Or.inl h⟩

def edge : List Term := [(0,16),(0,22),(0,24),(1,13),(1,17),(1,23),(2,13),(2,14),(2,18),(2,24),(3,14),(3,15),(3,19),(4,13),(4,15),(4,16),(4,20),(5,14),(5,16),(5,17),(5,21),(6,15),(6,17),(6,18),(6,22),(7,16),(7,18),(7,19),(7,23),(8,17),(8,19),(8,20),(8,24),(9,18),(9,20),(9,21),(10,13),(10,19),(10,21),(10,22),(11,14),(11,20),(11,22),(11,23),(12,15),(12,21),(12,23),(12,24)]
def perm (p : Term) (v : Nat) : Nat :=
  if v = p.1 then p.2 else if v = p.2 then p.1 else v
def image (p e : Term) : Term :=
  if p.1 = p.2 then
    if e.1 = p.1 then (e.2,e.2) else if e.2 = p.1 then (e.1,e.1) else e
  else (perm p e.1,perm p e.2)
def dirt (p : Term) : List Term := (edge.map (image p)).filter fun e =>
  decide (e ∉ edge ∧ (e.2,e.1) ∉ edge)
def price (t : Term × Term × Term) : Bool :=
  check edge (dirt t.1) (dirt t.2.1) (dirt t.2.2)
def box1 : List Term := [(1,16),(1,22),(1,24),(0,13),(0,17),(0,23)]
theorem eq1 : dirt (0,1) = box1 := by decide +kernel
def box7 : List Term := [(13,16),(13,22),(13,24),(1,0),(2,0),(4,0),(10,0)]
theorem eq7 : dirt (0,13) = box7 := by decide +kernel
def box22 : List Term := [(13,17),(13,23),(2,1),(4,1),(10,1)]
theorem eq22 : dirt (1,13) = box22 := by decide +kernel
theorem case0 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,1)) x) ∧ (fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (1,13)) x)) ↔ fire edge x := by
  rw [eq1, eq7, eq22]
  exact compiled edge box1 box7 box22 (by decide +kernel) x
end CrossTriple9737
