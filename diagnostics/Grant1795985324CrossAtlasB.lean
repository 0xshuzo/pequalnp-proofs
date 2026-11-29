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
def box0 : List Term := [(16,16),(22,22),(24,24)]
theorem eq0 : dirt (0,0) = box0 := by decide +kernel
def box1 : List Term := [(1,16),(1,22),(1,24),(0,13),(0,17),(0,23)]
theorem eq1 : dirt (0,1) = box1 := by decide +kernel
def box2 : List Term := [(2,16),(2,22),(0,13),(0,14),(0,18)]
theorem eq2 : dirt (0,2) = box2 := by decide +kernel
def box3 : List Term := [(4,22),(4,24),(0,13),(0,15),(0,20)]
theorem eq3 : dirt (0,4) = box3 := by decide +kernel
def box4 : List Term := [(6,16),(6,24),(0,15),(0,17),(0,18)]
theorem eq4 : dirt (0,6) = box4 := by decide +kernel
def box5 : List Term := [(7,22),(7,24),(0,18),(0,19),(0,23)]
theorem eq5 : dirt (0,7) = box5 := by decide +kernel
def box6 : List Term := [(8,16),(8,22),(0,17),(0,19),(0,20)]
theorem eq6 : dirt (0,8) = box6 := by decide +kernel
def box7 : List Term := [(13,16),(13,22),(13,24),(1,0),(2,0),(4,0),(10,0)]
theorem eq7 : dirt (0,13) = box7 := by decide +kernel
def box8 : List Term := [(14,16),(14,22),(14,24),(2,0),(3,0),(5,0),(11,0)]
theorem eq8 : dirt (0,14) = box8 := by decide +kernel
def box9 : List Term := [(15,16),(15,22),(15,24),(3,0),(4,0),(6,0),(12,0)]
theorem eq9 : dirt (0,15) = box9 := by decide +kernel
def box10 : List Term := [(16,22),(16,24),(4,0),(5,0),(7,0)]
theorem eq10 : dirt (0,16) = box10 := by decide +kernel
def box11 : List Term := [(17,16),(17,22),(17,24),(1,0),(5,0),(6,0),(8,0)]
theorem eq11 : dirt (0,17) = box11 := by decide +kernel
def box12 : List Term := [(22,16),(22,24),(6,0),(10,0),(11,0)]
theorem eq12 : dirt (0,22) = box12 := by decide +kernel
def box13 : List Term := [(24,16),(24,22),(2,0),(8,0),(12,0)]
theorem eq13 : dirt (0,24) = box13 := by decide +kernel
def box14 : List Term := [(13,13),(17,17),(23,23)]
theorem eq14 : dirt (1,1) = box14 := by decide +kernel
def box15 : List Term := [(2,17),(2,23),(1,14),(1,18),(1,24)]
theorem eq15 : dirt (1,2) = box15 := by decide +kernel
def box16 : List Term := [(3,13),(3,17),(3,23),(1,14),(1,15),(1,19)]
theorem eq16 : dirt (1,3) = box16 := by decide +kernel
def box17 : List Term := [(4,17),(4,23),(1,15),(1,16),(1,20)]
theorem eq17 : dirt (1,4) = box17 := by decide +kernel
def box18 : List Term := [(5,13),(5,23),(1,14),(1,16),(1,21)]
theorem eq18 : dirt (1,5) = box18 := by decide +kernel
def box19 : List Term := [(6,13),(6,23),(1,15),(1,18),(1,22)]
theorem eq19 : dirt (1,6) = box19 := by decide +kernel
def box20 : List Term := [(7,13),(7,17),(1,16),(1,18),(1,19)]
theorem eq20 : dirt (1,7) = box20 := by decide +kernel
def box21 : List Term := [(11,13),(11,17),(1,14),(1,20),(1,22)]
theorem eq21 : dirt (1,11) = box21 := by decide +kernel
def box22 : List Term := [(13,17),(13,23),(2,1),(4,1),(10,1)]
theorem eq22 : dirt (1,13) = box22 := by decide +kernel
def box23 : List Term := [(14,13),(14,17),(14,23),(2,1),(3,1),(5,1),(11,1)]
theorem eq23 : dirt (1,14) = box23 := by decide +kernel
def box24 : List Term := [(15,13),(15,17),(15,23),(3,1),(4,1),(6,1),(12,1)]
theorem eq24 : dirt (1,15) = box24 := by decide +kernel
def box25 : List Term := [(0,1),(16,13),(16,17),(16,23),(4,1),(5,1),(7,1)]
theorem eq25 : dirt (1,16) = box25 := by decide +kernel
def box26 : List Term := [(17,13),(17,23),(5,1),(6,1),(8,1)]
theorem eq26 : dirt (1,17) = box26 := by decide +kernel
def box27 : List Term := [(18,13),(18,17),(18,23),(2,1),(6,1),(7,1),(9,1)]
theorem eq27 : dirt (1,18) = box27 := by decide +kernel
def box28 : List Term := [(23,13),(23,17),(7,1),(11,1),(12,1)]
theorem eq28 : dirt (1,23) = box28 := by decide +kernel
def box29 : List Term := [(13,13),(14,14),(18,18),(24,24)]
theorem eq29 : dirt (2,2) = box29 := by decide +kernel
def box30 : List Term := [(3,13),(3,18),(3,24),(2,15),(2,19)]
theorem eq30 : dirt (2,3) = box30 := by decide +kernel
def box31 : List Term := [(4,14),(4,18),(4,24),(2,15),(2,16),(2,20)]
theorem eq31 : dirt (2,4) = box31 := by decide +kernel
def box32 : List Term := [(5,13),(5,18),(5,24),(2,16),(2,17),(2,21)]
theorem eq32 : dirt (2,5) = box32 := by decide +kernel
def box33 : List Term := [(6,13),(6,14),(6,24),(2,15),(2,17),(2,22)]
theorem eq33 : dirt (2,6) = box33 := by decide +kernel
def box34 : List Term := [(7,13),(7,14),(7,24),(2,16),(2,19),(2,23)]
theorem eq34 : dirt (2,7) = box34 := by decide +kernel
def box35 : List Term := [(8,13),(8,14),(8,18),(2,17),(2,19),(2,20)]
theorem eq35 : dirt (2,8) = box35 := by decide +kernel
def box36 : List Term := [(9,13),(9,14),(9,24),(2,20),(2,21)]
theorem eq36 : dirt (2,9) = box36 := by decide +kernel
def box37 : List Term := [(1,2),(13,14),(13,18),(13,24),(4,2),(10,2)]
theorem eq37 : dirt (2,13) = box37 := by decide +kernel
def box38 : List Term := [(14,13),(14,18),(14,24),(3,2),(5,2),(11,2)]
theorem eq38 : dirt (2,14) = box38 := by decide +kernel
def box39 : List Term := [(15,13),(15,14),(15,18),(15,24),(3,2),(4,2),(6,2),(12,2)]
theorem eq39 : dirt (2,15) = box39 := by decide +kernel
def box40 : List Term := [(0,2),(16,13),(16,14),(16,18),(16,24),(4,2),(5,2),(7,2)]
theorem eq40 : dirt (2,16) = box40 := by decide +kernel
def box41 : List Term := [(1,2),(17,13),(17,14),(17,18),(17,24),(5,2),(6,2),(8,2)]
theorem eq41 : dirt (2,17) = box41 := by decide +kernel
def box42 : List Term := [(18,13),(18,14),(18,24),(6,2),(7,2),(9,2)]
theorem eq42 : dirt (2,18) = box42 := by decide +kernel
def box43 : List Term := [(19,13),(19,14),(19,18),(19,24),(3,2),(7,2),(8,2),(10,2)]
theorem eq43 : dirt (2,19) = box43 := by decide +kernel
def box44 : List Term := [(21,13),(21,14),(21,18),(21,24),(5,2),(9,2),(10,2),(12,2)]
theorem eq44 : dirt (2,21) = box44 := by decide +kernel
def box45 : List Term := [(0,2),(22,13),(22,14),(22,18),(22,24),(6,2),(10,2),(11,2)]
theorem eq45 : dirt (2,22) = box45 := by decide +kernel
def box46 : List Term := [(0,2),(24,13),(24,14),(24,18),(8,2),(12,2)]
theorem eq46 : dirt (2,24) = box46 := by decide +kernel
def box47 : List Term := [(4,14),(4,19),(3,13),(3,16),(3,20)]
theorem eq47 : dirt (3,4) = box47 := by decide +kernel
def box48 : List Term := [(5,15),(5,19),(3,16),(3,17),(3,21)]
theorem eq48 : dirt (3,5) = box48 := by decide +kernel
def box49 : List Term := [(1,3),(2,3),(13,14),(13,15),(13,19),(4,3),(10,3)]
theorem eq49 : dirt (3,13) = box49 := by decide +kernel
def box50 : List Term := [(13,13),(15,15),(16,16),(20,20)]
theorem eq50 : dirt (4,4) = box50 := by decide +kernel
def box51 : List Term := [(5,13),(5,15),(5,20),(4,14),(4,17),(4,21)]
theorem eq51 : dirt (4,5) = box51 := by decide +kernel
def box52 : List Term := [(6,13),(6,16),(6,20),(4,17),(4,18),(4,22)]
theorem eq52 : dirt (4,6) = box52 := by decide +kernel
def box53 : List Term := [(7,13),(7,15),(7,20),(4,18),(4,19),(4,23)]
theorem eq53 : dirt (4,7) = box53 := by decide +kernel
def box54 : List Term := [(10,15),(10,16),(10,20),(4,19),(4,21),(4,22)]
theorem eq54 : dirt (4,10) = box54 := by decide +kernel
def box55 : List Term := [(1,4),(2,4),(13,15),(13,16),(13,20),(10,4)]
theorem eq55 : dirt (4,13) = box55 := by decide +kernel
def box56 : List Term := [(2,4),(3,4),(14,13),(14,15),(14,16),(14,20),(5,4),(11,4)]
theorem eq56 : dirt (4,14) = box56 := by decide +kernel
def box57 : List Term := [(3,4),(15,13),(15,16),(15,20),(6,4),(12,4)]
theorem eq57 : dirt (4,15) = box57 := by decide +kernel
def box58 : List Term := [(0,4),(16,13),(16,15),(16,20),(5,4),(7,4)]
theorem eq58 : dirt (4,16) = box58 := by decide +kernel
def box59 : List Term := [(1,4),(17,13),(17,15),(17,16),(17,20),(5,4),(6,4),(8,4)]
theorem eq59 : dirt (4,17) = box59 := by decide +kernel
def box60 : List Term := [(3,4),(19,13),(19,15),(19,16),(19,20),(7,4),(8,4),(10,4)]
theorem eq60 : dirt (4,19) = box60 := by decide +kernel
def box61 : List Term := [(21,13),(21,15),(21,16),(21,20),(5,4),(9,4),(10,4),(12,4)]
theorem eq61 : dirt (4,21) = box61 := by decide +kernel
def box62 : List Term := [(14,14),(16,16),(17,17),(21,21)]
theorem eq62 : dirt (5,5) = box62 := by decide +kernel
def box63 : List Term := [(6,14),(6,16),(6,21),(5,15),(5,18),(5,22)]
theorem eq63 : dirt (5,6) = box63 := by decide +kernel
def box64 : List Term := [(11,16),(11,17),(11,21),(5,20),(5,22),(5,23)]
theorem eq64 : dirt (5,11) = box64 := by decide +kernel
def box65 : List Term := [(1,5),(2,5),(4,5),(13,14),(13,16),(13,17),(13,21),(10,5)]
theorem eq65 : dirt (5,13) = box65 := by decide +kernel
def box66 : List Term := [(1,5),(23,14),(23,16),(23,17),(23,21),(7,5),(11,5),(12,5)]
theorem eq66 : dirt (5,23) = box66 := by decide +kernel
def box67 : List Term := [(7,15),(7,17),(7,22),(6,16),(6,19),(6,23)]
theorem eq67 : dirt (6,7) = box67 := by decide +kernel
def box68 : List Term := [(8,15),(8,18),(8,22),(6,19),(6,20),(6,24)]
theorem eq68 : dirt (6,8) = box68 := by decide +kernel
def box69 : List Term := [(1,6),(2,6),(4,6),(13,15),(13,17),(13,18),(13,22),(10,6)]
theorem eq69 : dirt (6,13) = box69 := by decide +kernel
def box70 : List Term := [(2,6),(3,6),(5,6),(14,15),(14,17),(14,18),(14,22),(11,6)]
theorem eq70 : dirt (6,14) = box70 := by decide +kernel
def box71 : List Term := [(11,16),(11,18),(11,19),(7,14),(7,20),(7,22)]
theorem eq71 : dirt (7,11) = box71 := by decide +kernel
def box72 : List Term := [(1,7),(2,7),(4,7),(13,16),(13,18),(13,19),(13,23),(10,7)]
theorem eq72 : dirt (7,13) = box72 := by decide +kernel
def box73 : List Term := [(1,7),(5,7),(6,7),(17,16),(17,18),(17,19),(17,23),(8,7)]
theorem eq73 : dirt (7,17) = box73 := by decide +kernel
def box74 : List Term := [(1,1),(2,2),(4,4),(10,10)]
theorem eq74 : dirt (13,13) = box74 := by decide +kernel
def box75 : List Term := [(1,14),(3,13),(4,14),(5,13),(10,14),(11,13)]
theorem eq75 : dirt (13,14) = box75 := by decide +kernel
def box76 : List Term := [(1,15),(2,15),(3,13),(6,13),(10,15),(12,13)]
theorem eq76 : dirt (13,15) = box76 := by decide +kernel
def box77 : List Term := [(0,13),(1,16),(2,16),(5,13),(7,13),(10,16)]
theorem eq77 : dirt (13,16) = box77 := by decide +kernel
def box78 : List Term := [(2,17),(4,17),(5,13),(6,13),(8,13),(10,17)]
theorem eq78 : dirt (13,17) = box78 := by decide +kernel
def box79 : List Term := [(2,23),(4,23),(7,13),(10,23),(11,13),(12,13)]
theorem eq79 : dirt (13,23) = box79 := by decide +kernel
def box80 : List Term := [(2,2),(3,3),(5,5),(11,11)]
theorem eq80 : dirt (14,14) = box80 := by decide +kernel
def box81 : List Term := [(2,15),(4,14),(5,15),(6,14),(11,15),(12,14)]
theorem eq81 : dirt (14,15) = box81 := by decide +kernel
def box82 : List Term := [(0,14),(2,16),(3,16),(4,14),(7,14),(11,16)]
theorem eq82 : dirt (14,16) = box82 := by decide +kernel
def box83 : List Term := [(1,14),(2,17),(3,17),(6,14),(8,14),(11,17)]
theorem eq83 : dirt (14,17) = box83 := by decide +kernel
def box84 : List Term := [(3,18),(5,18),(6,14),(7,14),(9,14),(11,18)]
theorem eq84 : dirt (14,18) = box84 := by decide +kernel
def box85 : List Term := [(3,3),(4,4),(6,6),(12,12)]
theorem eq85 : dirt (15,15) = box85 := by decide +kernel
def box86 : List Term := [(0,15),(3,16),(5,15),(6,16),(7,15),(12,16)]
theorem eq86 : dirt (15,16) = box86 := by decide +kernel
def box87 : List Term := [(4,19),(6,19),(7,15),(8,15),(10,15),(12,19)]
theorem eq87 : dirt (15,19) = box87 := by decide +kernel
def box88 : List Term := [(5,23),(6,23),(7,17),(8,23),(11,17),(12,17)]
theorem eq88 : dirt (17,23) = box88 := by decide +kernel
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
theorem case0 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,1)) x) ∧ (fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (1,13)) x)) ↔ fire edge x := by
  rw [eq1, eq7, eq22]
  exact compiled edge box1 box7 box22 (by decide +kernel) x
theorem case1 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,1)) x) ∧ (fire edge x ∨ fire (dirt (0,14)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x)) ↔ fire edge x := by
  rw [eq1, eq8, eq23]
  exact compiled edge box1 box8 box23 (by decide +kernel) x
theorem case2 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,1)) x) ∧ (fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (1,16)) x)) ↔ fire edge x := by
  rw [eq1, eq7, eq25]
  exact compiled edge box1 box7 box25 (by decide +kernel) x
theorem case3 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x)) ↔ fire edge x := by
  rw [eq2, eq7, eq37]
  exact compiled edge box2 box7 box37 (by decide +kernel) x
theorem case4 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x)) ↔ fire edge x := by
  rw [eq15, eq22, eq37]
  exact compiled edge box15 box22 box37 (by decide +kernel) x
theorem case5 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x)) ↔ fire edge x := by
  rw [eq15, eq23, eq37]
  exact compiled edge box15 box23 box37 (by decide +kernel) x
theorem case6 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,15)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x)) ↔ fire edge x := by
  rw [eq2, eq9, eq39]
  exact compiled edge box2 box9 box39 (by decide +kernel) x
theorem case7 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,6)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x)) ↔ fire edge x := by
  rw [eq2, eq4, eq40]
  exact compiled edge box2 box4 box40 (by decide +kernel) x
theorem case8 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x)) ↔ fire edge x := by
  rw [eq2, eq7, eq40]
  exact compiled edge box2 box7 box40 (by decide +kernel) x
theorem case9 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,16)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x)) ↔ fire edge x := by
  rw [eq2, eq10, eq40]
  exact compiled edge box2 box10 box40 (by decide +kernel) x
theorem case10 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,22)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x)) ↔ fire edge x := by
  rw [eq2, eq12, eq40]
  exact compiled edge box2 box12 box40 (by decide +kernel) x
theorem case11 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,24)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x)) ↔ fire edge x := by
  rw [eq2, eq13, eq40]
  exact compiled edge box2 box13 box40 (by decide +kernel) x
theorem case12 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (2,19)) x)) ↔ fire edge x := by
  rw [eq30, eq39, eq43]
  exact compiled edge box30 box39 box43 (by decide +kernel) x
theorem case13 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (2,22)) x) ∧ (fire edge x ∨ fire (dirt (4,5)) x)) ↔ fire edge x := by
  rw [eq2, eq45, eq51]
  exact compiled edge box2 box45 box51 (by decide +kernel) x
theorem case14 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (4,13)) x)) ↔ fire edge x := by
  rw [eq31, eq37, eq55]
  exact compiled edge box31 box37 box55 (by decide +kernel) x
theorem case15 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (4,13)) x)) ↔ fire edge x := by
  rw [eq31, eq39, eq55]
  exact compiled edge box31 box39 box55 (by decide +kernel) x
theorem case16 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (2,19)) x) ∧ (fire edge x ∨ fire (dirt (4,13)) x)) ↔ fire edge x := by
  rw [eq30, eq43, eq55]
  exact compiled edge box30 box43 box55 (by decide +kernel) x
theorem case17 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,14)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x)) ↔ fire edge x := by
  rw [eq31, eq38, eq56]
  exact compiled edge box31 box38 box56 (by decide +kernel) x
theorem case18 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x)) ↔ fire edge x := by
  rw [eq31, eq39, eq56]
  exact compiled edge box31 box39 box56 (by decide +kernel) x
theorem case19 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x)) ↔ fire edge x := by
  rw [eq31, eq40, eq56]
  exact compiled edge box31 box40 box56 (by decide +kernel) x
theorem case20 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (2,19)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x)) ↔ fire edge x := by
  rw [eq30, eq43, eq56]
  exact compiled edge box30 box43 box56 (by decide +kernel) x
theorem case21 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,9)) x) ∧ (fire edge x ∨ fire (dirt (2,21)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x)) ↔ fire edge x := by
  rw [eq36, eq44, eq56]
  exact compiled edge box36 box44 box56 (by decide +kernel) x
theorem case22 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (4,17)) x)) ↔ fire edge x := by
  rw [eq31, eq41, eq59]
  exact compiled edge box31 box41 box59 (by decide +kernel) x
theorem case23 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (2,19)) x) ∧ (fire edge x ∨ fire (dirt (4,19)) x)) ↔ fire edge x := by
  rw [eq30, eq43, eq60]
  exact compiled edge box30 box43 box60 (by decide +kernel) x
theorem case24 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,19)) x) ∧ (fire edge x ∨ fire (dirt (4,19)) x)) ↔ fire edge x := by
  rw [eq31, eq43, eq60]
  exact compiled edge box31 box43 box60 (by decide +kernel) x
theorem case25 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (0,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq7, eq8, eq75]
  exact compiled edge box7 box8 box75 (by decide +kernel) x
theorem case26 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq15, eq23, eq75]
  exact compiled edge box15 box23 box75 (by decide +kernel) x
theorem case27 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,3)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq16, eq23, eq75]
  exact compiled edge box16 box23 box75 (by decide +kernel) x
theorem case28 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,5)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq18, eq23, eq75]
  exact compiled edge box18 box23 box75 (by decide +kernel) x
theorem case29 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq22, eq23, eq75]
  exact compiled edge box22 box23 box75 (by decide +kernel) x
theorem case30 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq23, eq30, eq75]
  exact compiled edge box23 box30 box75 (by decide +kernel) x
theorem case31 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,15)) x) ∧ (fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq24, eq30, eq75]
  exact compiled edge box24 box30 box75 (by decide +kernel) x
theorem case32 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq23, eq32, eq75]
  exact compiled edge box23 box32 box75 (by decide +kernel) x
theorem case33 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,16)) x) ∧ (fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq25, eq32, eq75]
  exact compiled edge box25 box32 box75 (by decide +kernel) x
theorem case34 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,17)) x) ∧ (fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq26, eq32, eq75]
  exact compiled edge box26 box32 box75 (by decide +kernel) x
theorem case35 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq15, eq37, eq75]
  exact compiled edge box15 box37 box75 (by decide +kernel) x
theorem case36 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,4)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq17, eq37, eq75]
  exact compiled edge box17 box37 box75 (by decide +kernel) x
theorem case37 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq23, eq37, eq75]
  exact compiled edge box23 box37 box75 (by decide +kernel) x
theorem case38 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq31, eq37, eq75]
  exact compiled edge box31 box37 box75 (by decide +kernel) x
theorem case39 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (2,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq37, eq38, eq75]
  exact compiled edge box37 box38 box75 (by decide +kernel) x
theorem case40 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq30, eq39, eq75]
  exact compiled edge box30 box39 box75 (by decide +kernel) x
theorem case41 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq31, eq39, eq75]
  exact compiled edge box31 box39 box75 (by decide +kernel) x
theorem case42 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,6)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq33, eq39, eq75]
  exact compiled edge box33 box39 box75 (by decide +kernel) x
theorem case43 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq2, eq40, eq75]
  exact compiled edge box2 box40 box75 (by decide +kernel) x
theorem case44 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,4)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq3, eq40, eq75]
  exact compiled edge box3 box40 box75 (by decide +kernel) x
theorem case45 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,7)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq5, eq40, eq75]
  exact compiled edge box5 box40 box75 (by decide +kernel) x
theorem case46 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq31, eq40, eq75]
  exact compiled edge box31 box40 box75 (by decide +kernel) x
theorem case47 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,7)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq34, eq40, eq75]
  exact compiled edge box34 box40 box75 (by decide +kernel) x
theorem case48 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,5)) x) ∧ (fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq18, eq41, eq75]
  exact compiled edge box18 box41 box75 (by decide +kernel) x
theorem case49 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,6)) x) ∧ (fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq19, eq41, eq75]
  exact compiled edge box19 box41 box75 (by decide +kernel) x
theorem case50 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,6)) x) ∧ (fire edge x ∨ fire (dirt (2,18)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq33, eq42, eq75]
  exact compiled edge box33 box42 box75 (by decide +kernel) x
theorem case51 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,9)) x) ∧ (fire edge x ∨ fire (dirt (2,18)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq36, eq42, eq75]
  exact compiled edge box36 box42 box75 (by decide +kernel) x
theorem case52 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,8)) x) ∧ (fire edge x ∨ fire (dirt (2,24)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq6, eq46, eq75]
  exact compiled edge box6 box46 box75 (by decide +kernel) x
theorem case53 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (3,5)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq23, eq48, eq75]
  exact compiled edge box23 box48 box75 (by decide +kernel) x
theorem case54 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (3,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq23, eq49, eq75]
  exact compiled edge box23 box49 box75 (by decide +kernel) x
theorem case55 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (4,5)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq40, eq51, eq75]
  exact compiled edge box40 box51 box75 (by decide +kernel) x
theorem case56 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (4,6)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq39, eq52, eq75]
  exact compiled edge box39 box52 box75 (by decide +kernel) x
theorem case57 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (4,7)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq40, eq53, eq75]
  exact compiled edge box40 box53 box75 (by decide +kernel) x
theorem case58 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (4,10)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq37, eq54, eq75]
  exact compiled edge box37 box54 box75 (by decide +kernel) x
theorem case59 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (3,13)) x) ∧ (fire edge x ∨ fire (dirt (4,10)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq49, eq54, eq75]
  exact compiled edge box49 box54 box75 (by decide +kernel) x
theorem case60 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq30, eq56, eq75]
  exact compiled edge box30 box56 box75 (by decide +kernel) x
theorem case61 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq31, eq56, eq75]
  exact compiled edge box31 box56 box75 (by decide +kernel) x
theorem case62 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq32, eq56, eq75]
  exact compiled edge box32 box56 box75 (by decide +kernel) x
theorem case63 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq37, eq56, eq75]
  exact compiled edge box37 box56 box75 (by decide +kernel) x
theorem case64 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (3,4)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq47, eq56, eq75]
  exact compiled edge box47 box56 box75 (by decide +kernel) x
theorem case65 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (3,5)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq48, eq56, eq75]
  exact compiled edge box48 box56 box75 (by decide +kernel) x
theorem case66 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (3,13)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq49, eq56, eq75]
  exact compiled edge box49 box56 box75 (by decide +kernel) x
theorem case67 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (4,5)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq51, eq56, eq75]
  exact compiled edge box51 box56 box75 (by decide +kernel) x
theorem case68 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (4,13)) x) ∧ (fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq55, eq56, eq75]
  exact compiled edge box55 box56 box75 (by decide +kernel) x
theorem case69 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (4,15)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq30, eq57, eq75]
  exact compiled edge box30 box57 box75 (by decide +kernel) x
theorem case70 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (4,16)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq32, eq58, eq75]
  exact compiled edge box32 box58 box75 (by decide +kernel) x
theorem case71 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (4,17)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq32, eq59, eq75]
  exact compiled edge box32 box59 box75 (by decide +kernel) x
theorem case72 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (4,19)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq30, eq60, eq75]
  exact compiled edge box30 box60 box75 (by decide +kernel) x
theorem case73 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (4,21)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq32, eq61, eq75]
  exact compiled edge box32 box61 box75 (by decide +kernel) x
theorem case74 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (5,11)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq56, eq64, eq75]
  exact compiled edge box56 box64 box75 (by decide +kernel) x
theorem case75 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (4,14)) x) ∧ (fire edge x ∨ fire (dirt (5,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq56, eq65, eq75]
  exact compiled edge box56 box65 box75 (by decide +kernel) x
theorem case76 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,18)) x) ∧ (fire edge x ∨ fire (dirt (6,7)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq42, eq67, eq75]
  exact compiled edge box42 box67 box75 (by decide +kernel) x
theorem case77 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (6,8)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq41, eq68, eq75]
  exact compiled edge box41 box68 box75 (by decide +kernel) x
theorem case78 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (6,13)) x) ∧ (fire edge x ∨ fire (dirt (6,14)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x)) ↔ fire edge x := by
  rw [eq69, eq70, eq75]
  exact compiled edge box69 box70 box75 (by decide +kernel) x
theorem case79 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (0,17)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq7, eq11, eq78]
  exact compiled edge box7 box11 box78 (by decide +kernel) x
theorem case80 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq15, eq22, eq78]
  exact compiled edge box15 box22 box78 (by decide +kernel) x
theorem case81 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,7)) x) ∧ (fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq20, eq22, eq78]
  exact compiled edge box20 box22 box78 (by decide +kernel) x
theorem case82 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq15, eq23, eq78]
  exact compiled edge box15 box23 box78 (by decide +kernel) x
theorem case83 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,3)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq16, eq23, eq78]
  exact compiled edge box16 box23 box78 (by decide +kernel) x
theorem case84 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,11)) x) ∧ (fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq21, eq23, eq78]
  exact compiled edge box21 box23 box78 (by decide +kernel) x
theorem case85 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,4)) x) ∧ (fire edge x ∨ fire (dirt (1,16)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq3, eq25, eq78]
  exact compiled edge box3 box25 box78 (by decide +kernel) x
theorem case86 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,7)) x) ∧ (fire edge x ∨ fire (dirt (1,16)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq5, eq25, eq78]
  exact compiled edge box5 box25 box78 (by decide +kernel) x
theorem case87 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (1,17)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq22, eq26, eq78]
  exact compiled edge box22 box26 box78 (by decide +kernel) x
theorem case88 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,7)) x) ∧ (fire edge x ∨ fire (dirt (1,23)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq20, eq28, eq78]
  exact compiled edge box20 box28 box78 (by decide +kernel) x
theorem case89 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq22, eq31, eq78]
  exact compiled edge box22 box31 box78 (by decide +kernel) x
theorem case90 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,14)) x) ∧ (fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq23, eq32, eq78]
  exact compiled edge box23 box32 box78 (by decide +kernel) x
theorem case91 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (2,7)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq22, eq34, eq78]
  exact compiled edge box22 box34 box78 (by decide +kernel) x
theorem case92 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,18)) x) ∧ (fire edge x ∨ fire (dirt (2,7)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq27, eq34, eq78]
  exact compiled edge box27 box34 box78 (by decide +kernel) x
theorem case93 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,5)) x) ∧ (fire edge x ∨ fire (dirt (2,14)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq18, eq38, eq78]
  exact compiled edge box18 box38 box78 (by decide +kernel) x
theorem case94 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,6)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq19, eq39, eq78]
  exact compiled edge box19 box39 box78 (by decide +kernel) x
theorem case95 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq15, eq41, eq78]
  exact compiled edge box15 box41 box78 (by decide +kernel) x
theorem case96 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,5)) x) ∧ (fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq18, eq41, eq78]
  exact compiled edge box18 box41 box78 (by decide +kernel) x
theorem case97 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq22, eq41, eq78]
  exact compiled edge box22 box41 box78 (by decide +kernel) x
theorem case98 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq32, eq41, eq78]
  exact compiled edge box32 box41 box78 (by decide +kernel) x
theorem case99 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq37, eq41, eq78]
  exact compiled edge box37 box41 box78 (by decide +kernel) x
theorem case100 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (5,6)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq41, eq63, eq78]
  exact compiled edge box41 box63 box78 (by decide +kernel) x
theorem case101 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,17)) x) ∧ (fire edge x ∨ fire (dirt (5,13)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq41, eq65, eq78]
  exact compiled edge box41 box65 box78 (by decide +kernel) x
theorem case102 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (7,11)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq22, eq71, eq78]
  exact compiled edge box22 box71 box78 (by decide +kernel) x
theorem case103 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,23)) x) ∧ (fire edge x ∨ fire (dirt (7,11)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq28, eq71, eq78]
  exact compiled edge box28 box71 box78 (by decide +kernel) x
theorem case104 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,17)) x) ∧ (fire edge x ∨ fire (dirt (7,13)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq26, eq72, eq78]
  exact compiled edge box26 box72 box78 (by decide +kernel) x
theorem case105 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (7,13)) x) ∧ (fire edge x ∨ fire (dirt (7,17)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x)) ↔ fire edge x := by
  rw [eq72, eq73, eq78]
  exact compiled edge box72 box73 box78 (by decide +kernel) x
theorem case106 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x) ∧ (fire edge x ∨ fire (dirt (13,23)) x)) ↔ fire edge x := by
  rw [eq22, eq78, eq79]
  exact compiled edge box22 box78 box79 (by decide +kernel) x
theorem case107 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,1)) x) ∧ (fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq1, eq7, eq0]
  exact compiled edge box1 box7 box0 (by decide +kernel) x
theorem case108 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq2, eq7, eq0]
  exact compiled edge box2 box7 box0 (by decide +kernel) x
theorem case109 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,4)) x) ∧ (fire edge x ∨ fire (dirt (0,16)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq3, eq10, eq0]
  exact compiled edge box3 box10 box0 (by decide +kernel) x
theorem case110 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq7, eq15, eq0]
  exact compiled edge box7 box15 box0 (by decide +kernel) x
theorem case111 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq7, eq31, eq0]
  exact compiled edge box7 box31 box0 (by decide +kernel) x
theorem case112 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,24)) x) ∧ (fire edge x ∨ fire (dirt (2,8)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq13, eq35, eq0]
  exact compiled edge box13 box35 box0 (by decide +kernel) x
theorem case113 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq2, eq75, eq0]
  exact compiled edge box2 box75 box0 (by decide +kernel) x
theorem case114 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,4)) x) ∧ (fire edge x ∨ fire (dirt (13,16)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq3, eq77, eq0]
  exact compiled edge box3 box77 box0 (by decide +kernel) x
theorem case115 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,1)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x)) ↔ fire edge x := by
  rw [eq1, eq78, eq0]
  exact compiled edge box1 box78 box0 (by decide +kernel) x
theorem case116 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,1)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x) ∧ (fire edge x ∨ fire (dirt (1,1)) x)) ↔ fire edge x := by
  rw [eq1, eq0, eq14]
  exact compiled edge box1 box0 box14 (by decide +kernel) x
theorem case117 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq15, eq37, eq29]
  exact compiled edge box15 box37 box29 (by decide +kernel) x
theorem case118 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,4)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq17, eq37, eq29]
  exact compiled edge box17 box37 box29 (by decide +kernel) x
theorem case119 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq31, eq37, eq29]
  exact compiled edge box31 box37 box29 (by decide +kernel) x
theorem case120 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq30, eq39, eq29]
  exact compiled edge box30 box39 box29 (by decide +kernel) x
theorem case121 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,15)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq31, eq39, eq29]
  exact compiled edge box31 box39 box29 (by decide +kernel) x
theorem case122 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,4)) x) ∧ (fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq3, eq40, eq29]
  exact compiled edge box3 box40 box29 (by decide +kernel) x
theorem case123 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,16)) x) ∧ (fire edge x ∨ fire (dirt (4,5)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq40, eq51, eq29]
  exact compiled edge box40 box51 box29 (by decide +kernel) x
theorem case124 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (4,10)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq37, eq54, eq29]
  exact compiled edge box37 box54 box29 (by decide +kernel) x
theorem case125 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (13,15)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq31, eq76, eq29]
  exact compiled edge box31 box76 box29 (by decide +kernel) x
theorem case126 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,2)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq15, eq78, eq29]
  exact compiled edge box15 box78 box29 (by decide +kernel) x
theorem case127 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (15,16)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq31, eq86, eq29]
  exact compiled edge box31 box86 box29 (by decide +kernel) x
theorem case128 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (15,19)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq30, eq87, eq29]
  exact compiled edge box30 box87 box29 (by decide +kernel) x
theorem case129 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,2)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x)) ↔ fire edge x := by
  rw [eq2, eq0, eq29]
  exact compiled edge box2 box0 box29 (by decide +kernel) x
theorem case130 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,4)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x) ∧ (fire edge x ∨ fire (dirt (4,4)) x)) ↔ fire edge x := by
  rw [eq31, eq29, eq50]
  exact compiled edge box31 box29 box50 (by decide +kernel) x
theorem case131 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,5)) x) ∧ (fire edge x ∨ fire (dirt (5,23)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq18, eq66, eq74]
  exact compiled edge box18 box66 box74 (by decide +kernel) x
theorem case132 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,3)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq30, eq75, eq74]
  exact compiled edge box30 box75 box74 (by decide +kernel) x
theorem case133 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,5)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq32, eq75, eq74]
  exact compiled edge box32 box75 box74 (by decide +kernel) x
theorem case134 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq37, eq75, eq74]
  exact compiled edge box37 box75 box74 (by decide +kernel) x
theorem case135 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (3,5)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq48, eq75, eq74]
  exact compiled edge box48 box75 box74 (by decide +kernel) x
theorem case136 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (3,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq49, eq75, eq74]
  exact compiled edge box49 box75 box74 (by decide +kernel) x
theorem case137 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (5,11)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq64, eq75, eq74]
  exact compiled edge box64 box75 box74 (by decide +kernel) x
theorem case138 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (5,13)) x) ∧ (fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq65, eq75, eq74]
  exact compiled edge box65 box75 box74 (by decide +kernel) x
theorem case139 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,5)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq18, eq78, eq74]
  exact compiled edge box18 box78 box74 (by decide +kernel) x
theorem case140 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq22, eq78, eq74]
  exact compiled edge box22 box78 box74 (by decide +kernel) x
theorem case141 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (5,6)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq63, eq78, eq74]
  exact compiled edge box63 box78 box74 (by decide +kernel) x
theorem case142 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (5,13)) x) ∧ (fire edge x ∨ fire (dirt (13,17)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq65, eq78, eq74]
  exact compiled edge box65 box78 box74 (by decide +kernel) x
theorem case143 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (3,13)) x) ∧ (fire edge x ∨ fire (dirt (14,15)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq49, eq81, eq74]
  exact compiled edge box49 box81 box74 (by decide +kernel) x
theorem case144 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (5,13)) x) ∧ (fire edge x ∨ fire (dirt (14,16)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq65, eq82, eq74]
  exact compiled edge box65 box82 box74 (by decide +kernel) x
theorem case145 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (5,13)) x) ∧ (fire edge x ∨ fire (dirt (14,17)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq65, eq83, eq74]
  exact compiled edge box65 box83 box74 (by decide +kernel) x
theorem case146 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (14,18)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq37, eq84, eq74]
  exact compiled edge box37 box84 box74 (by decide +kernel) x
theorem case147 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (17,23)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq22, eq88, eq74]
  exact compiled edge box22 box88 box74 (by decide +kernel) x
theorem case148 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,17)) x) ∧ (fire edge x ∨ fire (dirt (17,23)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq26, eq88, eq74]
  exact compiled edge box26 box88 box74 (by decide +kernel) x
theorem case149 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (0,13)) x) ∧ (fire edge x ∨ fire (dirt (0,0)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq7, eq0, eq74]
  exact compiled edge box7 box0 box74 (by decide +kernel) x
theorem case150 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (1,13)) x) ∧ (fire edge x ∨ fire (dirt (1,1)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq22, eq14, eq74]
  exact compiled edge box22 box14 box74 (by decide +kernel) x
theorem case151 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (2,13)) x) ∧ (fire edge x ∨ fire (dirt (2,2)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq37, eq29, eq74]
  exact compiled edge box37 box29 box74 (by decide +kernel) x
theorem case152 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (5,13)) x) ∧ (fire edge x ∨ fire (dirt (5,5)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x)) ↔ fire edge x := by
  rw [eq65, eq62, eq74]
  exact compiled edge box65 box62 box74 (by decide +kernel) x
theorem case153 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (13,14)) x) ∧ (fire edge x ∨ fire (dirt (13,13)) x) ∧ (fire edge x ∨ fire (dirt (14,14)) x)) ↔ fire edge x := by
  rw [eq75, eq74, eq80]
  exact compiled edge box75 box74 box80 (by decide +kernel) x
theorem case154 (x : Nat → Bool) : ((fire edge x ∨ fire (dirt (14,15)) x) ∧ (fire edge x ∨ fire (dirt (14,14)) x) ∧ (fire edge x ∨ fire (dirt (15,15)) x)) ↔ fire edge x := by
  rw [eq81, eq80, eq85]
  exact compiled edge box81 box80 box85 (by decide +kernel) x
end CrossTriple9737
