import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10025.DirectionGrid
abbrev P := Fin 25
abbrev L := Fin 30
abbrev Box := Finset P × Finset L
def rows : List Nat := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
def inc (p : P) (l : L) := (rows.getD p.val 0).testBit l.val
def blank {k : Nat} (R : Fin k → Box) := ∀ t,∀ q∈(R t).1,∀ l∈(R t).2,inc q l=false
def covers {k : Nat} (R : Fin k → Box) := ∀ p l,inc p l=false → ∃ t,p∈(R t).1 ∧ l∈(R t).2


abbrev D := Fin 6
abbrev I := Fin 5
def line (d : D) (i : I) : L := ⟨5*d.val+i.val,by omega⟩
def carrier {k : Nat} (R : Fin k → Box) (j : L) : Finset (Fin k) :=
  Finset.univ.filter fun t => j ∈ (R t).2
def atPoint {k : Nat} (R : Fin k → Box) (p : P) : Finset (Fin k) :=
  Finset.univ.filter fun t => p ∈ (R t).1
theorem rowSeparation {k : Nat} (R : Fin k → Box) (ok : blank R) (all : covers R)
    (p : P) (j : L) (miss : inc p j=false) :
    ∃ t ∈ carrier R j, t ∈ atPoint R p ∧ ∀ s,inc p s=true → t∉carrier R s := by
  obtain ⟨t,hp,hj⟩ := all p j miss
  refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,?_⟩
  intro s hs member
  have zero := ok t p hp s (Finset.mem_filter.mp member).2
  simp_all
set_option maxRecDepth 18000
set_option maxHeartbeats 0
theorem intersects : ∀ (d e : D) (i j : I), d≠e →
    ∃ p : P, inc p (line d i)=true ∧ inc p (line e j)=true := by decide +kernel
theorem distinctParallel : ∀ (p : P) (d : D) (i j : I), i≠j →
    inc p (line d i)=true → inc p (line d j)=false := by decide +kernel
structure PairGrid {k : Nat} (a b : I → Finset (Fin k)) : Prop where
  left : ∀ i j u, u≠i → ¬a u ⊆ a i ∪ b j
  right : ∀ i j u, u≠j → ¬b u ⊆ a i ∪ b j
theorem physicalGrid {k : Nat} (R : Fin k → Box) (ok : blank R) (cov : covers R)
    (d e : D) (diff : d≠e) :
    PairGrid (fun i => carrier R (line d i)) (fun j => carrier R (line e j)) := by
  have apart (p : P) (a b c : L) (ha : inc p a=true) (hb : inc p b=true)
      (hc : inc p c=false) : ¬carrier R c ⊆ carrier R a ∪ carrier R b := by
    intro sub
    obtain ⟨t,h,_,skip⟩ := rowSeparation R ok cov p c hc
    rcases Finset.mem_union.mp (sub h) with ha'|hb'
    · exact skip a ha ha'
    · exact skip b hb hb'
  constructor
  · intro i j u ne
    obtain ⟨p,ha,hb⟩ := intersects d e i j diff
    exact apart p _ _ _ ha hb (distinctParallel p d i u (Ne.symm ne) ha)
  · intro i j u ne
    obtain ⟨p,ha,hb⟩ := intersects d e i j diff
    exact apart p _ _ _ ha hb (distinctParallel p e j u (Ne.symm ne) hb)
end PEqualNP.Outside.L_meta_10025.DirectionGrid
