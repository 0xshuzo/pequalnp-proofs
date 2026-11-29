import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9471.NineBoard
abbrev P := Fin 6
abbrev H := Fin 5
abbrev V := P × H
abbrev X := P → H
def bit (x : X) (r : V) : Bool := decide (x r.1 = r.2)
def onto (x : X) : Bool := (List.finRange 5).all fun h => (List.finRange 6).any fun p => x p == h
def U : Finset X := Finset.univ.filter (fun x => onto x)
def twin (x : X) (r : V) : Bool := (List.finRange 6).any (fun q => decide (q≠r.1) && bit x (q,r.2))
def imm (r : V) := U.filter (fun x => bit x r && twin x r)
def caught : List V → X → Bool
  | [], _ => false
  | r::rs, x => bit x r && (twin x r || caught rs x)
def S (ch : List V) := U.filter (fun x => caught ch x = true)
def canonical : List V := [(0,0),(1,1),(2,2),(3,3),(4,4)]
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000
theorem total : U.card=1800 := by decide +kernel
theorem immediate : (imm (0,0)).card=120 := by decide +kernel
theorem collision : (imm (0,0) ∩ imm (1,0)).card=24 := by decide +kernel
theorem beyond : (S canonical \ imm (0,0)).card=33 := by decide +kernel
end PEqualNP.Outside.L_meta_9471.NineBoard
namespace PEqualNP.Outside.L_meta_9471.NineNormalize
open NineBoard
set_option maxHeartbeats 2000000
def allowance (n:Nat) (t:H→Fin 7) : Nat :=
  if (List.finRange 5).any (fun h => decide ((t h).val<n)) then 15 else min 15 (15-(∑h,(t h).val)+(Finset.univ.filter (fun h=>(t h).val=n)).card*(n*4))
def weight (t:H→Fin 7) := ∑h,24*(6-(t h).val).choose 2

theorem totalCols (used : Finset V) : (∑h:H,(col used h).card)=used.card := by
  classical
  have f (h:H) : (col used h).card=(used.filter (fun v=>v.2=h)).card := by
    let e : P ↪ V := ⟨fun p => (p,h),fun _ _ z => congrArg Prod.fst z⟩
    have eq : (col used h).map e = used.filter (fun v=>v.2=h) := by
      ext v
      obtain ⟨p,k⟩ := v
      constructor
      · intro m
        obtain ⟨a,am,z⟩ := Finset.mem_map.mp m
        change (a,h)=(p,k) at z
        have au : (a,h)∈used := (Finset.mem_filter.mp am).2
        exact Finset.mem_filter.mpr ⟨z ▸ au,(congrArg Prod.snd z).symm⟩
      · intro m
        obtain ⟨pu,eq⟩ := Finset.mem_filter.mp m
        change k=h at eq
        subst k
        exact Finset.mem_map.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pu⟩,rfl⟩
    rw [←eq,Finset.card_map]
  simp_rw [f]
  exact (Finset.card_eq_sum_card_fiberwise (s:=used) (t:=Finset.univ) (f:=Prod.snd)
    (fun _ _ => Finset.mem_univ _)).symm

theorem extraList (l : List V) (pred : V → Prop) [DecidablePred pred] :
    (l.filter (fun v=>decide (pred v))).length + l.toFinset.card
      ≤ l.length + (l.toFinset.filter pred).card := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases aIn : a∈l
    · by_cases ap : pred a <;> simp [ap,aIn,List.toFinset_cons,Finset.insert_eq_of_mem] at * <;> omega
    · have fresh : a∉l.toFinset := by simpa using aIn
      by_cases ap : pred a
      · have af : a∉l.toFinset.filter pred := fun m=>fresh (Finset.mem_filter.mp m).1
        simp [ap,Finset.filter_insert,Finset.card_insert_of_notMem fresh,
          Finset.card_insert_of_notMem af,List.toFinset_cons] at * <;> omega
      · simp [ap,Finset.filter_insert,Finset.card_insert_of_notMem fresh,List.toFinset_cons] at * <;> omega

theorem grid00 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid01 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid02 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid03 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid04 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid05 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid06 : ∀c d e:Fin 7, let t : H → Fin 7 := ![0,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid10 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid11 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid12 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid13 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid14 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid15 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid16 : ∀c d e:Fin 7, let t : H → Fin 7 := ![1,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid20 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid21 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid22 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid23 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid24 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid25 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid26 : ∀c d e:Fin 7, let t : H → Fin 7 := ![2,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid30 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid31 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid32 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid33 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid34 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid35 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid36 : ∀c d e:Fin 7, let t : H → Fin 7 := ![3,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid40 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid41 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid42 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid43 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid44 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid45 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid46 : ∀c d e:Fin 7, let t : H → Fin 7 := ![4,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid50 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid51 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid52 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid53 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid54 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid55 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid56 : ∀c d e:Fin 7, let t : H → Fin 7 := ![5,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid60 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,0,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid61 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,1,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid62 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,2,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid63 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,3,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid64 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,4,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid65 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,5,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid66 : ∀c d e:Fin 7, let t : H → Fin 7 := ![6,6,c,d,e]; (∑h,(t h).val)≤15 → 316+6*allowance 1 t+6*allowance 2 t≤weight t := by decide +kernel
theorem grid (t:H→Fin 7) (lim:(∑h,(t h).val)≤15) : 316+6*allowance 1 t+6*allowance 2 t≤weight t := by
  have eq : t=![t 0,t 1,t 2,t 3,t 4] := by funext h; fin_cases h <;> rfl
  rw [eq] at lim ⊢
  generalize e : t 0=a at lim ⊢
  generalize f : t 1=b at lim ⊢
  fin_cases a <;> fin_cases b
  · exact grid00 _ _ _ lim
  · exact grid01 _ _ _ lim
  · exact grid02 _ _ _ lim
  · exact grid03 _ _ _ lim
  · exact grid04 _ _ _ lim
  · exact grid05 _ _ _ lim
  · exact grid06 _ _ _ lim
  · exact grid10 _ _ _ lim
  · exact grid11 _ _ _ lim
  · exact grid12 _ _ _ lim
  · exact grid13 _ _ _ lim
  · exact grid14 _ _ _ lim
  · exact grid15 _ _ _ lim
  · exact grid16 _ _ _ lim
  · exact grid20 _ _ _ lim
  · exact grid21 _ _ _ lim
  · exact grid22 _ _ _ lim
  · exact grid23 _ _ _ lim
  · exact grid24 _ _ _ lim
  · exact grid25 _ _ _ lim
  · exact grid26 _ _ _ lim
  · exact grid30 _ _ _ lim
  · exact grid31 _ _ _ lim
  · exact grid32 _ _ _ lim
  · exact grid33 _ _ _ lim
  · exact grid34 _ _ _ lim
  · exact grid35 _ _ _ lim
  · exact grid36 _ _ _ lim
  · exact grid40 _ _ _ lim
  · exact grid41 _ _ _ lim
  · exact grid42 _ _ _ lim
  · exact grid43 _ _ _ lim
  · exact grid44 _ _ _ lim
  · exact grid45 _ _ _ lim
  · exact grid46 _ _ _ lim
  · exact grid50 _ _ _ lim
  · exact grid51 _ _ _ lim
  · exact grid52 _ _ _ lim
  · exact grid53 _ _ _ lim
  · exact grid54 _ _ _ lim
  · exact grid55 _ _ _ lim
  · exact grid56 _ _ _ lim
  · exact grid60 _ _ _ lim
  · exact grid61 _ _ _ lim
  · exact grid62 _ _ _ lim
  · exact grid63 _ _ _ lim
  · exact grid64 _ _ _ lim
  · exact grid65 _ _ _ lim
  · exact grid66 _ _ _ lim
end PEqualNP.Outside.L_meta_9471.NineNormalize
