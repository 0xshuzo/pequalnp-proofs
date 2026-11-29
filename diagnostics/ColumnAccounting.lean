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
namespace PEqualNP.Outside.L_meta_9246.PriceAccounting
open NineBoard
def col (used : Finset V) (h : H) : Finset P := Finset.univ.filter (fun p => (p,h)∈used)
def poor (used : Finset V) (v : V) : Prop :=
  ∃ h : H, h≠v.2 ∧ ∀ w∈used,w.2=h → w.1=v.1
def thin (used : Finset V) : Finset H := Finset.univ.filter (fun h => (col used h).card=1)
noncomputable def row (u : Finset V) (h : H) : P :=
  if z : (col u h).card=1 then Classical.choose (Finset.card_eq_one.mp z) else 0
def strip (h : H) (p : P) : Finset V := Finset.univ.filter (fun v => v.1=p ∧ v.2≠h)
theorem strips : ∀h p,(strip h p).card=3 := by decide +kernel

theorem charge (used : Finset V) (all : ∀ h, (col used h).Nonempty) :
    (used.filter (poor used)).card ≤ 3*(thin used).card := by
  classical
  have sup : used.filter (poor used) ⊆ (thin used).biUnion (fun h => strip h (row used h)) := by
    intro v hm
    obtain ⟨_,h,ne,owns⟩ := Finset.mem_filter.mp hm
    have val : col used h={v.1} := by
      obtain ⟨p,hp⟩ := all h
      have uniq : ∀p∈col used h,p=v.1 := fun p pp => owns (p,h) (Finset.mem_filter.mp pp).2 rfl
      ext q
      simp only [Finset.mem_singleton]
      exact ⟨uniq q,fun e => (e.trans (uniq p hp).symm).symm ▸ hp⟩
    have one : (col used h).card=1 := by rw [val,Finset.card_singleton]
    have rr : row used h=v.1 := by
      have pick := Classical.choose_spec (Finset.card_eq_one.mp one)
      rw [row,dif_pos one]
      simpa only [Finset.singleton_inj] using pick.symm.trans val
    exact Finset.mem_biUnion.mpr ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rr.symm,ne.symm⟩⟩
  apply le_trans (Finset.card_le_card sup)
  have s := Finset.card_biUnion_le (s:=thin used) (t:= fun h => strip h (row used h))
  simpa [strips,Nat.mul_comm] using s

theorem totalCols (used : Finset V) : (∑h:H,(col used h).card)=used.card := by
  classical
  have f (h:H) : (col used h).card=(used.filter (fun v=>v.2=h)).card := by
    let e : P ↪ V := ⟨fun p => (p,h),fun _ _ z => congrArg Prod.fst z⟩
    have eq : (col used h).map e = used.filter (fun v=>v.2=h) := by
      ext v
      obtain ⟨p,k⟩ := v
      by_cases z : k=h
      · subst k; simp [e,col]
      · simp [e,col,z,Ne.symm z]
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

def allowance (t : H → Fin 6) : Nat :=
  if (List.finRange 4).any (fun h => (t h).val==0) then 8 else min 8 (8-(∑h,(t h).val)+3*((Finset.univ.filter (fun h => (t h).val=1)).card))
def weight (t : H → Fin 6) : Nat := ∑h,6*(5-(t h).val).choose 2
theorem grid0 : ∀b c d:Fin 6, let t : H → Fin 6 := ![0,b,c,d]; (∑h,(t h).val)≤8 → 72+2*allowance t≤weight t := by decide +kernel
theorem grid1 : ∀b c d:Fin 6, let t : H → Fin 6 := ![1,b,c,d]; (∑h,(t h).val)≤8 → 72+2*allowance t≤weight t := by decide +kernel
theorem grid2 : ∀b c d:Fin 6, let t : H → Fin 6 := ![2,b,c,d]; (∑h,(t h).val)≤8 → 72+2*allowance t≤weight t := by decide +kernel
theorem grid3 : ∀b c d:Fin 6, let t : H → Fin 6 := ![3,b,c,d]; (∑h,(t h).val)≤8 → 72+2*allowance t≤weight t := by decide +kernel
theorem grid4 : ∀b c d:Fin 6, let t : H → Fin 6 := ![4,b,c,d]; (∑h,(t h).val)≤8 → 72+2*allowance t≤weight t := by decide +kernel
theorem grid5 : ∀b c d:Fin 6, let t : H → Fin 6 := ![5,b,c,d]; (∑h,(t h).val)≤8 → 72+2*allowance t≤weight t := by decide +kernel

theorem grid (t:H → Fin 6) (le:(∑h,(t h).val)≤8) : 72+2*allowance t ≤ weight t := by
  have eq : t = ![t 0,t 1,t 2,t 3] := by funext h; fin_cases h <;> rfl
  rw [eq] at le ⊢
  generalize a : t 0 = v at le ⊢
  fin_cases v
  · exact grid0 _ _ _ le
  · exact grid1 _ _ _ le
  · exact grid2 _ _ _ le
  · exact grid3 _ _ _ le
  · exact grid4 _ _ _ le
  · exact grid5 _ _ _ le
end PEqualNP.Outside.L_meta_9246.PriceAccounting
