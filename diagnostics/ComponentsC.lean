import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_134_aux.Load
variable {H : Type} [DecidableEq H]

inductive Program : List (Finset H) → Prop
  | nil : Program []
  | fresh {s : Finset H} {p} : Program p → s.card≤1 → Program (s::p)
  | merge {s a b : Finset H} {p} : Program p → a∈p → b∈p → s⊆a∪b → Program (s::p)

theorem budget {p : List (Finset H)} (ok : Program p) (D : Finset (Finset H)) (mem : ∀ s∈D, s∈p) :
    2*(D.biUnion id).card ≤ p.length+D.card := by
  classical
  induction ok generalizing D with
  | nil =>
    have eq : D=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun a h => by simpa using mem a h)
    simp [eq]
  | @fresh s p old one ih =>
    by_cases hs : s∈D
    · let Q:=D.erase s
      have qr : ∀ x∈Q,x∈p := by
        intro x hx; obtain ⟨ne,hd⟩:=Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (mem x hd)).resolve_left ne
      have prev:=ih Q qr
      have eq : insert s Q=D := Finset.insert_erase hs
      have uu : D.biUnion id=s∪Q.biUnion id := by rw [←eq, Finset.biUnion_insert]; rfl
      have cap:=Finset.card_union_le s (Q.biUnion id)
      have dc : Q.card+1=D.card := Finset.card_erase_add_one hs
      rw [uu,List.length_cons];omega
    · have prior:=ih D (fun x hx => (List.mem_cons.mp (mem x hx)).resolve_left (fun eq => hs (eq ▸ hx)))
      simp only [List.length_cons];omega
  | @merge s a b p old ha hb sub ih =>
    by_cases hs : s∈D
    · let Q:=D.erase s
      let V:=insert a (insert b Q)
      have qr : ∀ x∈Q,x∈p := by
        intro x hx; obtain ⟨ne,hd⟩:=Finset.mem_erase.mp hx
        exact (List.mem_cons.mp (mem x hd)).resolve_left ne
      have vr : ∀ x∈V,x∈p := by
        intro x hx; simp only [V,Finset.mem_insert] at hx
        rcases hx with rfl|rfl|hq
        · exact ha
        · exact hb
        · exact qr _ hq
      have prev:=ih V vr
      have cov : D.biUnion id⊆ V.biUnion id := by
        intro h hh; obtain ⟨x,hx,hxv⟩:=Finset.mem_biUnion.mp hh
        by_cases e : x=s
        · subst x
          rcases Finset.mem_union.mp (sub hxv) with hA|hB
          · exact Finset.mem_biUnion.mpr ⟨a,by simp [V],hA⟩
          · exact Finset.mem_biUnion.mpr ⟨b,by simp [V],hB⟩
        · exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hx⟩)),hxv⟩
      have cc:=Finset.card_le_card cov
      have v1:=Finset.card_insert_le a (insert b Q)
      have v2:=Finset.card_insert_le b Q
      have dc : Q.card+1=D.card := Finset.card_erase_add_one hs
      change 2*(V.biUnion id).card ≤ p.length+(insert a (insert b Q)).card at prev
      simp only [List.length_cons];omega
    · have prior:=ih D (fun x hx => (List.mem_cons.mp (mem x hx)).resolve_left (fun eq => hs (eq ▸ hx)))
      simp only [List.length_cons];omega

theorem price {p : List (Finset H)} (ok : Program p) {s : Finset H} (inTape : s∈p) : 2*s.card ≤ p.length+1 := by
  have h:=budget ok {s} (by intro t ht; simpa only [Finset.mem_singleton.mp ht] using inTape)
  simpa using h
end PEqualNP.Outside.L_pcx_134_aux.Load

namespace PEqualNP.Outside.L_pcx_134_aux.Ports
abbrev Token := Finset (Fin 4)
abbrev Code := Fin 16
abbrev State := Fin 52
def decode (q : Code) : Token := Finset.univ.filter (fun h => q.val.testBit h.val)
def bits (k : State) : Nat := (#[0,2,6,22,278,262,4102,18,274,1042,66,322,258,1026,4098,16386,4,20,276,532,36,292,260,516,4100,8196,8,24,280,264,4104,16,272,528,1040,2064,32,288,1056,64,320,576,128,384,256,512,1024,2048,4096,8192,16384,32768] : Array Nat)[k.val]!
def mass (k : State) : Nat := (#[0,1,2,3,4,3,4,2,3,4,3,4,2,3,3,4,1,2,3,4,3,4,2,3,3,4,2,3,4,3,4,1,2,3,3,4,2,3,4,2,3,4,3,4,1,2,2,3,2,3,3,4] : Array Nat)[k.val]!
def groups (k : State) : Nat := (#[4,4,4,4,4,4,3,4,4,3,3,3,4,3,3,2,4,4,4,3,3,3,4,3,3,2,3,3,3,3,2,4,4,3,3,2,3,3,2,3,3,2,2,2,4,3,3,2,3,2,2,1] : Array Nat)[k.val]!
def price (k : State) : Nat := (#[0,1,2,3,4,3,5,2,3,5,4,5,2,4,4,6,1,2,3,5,4,5,2,4,4,6,3,4,5,4,6,1,2,4,4,6,3,4,6,3,4,6,5,6,1,3,3,5,3,5,5,7] : Array Nat)[k.val]!
def next (k : State) (q : Code) : State := ((#[0,1,16,26,31,36,39,42,44,45,46,47,48,49,50,51,1,1,2,26,7,36,10,42,12,45,13,47,14,49,15,51,2,2,2,26,3,20,10,42,5,23,13,47,6,25,15,51,3,3,3,27,3,20,10,42,4,19,9,35,6,25,15,51,4,4,4,28,4,21,11,43,4,19,9,35,6,25,15,51,5,5,5,29,4,21,11,43,5,23,13,47,6,25,15,51,6,6,6,30,6,25,15,51,6,25,15,51,6,25,15,51,7,7,3,27,7,36,10,42,8,33,9,35,14,49,15,51,8,8,4,28,8,37,11,43,8,33,9,35,14,49,15,51,9,9,9,35,9,38,15,51,9,35,9,35,15,51,15,51,10,10,10,42,10,42,10,42,11,41,15,51,15,51,15,51,11,11,11,43,11,43,11,43,11,41,15,51,15,51,15,51,12,12,5,29,8,37,11,43,12,45,13,47,14,49,15,51,13,13,13,47,9,38,15,51,13,47,13,47,15,51,15,51,14,14,6,30,14,49,15,51,14,49,15,51,14,49,15,51,15,15,15,51,15,51,15,51,15,51,15,51,15,51,15,51,16,2,16,26,17,20,39,42,22,23,46,47,24,25,50,51,17,3,17,27,17,20,39,42,18,19,34,35,24,25,50,51,18,4,18,28,18,21,40,43,18,19,34,35,24,25,50,51,19,19,19,35,19,25,41,51,19,19,35,35,25,25,51,51,20,20,20,42,20,20,42,42,21,25,38,51,25,25,51,51,21,21,21,43,21,21,43,43,21,25,38,51,25,25,51,51,22,5,22,29,18,21,40,43,22,23,46,47,24,25,50,51,23,23,23,47,19,25,41,51,23,23,47,47,25,25,51,51,24,6,24,30,24,25,50,51,24,25,50,51,24,25,50,51,25,25,25,51,25,25,51,51,25,25,51,51,25,25,51,51,26,26,26,26,27,42,42,42,29,47,47,47,30,51,51,51,27,27,27,27,27,42,42,42,28,35,35,35,30,51,51,51,28,28,28,28,28,43,43,43,28,35,35,35,30,51,51,51,29,29,29,29,28,43,43,43,29,47,47,47,30,51,51,51,30,30,30,30,30,51,51,51,30,51,51,51,30,51,51,51,31,7,17,27,31,36,39,42,32,33,34,35,48,49,50,51,32,8,18,28,32,37,40,43,32,33,34,35,48,49,50,51,33,33,19,35,33,49,41,51,33,33,35,35,49,49,51,51,34,9,34,35,34,38,50,51,34,35,34,35,50,51,50,51,35,35,35,35,35,51,51,51,35,35,35,35,51,51,51,51,36,36,20,42,36,36,42,42,37,49,38,51,49,49,51,51,37,37,21,43,37,37,43,43,37,49,38,51,49,49,51,51,38,38,38,51,38,38,51,51,38,51,38,51,51,51,51,51,39,10,39,42,39,42,39,42,40,41,50,51,50,51,50,51,40,11,40,43,40,43,40,43,40,41,50,51,50,51,50,51,41,41,41,51,41,51,41,51,41,41,51,51,51,51,51,51,42,42,42,42,42,42,42,42,43,51,51,51,51,51,51,51,43,43,43,43,43,43,43,43,43,51,51,51,51,51,51,51,44,12,22,29,32,37,40,43,44,45,46,47,48,49,50,51,45,45,23,47,33,49,41,51,45,45,47,47,49,49,51,51,46,13,46,47,34,38,50,51,46,47,46,47,50,51,50,51,47,47,47,47,35,51,51,51,47,47,47,47,51,51,51,51,48,14,24,30,48,49,50,51,48,49,50,51,48,49,50,51,49,49,25,51,49,49,51,51,49,49,51,51,49,49,51,51,50,15,50,51,50,51,50,51,50,51,50,51,50,51,50,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51] : Array State)[16*k.val+q.val]!)

def piece (k : State) (u : Code) : Bool := u==0 || (bits k).testBit u.val
def smaller (x y : Code) : Bool := (x.val &&& y.val)==x.val
def mono (k j : State) : Bool :=
  (List.finRange 16).all fun x => !piece k x || (List.finRange 16).any (fun y=>piece j y && smaller x y)
def keeps (k : State) (t : Token) : Prop := ∃ u : Code, piece k u=true ∧ t ⊆ decode u
def okay (k : State) (q : Code) : Bool :=
  decide ((decode q).card≤1) || (List.finRange 16).any (fun a => piece k a &&
    (List.finRange 16).any (fun b => piece k b && ((q.val &&& (a.val ||| b.val))==q.val)))
def check (k : State) (q : Code) : Bool :=
 let j := next k q
 mono k j && (List.finRange 16).any (fun u => piece j u && smaller q u) &&
 (!okay k q || decide (price j≤price k+1))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem table : ∀ k q, check k q=true := by decide +kernel
theorem decode_all : ∀ t : Token, ∃ q : Code, decode q=t := by decide +kernel
theorem decode_incl : ∀ q u : Code, smaller q u=true ↔ decode q⊆decode u := by decide +kernel
theorem decode_union : ∀ q a b : Code, ((q.val &&& (a.val ||| b.val))==q.val)=true ↔
    decode q ⊆ decode a ∪ decode b := by decide +kernel
theorem tariff : ∀ k : State, price k + groups k = 4 + mass k := by decide +kernel
theorem grows (k : State) (q : Code) : (∀ s, keeps k s → keeps (next k q) s) ∧
    keeps (next k q) (decode q) ∧ (okay k q=true → price (next k q)≤price k+1) := by
  have ht:=table k q
  simp only [check,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,mono] at ht
  obtain ⟨⟨up,u,_,hu,sub⟩,cost⟩:=ht
  refine ⟨?_,⟨u,hu,(decode_incl _ _).mp sub⟩,?_⟩
  · rintro s ⟨a,ha,sa⟩
    have z := up a (by simp)
    rw [ha] at z
    simp only [Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at z
    obtain ⟨b,_,hb,ab⟩:=z
    exact ⟨b,hb,sa.trans ((decode_incl _ _).mp ab)⟩
  · intro good
    simpa [good] using cost

theorem program {p : List Token} (ok : Load.Program p) :
    ∃ k : State, price k ≤ p.length ∧ ∀ t∈p, keeps k t := by
  induction ok with
  | nil => exact ⟨0,by decide,by simp⟩
  | @fresh t p prev one ih =>
    obtain ⟨k,hp,hk⟩:=ih
    obtain ⟨q,rfl⟩:=decode_all t
    have hg:=grows k q
    have step:=hg.2.2 (by simp [okay,one])
    exact ⟨next k q,by simp; omega,by
      intro s hs
      rcases List.mem_cons.mp hs with eq|h
      · simpa only [eq] using hg.2.1
      · exact hg.1 _ (hk _ h)⟩
  | @merge t a b p prev ha hb sub ih =>
    obtain ⟨k,hp,hk⟩:=ih
    obtain ⟨q,rfl⟩:=decode_all t
    obtain ⟨i,pi,ai⟩:=hk _ ha
    obtain ⟨j,pj,bj⟩:=hk _ hb
    have zz := (decode_union q i j).mpr (sub.trans (Finset.union_subset_union ai bj))
    have good : okay k q=true := by
      have hit : ((List.finRange 16).any (fun a => piece k a &&
          (List.finRange 16).any (fun b => piece k b && ((q.val &&& (a.val ||| b.val))==q.val))))=true := by
        apply List.any_eq_true.mpr
        refine ⟨i,by simp,?_⟩
        have hj : ((List.finRange 16).any (fun b => piece k b && ((q.val &&& (i.val ||| b.val))==q.val)))=true := by
          apply List.any_eq_true.mpr
          exact ⟨j,by simp,by simpa [pj] using zz⟩
        simp [pi,hj]
      simp [okay,hit]
    have hg:=grows k q
    have step:=hg.2.2 good
    exact ⟨next k q,by simp; omega,by
      intro s hs
      rcases List.mem_cons.mp hs with eq|h
      · simpa only [eq] using hg.2.1
      · exact hg.1 _ (hk _ h)⟩
end PEqualNP.Outside.L_pcx_134_aux.Ports
