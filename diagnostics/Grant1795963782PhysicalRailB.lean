import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.FreeRail

open Finset
abbrev P := Fin 20
abbrev F := Fin 95
abbrev X := P → Bool
abbrev Signal := X → Bool
class Layout where
  hole : P
  row : F → P
  col : F → P
  has : P → P → Bool
  flags : ∀ i j,row i=row j → col i=col j → i=j
  edgeHere : ∀ i, has (row i) (col i) = true
  common : ∀ p q a b,has p a=true → has p b=true → has q a=true → has q b=true → a≠b → p=q
variable [Layout]
open Layout
def out (p : P) : X := fun j => (j != hole) && !(has p j)
def one (q : P) : X := fun j => decide (j=q)
def fires (v : Signal) (i : F) := v (one (col i)) = true ∧ v (out (row i)) = false
def mono (v : Signal) := ∀ x y : X, x hole=false → y hole=false → (∀ q,x q=true → y q=true) → v x=true → v y=true
def raw (q : P) : Signal := fun x => x q
def meet (u v : Signal) : Signal := fun x => u x && v x
def join (u v : Signal) : Signal := fun x => u x || v x




theorem forced {v : Signal} (m : mono v) {i : F} (hi : fires v i) {r : P}
    (off : v (out r)=false) (away : col i ≠ hole) : has r (col i)=true := by
  by_contra ne
  have no : has r (col i) = false := by
    cases h : has r (col i) with
    | false => rfl
    | true => exact False.elim (ne h)
  have ex : out r (col i)=true := by simp [out,away,no]
  have sub : ∀ q,one (col i) q=true → out r q=true := by
    intro q eq
    have qeq : q=col i := by simpa [one] using eq
    exact qeq ▸ ex
  have h1 : one (col i) hole=false := by simp [one,Ne.symm away]
  have h2 : out r hole=false := by simp [out]
  have yes := m _ _ h1 h2 sub hi.1
  rw [off] at yes
  contradiction

def uniform (c : F → F) (v : Signal) :=
  ∀ i j,row i=row j → fires v i → fires v j → c i=c j

theorem uniqueRow {v : Signal} (m : mono v) {i j a b : F}
    (ij : row i=row j) (ab : row a=row b) (hij : i≠j) (hab : a≠b)
    (fi : fires v i) (fj : fires v j) (fa : fires v a) (fb : fires v b) : row i=row a := by
  have dif : col i ≠ col j := fun e => hij (flags i j ij e)
  have dif2 : col a ≠ col b := fun e => hab (flags a b ab e)
  have ei := edgeHere i
  have ej : has (row i) (col j)=true := by simpa only [ij] using edgeHere j
  have ea := edgeHere a
  have eb : has (row a) (col b)=true := by simpa only [ab] using edgeHere b
  by_cases pi : col i=hole ∨ col j=hole
  · by_cases pa : col a=hole ∨ col b=hole
    · have atI : has (row i) hole=true := pi.elim (fun e => e ▸ ei) (fun e => e ▸ ej)
      have atA : has (row a) hole=true := pa.elim (fun e => e ▸ ea) (fun e => e ▸ eb)
      by_cases ip : col i=hole
      · have jp : col j ≠ hole := by intro h; exact dif (ip.trans h.symm)
        exact common _ _ _ _ ej atI (forced m fj fa.2 jp) atA jp
      · exact common _ _ _ _ ei atI (forced m fi fa.2 ip) atA ip
    · have na : col a≠hole := fun e => pa (Or.inl e)
      have nb : col b≠hole := fun e => pa (Or.inr e)
      exact common _ _ _ _ (forced m fa fi.2 na) (forced m fb fi.2 nb) ea eb dif2
  · have ni : col i≠hole := fun e => pi (Or.inl e)
    have nj : col j≠hole := fun e => pi (Or.inr e)
    exact common _ _ _ _ ei ej (forced m fi fa.2 ni) (forced m fj fa.2 nj) dif

def palette (c : F → F) : Finset F := univ.image c
theorem recolorCost (c : F → F) (a b : F) :
    (palette c).card ≤ (palette (fun i => if c i=b then a else c i)).card+1 := by
  classical
  let newColor := fun i => if c i=b then a else c i
  have sub : (palette c).erase b ⊆ palette newColor := by
    intro w hw
    obtain ⟨ne,wp⟩ := mem_erase.mp hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp wp
    exact mem_image.mpr ⟨i,mem_univ i,by simp [newColor,ne]⟩
  have le := card_le_card sub
  by_cases h : b∈palette c
  · have er := card_erase_add_one h
    change (palette c).card ≤ (palette newColor).card+1
    omega
  · rw [erase_eq_of_notMem h] at le
    exact Nat.le.step le

theorem chooseColors (c : F → F) (u v : Signal) (good : mono (join u v))
    (uu : uniform c u) (vv : uniform c v) :
    ∃ c' : F → F, uniform c' (join u v) ∧
        (∀ a b,c a=c b → c' a=c' b) ∧ (palette c).card≤(palette c').card+1 := by
  classical
  by_cases old : uniform c (join u v)
  · exact ⟨c,old,fun _ _ eq=>eq,Nat.le_succ _⟩
  unfold uniform at old
  push_neg at old
  obtain ⟨i,j,ij,fi,fj,ne⟩ := old
  have split (a : F) (fa : fires (join u v) a) : fires u a ∨ fires v a := by
    rcases fa with ⟨p,n⟩
    have pos : u (one (col a))=true ∨ v (one (col a))=true := by simpa [join] using p
    have neg : u (out (row a))=false ∧ v (out (row a))=false := by simpa [join] using n
    exact pos.elim (fun h => Or.inl ⟨h,neg.1⟩) (fun h => Or.inr ⟨h,neg.2⟩)
  have dich (a : F) (ar : row a=row i) (here : fires (join u v) a) : c a=c i ∨ c a=c j := by
    rcases split i fi with iu|iv <;> rcases split j fj with ju|jv
    · exact False.elim (ne (uu i j ij iu ju))
    · exact (split a here).elim (fun h=>Or.inl (uu a i ar h iu)) (fun h=>Or.inr (vv a j (ar.trans ij) h jv))
    · exact (split a here).elim (fun h=>Or.inr (uu a j (ar.trans ij) h ju)) (fun h=>Or.inl (vv a i ar h iv))
    · exact False.elim (ne (vv i j ij iv jv))
  let k := fun a : F => if c a=c j then c i else c a
  refine ⟨k,?_,?_,recolorCost c (c i) (c j)⟩
  · intro a b ab fa fb
    by_cases eq : a=b
    · rw [eq]
    have ar : row a=row i := (uniqueRow good ij ab (fun e=>ne (congrArg c e)) eq fi fj fa fb).symm
    have collapse (a : F) (z : c a=c i ∨ c a=c j) : k a=c i := by
      rcases z with z|z <;> simp [k,z]
    exact (collapse a (dich a ar fa)).trans (collapse b (dich b (ab.symm.trans ar) fb)).symm
  · intro a b eq
    simp only [k,eq]

inductive Built : List Signal → Nat → Prop
  | start : Built ((fun _ => true) :: ((Finset.univ : Finset P).toList.map raw)) 0
  | flat {bank n} (old : Built bank n) (v : Signal) (flatOn : ∃ b : Bool, ∀ x : X, x hole=false → v x=b) :
      Built (v::bank) n
  | addAnd {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (meet u v :: bank) n
  | addOr {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (join u v :: bank) (n+1)

theorem account {bank n} (built : Built bank n) :
    (∀ v∈bank,mono v) ∧ ∃ c : F→F,(∀ v∈bank,uniform c v) ∧ 95≤(palette c).card+n := by
  induction built with
  | start =>
    constructor
    · intro v h
      rcases List.mem_cons.mp h with rfl|hh
      · intro x y _ _ le val
        rfl
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hh
        intro x y _ _ le val
        exact le q val
    · refine ⟨id,?_,by simp [palette]⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hh
      · intro i j eq fi fj
        exact Bool.noConfusion fi.2
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hh
        intro i j r fi fj
        have a : q=col i := by simpa [raw,one] using fi.1
        have b : q=col j := by simpa [raw,one] using fj.1
        exact flags i j r (a.symm.trans b)
  | @flat bank n old v flatOn ih =>
    obtain ⟨mons,c,valid,num⟩ := ih
    obtain ⟨b,flat⟩ := flatOn
    have mon : mono v := by
      intro x y hx hy _ z
      exact (flat y hy).trans ((flat x hx).symm.trans z)
    refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun eq => by simpa only [eq] using mon) (mons w),c,?_,num⟩
    intro w hw
    rcases List.mem_cons.mp hw with eq|prior
    · subst w
      have pin (i : F) (ff : fires v i) : col i=hole := by
        by_contra ne
        have x : one (col i) hole=false := by simp [one,Ne.symm ne]
        have y : out (row i) hole=false := by simp [out]
        have impossible := ff.1.symm.trans ((flat _ x).trans ((flat _ y).symm.trans ff.2))
        contradiction
      intro i j r fi fj
      exact congrArg c (flags i j r ((pin i fi).trans (pin j fj).symm))
    · exact valid w prior
  | @addAnd bank n prev u v hu hv ih =>
    obtain ⟨mons,c,valid,num⟩ := ih
    have mg : mono (meet u v) := by
      intro x y hx hy le z
      have p : u x=true ∧ v x=true := by simpa [meet] using z
      simp [meet,mons u hu x y hx hy le p.1,mons v hv x y hx hy le p.2]
    refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun eq => by simpa only [eq] using mg) (mons w),c,?_,num⟩
    intro w hw
    rcases List.mem_cons.mp hw with eq|old
    · subst w
      intro i j same fi fj
      have pi : u (one (col i))=true ∧ v (one (col i))=true := by simpa [meet] using fi.1
      have pj : u (one (col j))=true ∧ v (one (col j))=true := by simpa [meet] using fj.1
      have bad : u (out (row i))=false ∨ v (out (row i))=false := by
        cases h : u (out (row i)) with
        | false => exact Or.inl rfl
        | true => exact Or.inr (by simpa [meet,h] using fi.2)
      rcases bad with bad|bad
      · exact valid u hu i j same ⟨pi.1,bad⟩ ⟨pj.1,by simpa only [← same] using bad⟩
      · exact valid v hv i j same ⟨pi.2,bad⟩ ⟨pj.2,by simpa only [← same] using bad⟩
    · exact valid w old
  | @addOr bank n prev u v hu hv ih =>
    obtain ⟨mons,c,valid,num⟩ := ih
    have mg : mono (join u v) := by
      intro x y hx hy le z
      have p : u x=true ∨ v x=true := by simpa [join] using z
      rcases p with h|h
      · simp [join,mons u hu x y hx hy le h]
      · simp [join,mons v hv x y hx hy le h]
    obtain ⟨d,fresh,less,count⟩ := chooseColors c u v mg (valid u hu) (valid v hv)
    refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun eq => by simpa only [eq] using mg) (mons w),d,?_,by omega⟩
    intro w hw
    rcases List.mem_cons.mp hw with eq|old
    · simpa only [eq] using fresh
    · intro i j r a b
      exact less i j (valid w old i j r a b)


theorem routed {k n : Nat} {bank : List Signal} (built : Built bank n)
    (owner : F → Fin k) (port : Fin k → Signal) (avail : ∀ i, port i ∈ bank)
    (center : ∀ i j, owner i = owner j → row i = row j)
    (signal : ∀ i, fires (port (owner i)) i) : 95 ≤ k+n := by
  classical
  obtain ⟨_,color,uniformity,price⟩ := account built
  have same (i j : F) (eq : owner i = owner j) : color i = color j :=
    uniformity _ (avail (owner i)) i j (center i j eq) (signal i) (by simpa only [eq] using signal j)
  let pick (q : Fin k) : F := if h : ∃ i, owner i=q then Classical.choose h else 0
  have image : palette color ⊆ (univ : Finset (Fin k)).image (fun q => color (pick q)) := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    have here : ∃ j, owner j = owner i := ⟨i,rfl⟩
    have own : owner (pick (owner i)) = owner i := by
      simp only [pick,dif_pos here]; exact Classical.choose_spec here
    exact mem_image.mpr ⟨owner i,mem_univ _,same _ _ own⟩
  have upper := (card_le_card image).trans Finset.card_image_le
  simp only [card_univ,Fintype.card_fin] at upper
  omega

end PEqualNP.Outside.L_meta_9838.FreeRail


namespace PEqualNP.Outside.L_meta_9838.SentinelBank
open scoped BigOperators
abbrev V := Fin 20
abbrev Cell := V × V
def masks : Array Nat := #[131233,262466,524934,1293,2584,5170,10340,20680,41360,82720,165440,330880,661760,274945,549888,51203,102404,204810,409620,819240]
def nb (r : V) : Finset V := Finset.univ.filter fun c => (masks[r.val]!).testBit c.val
def cells : Finset Cell := Finset.univ.filter fun e => e.2 ∈ nb e.1
def mate (r : V) : V := ![7,6,19,0,4,5,2,12,8,14,17,10,11,9,13,1,15,16,18,3] r
theorem card95 : cells.card = 95 := by decide +kernel
theorem mate_ok : ∀ r, mate r ∈ nb r := by decide +kernel
theorem mate_inj : Function.Injective mate := by
  have h : ∀ r s, mate r = mate s → r = s := by decide +kernel
  exact fun _ _ => h _ _
set_option maxHeartbeats 1000000 in
theorem linear : ∀ r s : V, r ≠ s → ((nb r) ∩ (nb s)).card ≤ 1 := by decide +kernel


end PEqualNP.Outside.L_meta_9838.SentinelBank

namespace PEqualNP.Outside.L_meta_9838.CoefficientRail
open FreeRail SentinelBank Finset

noncomputable def idx : F ≃ ↥cells := Fintype.equivOfCardEq (by simp [card95])
noncomputable def rr (i : F) : V := (idx i).val.1
noncomputable def cc (i : F) : V := (idx i).val.2
theorem flag (i : F) : cc i ∈ nb (rr i) := (mem_filter.mp (idx i).property).2
noncomputable def world (a : V) : Layout where
  hole := a
  row := rr
  col := cc
  has := fun r c => decide (c∈nb r)
  flags := fun i j h1 h2 => idx.injective (Subtype.ext (Prod.ext h1 h2))
  edgeHere := fun i => decide_eq_true (flag i)
  common := by
    intro r s c d rc rd sc sd diff
    by_contra ne
    have h := card_le_one.mp (linear r s ne) c
      (mem_inter.mpr ⟨of_decide_eq_true rc,of_decide_eq_true sc⟩) d
      (mem_inter.mpr ⟨of_decide_eq_true rd,of_decide_eq_true sd⟩)
    exact diff h

def sumRow (r : V) : Signal := fun x => decide (∃ c∈nb r, x c = true)

theorem coefficientPrice (a : V) {bank : List Signal} {n : Nat}
    (built : @Built (world a) bank n) (exposed : ∀ r, sumRow r ∈ bank) : 75 ≤ n := by
  letI : Layout := world a
  have fire (i : F) : fires (sumRow (rr i)) i := by
    constructor
    · apply decide_eq_true
      exact ⟨cc i,flag i,by simp [one,world]⟩
    · apply decide_eq_false
      rintro ⟨c,hc,hit⟩
      change ((c != a) && !decide (c∈nb (rr i))) = true at hit
      simp [hc] at hit
  have paid := routed built rr sumRow exposed (fun _ _ eq => eq) fire
  omega

end PEqualNP.Outside.L_meta_9838.CoefficientRail

namespace PEqualNP.Outside.L_meta_9838.WireRail
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity FreeRail CoefficientRail SentinelBank

def zero : Signal := fun _ => false
def initial : List Signal := List.ofFn raw
def node (w : List Signal) (g : Gate) : Signal :=
  fun x => g.op.eval (g.inputs.map fun i => (w.getD i zero) x)
def wireStep (w : List Signal) (g : Gate) := w ++ [node w g]
def run (gs : List Gate) (w : List Signal) := gs.foldl wireStep w
def slack (g : Gate) : Nat := match g.op with | .or => 1 | _ => 0
def flat (a : V) (s : Signal) := ∃ b : Bool, ∀ x : X, x a=false → s x=b
def aligned (a : V) (w : List Signal) : List Gate → Prop
  | [] => True
  | g::gs => (g.op=.not → flat a (node w g)) ∧ aligned a (wireStep w g) gs

theorem lookup (w bs : List Signal) (hz : zero ∈ bs) (sb : w ⊆ bs) (i : Nat) : w.getD i zero ∈ bs := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact hz
  | some v => exact sb (List.mem_of_getElem? h)

theorem read_eval (w : List Signal) (x : X) (i : Nat) :
    (w.map (fun s => s x)).getD i false = (w.getD i zero) x := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[i]? <;> rfl

theorem run_eval (gs : List Gate) (w : List Signal) (x : X) :
    (run gs w).map (fun s => s x) =
      gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) (w.map fun s => s x) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (wireStep w g)).map (fun s => s x) = _
    rw [ih]
    simp only [wireStep,List.map_append,List.map_cons,List.map_nil,node,List.foldl_cons,read_eval]

theorem actual (C : Circuit) (x : X) (i : Nat) :
    (C.wires (List.ofFn x)).getD i false = ((run C.gates initial).getD i zero) x := by
  have init : initial.map (fun s => s x) = List.ofFn x := by
    simp [initial,List.map_ofFn,Function.comp_def,raw]
  rw [← read_eval,run_eval,init] <;> rfl

def good (g : Gate) := (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length ≤ 2

theorem shape (xs : List Nat) (h : xs.length ≤ 2) :
    xs=[] ∨ (∃ i, xs=[i]) ∨ ∃ i j, xs=[i,j] := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons i ys =>
    cases ys with
    | nil => exact Or.inr (Or.inl ⟨i,rfl⟩)
    | cons j zs =>
      have e : zs=[] := by
        cases zs with
        | nil => rfl
        | cons k ks => simp at h
      subst zs
      exact Or.inr (Or.inr ⟨i,j,rfl⟩)

theorem oneGate (a : V) (w bs : List Signal) (n : Nat) (built : @Built (world a) bs n)
    (hz : zero∈bs) (ht : (fun _ : X => true)∈bs) (sub : w ⊆ bs)
    (g : Gate) (leg : good g) (inv : g.op=.not → flat a (node w g)) :
    ∃ (st : List Signal) p, @Built (world a) st p ∧ p ≤ n+slack g ∧ bs ⊆ st ∧ node w g ∈ st := by
  letI : Layout := world a
  have old (v : Signal) (hv : v∈bs) (eq : node w g=v) :
      ∃ (st : List Signal) p, Built st p ∧ p ≤ n+slack g ∧ bs ⊆ st ∧ node w g∈st :=
    ⟨bs,n,built,Nat.le_add_right _ _,(fun _ h => h),eq ▸ hv⟩
  have pin (i : Nat) := lookup w bs hz sub i
  obtain ⟨op,len⟩ := leg
  rcases op with ha | ho | hn
  · rcases shape _ len with e|⟨i,e⟩|⟨i,j,e⟩
    · exact old _ ht (by funext x; simp [node,ha,e,GateOp.eval])
    · exact old _ (pin i) (by funext x; simp [node,ha,e,GateOp.eval])
    · let v := meet (w.getD i zero) (w.getD j zero)
      have eq : node w g=v := by funext x; simp [node,v,meet,ha,e,GateOp.eval]
      refine ⟨v::bs,n,Built.addAnd built (pin i) (pin j),by omega,?_,?_⟩
      · intro q h; exact List.mem_cons_of_mem _ h
      · rw [eq]; exact List.mem_cons_self ..
  · rcases shape _ len with e|⟨i,e⟩|⟨i,j,e⟩
    · exact old _ hz (by funext x; simp [node,zero,ho,e,GateOp.eval])
    · exact old _ (pin i) (by funext x; simp [node,ho,e,GateOp.eval])
    · let v := join (w.getD i zero) (w.getD j zero)
      have eq : node w g=v := by funext x; simp [node,v,join,ho,e,GateOp.eval]
      refine ⟨v::bs,n+1,Built.addOr built (pin i) (pin j),by simp [slack,ho],?_,?_⟩
      · intro q h; exact List.mem_cons_of_mem _ h
      · rw [eq]; exact List.mem_cons_self ..
  · refine ⟨node w g::bs,n,Built.flat built _ (inv hn),by omega,?_,List.mem_cons_self ..⟩
    intro q h; exact List.mem_cons_of_mem _ h

theorem compile (a : V) (gs : List Gate) (w bs : List Signal) (n : Nat) (base : @Built (world a) bs n)
    (hz : zero∈bs) (ht : (fun _ : X => true)∈bs) (sb : w ⊆ bs)
    (legal : ∀ g∈gs, good g) (admitNeg : aligned a w gs) :
    ∃ st p, @Built (world a) st p ∧ p ≤ n+(gs.map slack).sum ∧ zero∈st ∧ run gs w ⊆ st := by
  induction gs generalizing w bs n with
  | nil => exact ⟨bs,n,base,by simp,hz,sb⟩
  | cons g gs ih =>
    obtain ⟨fresh,k,bk,price,incl,atEnd⟩ := oneGate a w bs n base hz ht sb g (legal g (by simp)) admitNeg.1
    have incl' : wireStep w g ⊆ fresh := by
      intro q h
      rcases List.mem_append.mp h with h|h
      · exact incl (sb h)
      · exact (List.mem_singleton.mp h).symm ▸ atEnd
    obtain ⟨st,p,ok,bound,z,done⟩ := ih (wireStep w g) fresh k bk (incl hz) (incl ht) incl'
      (fun h m => legal h (List.mem_cons_of_mem _ m)) admitNeg.2
    exact ⟨st,p,ok,by simp only [List.map_cons,List.sum_cons]; omega,z,done⟩

theorem literalPrice (a : V) (C : Circuit) (fan : FanInTwo C) (neg : aligned a initial C.gates)
    (expose : ∀ r : V, ∃ i, ∀ x : X, (C.wires (List.ofFn x)).getD i false = sumRow r x) :
    75 ≤ (C.gates.map slack).sum := by
  letI : Layout := world a
  let bs : List Signal := zero :: (fun _ : X => true) :: (Finset.univ : Finset P).toList.map raw
  have base : Built bs 0 := Built.flat Built.start zero ⟨false,fun _ _ => rfl⟩
  have incl : initial ⊆ bs := by
    intro q h
    obtain ⟨v,rfl⟩ := List.mem_ofFn.mp h
    simp [bs]
  have leg (g : Gate) (m : g ∈ C.gates) : good g := by
    obtain ⟨op,k⟩ := fan g m
    exact ⟨by simpa using op,k⟩
  obtain ⟨st,p,ok,hp,hz,hs⟩ := compile a C.gates initial bs 0 base (by simp [bs]) (by simp [bs]) incl leg neg
  have exposed (r : V) : sumRow r ∈ st := by
    obtain ⟨i,hi⟩ := expose r
    have eq : (run C.gates initial).getD i zero = sumRow r := by
      funext x
      exact (actual C x i).symm.trans (hi x)
    rw [←eq]
    exact lookup _ st hz hs i
  have price := coefficientPrice a ok exposed
  omega

end PEqualNP.Outside.L_meta_9838.WireRail
