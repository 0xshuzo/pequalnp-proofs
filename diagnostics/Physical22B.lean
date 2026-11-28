import PEqualNP.Defs
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

namespace PEqualNP.Outside.Feature9743.SentinelBank
open scoped BigOperators
abbrev V := Fin 21
abbrev Cell := V × V
def masks : Array Nat := #[1179808,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
def nb (r : V) : Finset V := Finset.univ.filter fun c => (masks[r.val]!).testBit c.val
def cells : Finset Cell := Finset.univ.filter fun e => e.2 ∈ nb e.1
def mate (r : V) : V := r+5
theorem card19 : cells.card = 104 := by decide +kernel
theorem mate_ok : ∀ r, mate r ∈ nb r := by decide +kernel
theorem mate_inj : Function.Injective mate := by
  have h : ∀ r s, mate r = mate s → r = s := by decide +kernel
  exact fun _ _ => h _ _
set_option maxHeartbeats 4000000 in
theorem linear : ∀ r s : V, r ≠ s → ((nb r) ∩ (nb s)).card ≤ 1 := by decide +kernel

def active {k : Nat} (A B : Fin k → Finset V) (R C : Finset V) : Finset (Fin k) :=
  Finset.univ.filter fun j => (A j ∩ R).Nonempty ∧ (B j ∩ C).Nonempty
def target (R C : Finset V) := ∃ r ∈ R, ∃ c ∈ C, c ∈ nb r

theorem rowWitness {k : Nat} (A B : Fin k → Finset V) (decoder : Finset (Fin k) → Prop)
    (mono : ∀ S T, S ⊆ T → decoder S → decoder T)
    (computes : ∀ R C, decoder (active A B R C) ↔ target R C)
    (r c : V) (edge : c ∈ nb r) :
    ∃ i : Fin k, r ∈ A i ∧ c ∈ B i ∧ B i ⊆ nb r := by
  classical
  by_contra fail
  let Z := Finset.univ \ nb r
  have sep : active A B {r} {c} ⊆ active A B {r} Z := by
    intro i hi
    have singleton {X : Finset V} {v : V} (n : (X ∩ {v}).Nonempty) : v ∈ X := by
      obtain ⟨u,hu⟩ := n
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hu
      exact (Finset.mem_singleton.mp h2) ▸ h1
    have f := (Finset.mem_filter.mp hi).2
    have hh : r ∈ A i ∧ c ∈ B i := ⟨singleton f.1,singleton f.2⟩
    have no : ¬ B i ⊆ nb r := fun sub => fail ⟨i,hh.1,hh.2,sub⟩
    obtain ⟨v,vin,vout⟩ := Finset.not_subset.mp no
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,⟨r,by simp [hh.1]⟩,⟨v,by simp [Z,vin,vout]⟩⟩
  have yes : decoder (active A B {r} {c}) :=
    (computes _ _).mpr ⟨r,by simp,c,by simp,edge⟩
  obtain ⟨u,hu,v,hv,h⟩ := (computes _ _).mp (mono _ _ sep yes)
  have ur : u = r := Finset.mem_singleton.mp hu
  subst u
  exact (Finset.mem_sdiff.mp hv).2 h

def clean (A B : Finset V) := A.filter fun r => B ⊆ nb r
def marked (A B : Finset V) := (clean A B).filter fun r => mate r ∈ B

theorem cutCost (A B : Finset V) :
    ((clean A B).product B).card + (marked A B).card ≤ A.card + B.card := by
  classical
  have subA : clean A B ⊆ A := Finset.filter_subset _ _
  have subM : marked A B ⊆ clean A B := Finset.filter_subset _ _
  have markA := Finset.card_le_card (subM.trans subA)
  have markB : (marked A B).card ≤ B.card := by
    have img : (marked A B).image mate ⊆ B := by
      intro v hv
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hr).2
    have h := Finset.card_le_card img
    rwa [Finset.card_image_of_injective _ mate_inj] at h
  have pc : ((clean A B).product B).card = (clean A B).card * B.card := Finset.card_product _ _
  rw [pc]
  by_cases small : B.card ≤ 1
  · have m := Nat.mul_le_mul_left (clean A B).card small
    have ca := Finset.card_le_card subA
    simp only [Nat.mul_one] at m
    omega
  · have one : (clean A B).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro r hr s hs
      by_contra different
      have bound := linear r s different
      have sub : B ⊆ nb r ∩ nb s := by
        intro c hc
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2 hc,(Finset.mem_filter.mp hs).2 hc⟩
      have := Finset.card_le_card sub
      omega
    have m := Nat.mul_le_mul_right B.card one
    simp only [Nat.one_mul] at m
    omega

theorem boxEndpointFloor {k : Nat} (A B : Fin k → Finset V) (decoder : Finset (Fin k) → Prop)
    (mono : ∀ S T, S ⊆ T → decoder S → decoder T)
    (computes : ∀ R C, decoder (active A B R C) ↔ target R C) :
    125 ≤ ∑ i, ((A i).card + (B i).card) := by
  classical
  have cover : cells ⊆ Finset.univ.biUnion (fun i => (clean (A i) (B i)).product (B i)) := by
    rintro ⟨r,c⟩ he
    have edge : c ∈ nb r := (Finset.mem_filter.mp he).2
    obtain ⟨i,ha,hb,cl⟩ := rowWitness A B decoder mono computes r c edge
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha,cl⟩,hb⟩⟩
  have marks : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion (fun i => marked (A i) (B i)) := by
    intro r _
    obtain ⟨i,ha,hb,cl⟩ := rowWitness A B decoder mono computes r (mate r) (mate_ok r)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,cl⟩,hb⟩⟩
  have e := (Finset.card_le_card cover).trans (Finset.card_biUnion_le)
  have m := (Finset.card_le_card marks).trans (Finset.card_biUnion_le)
  have add := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => cutCost (A i) (B i))
  rw [card19] at e
  change 21 ≤ _ at m
  rw [Finset.sum_add_distrib] at add
  omega
end PEqualNP.Outside.Feature9743.SentinelBank

namespace PEqualNP.Outside.Feature9743.ColorCapacity
open Finset
abbrev P := Bool × Fin 21
abbrev F := Fin 104
abbrev X := P → Bool
abbrev Signal := X → Bool
class Layout where
  row : F → P
  col : F → P
  has : P → P → Bool
  flags : ∀ i j,row i=row j → col i=col j → i=j
  edgeHere : ∀ i, has (row i) (col i) = true
  common : ∀ p q a b,has p a=true → has p b=true → has q a=true → has q b=true → a≠b → p=q
variable [Layout]
open Layout
def out (p : P) : X := fun j => !(has p j)
def one (q : P) : X := fun j => decide (j=q)
def fires (v : Signal) (i : F) := v (one (col i)) = true ∧ v (out (row i)) = false
def mono (v : Signal) := ∀ x y : X,(∀ q,x q=true → y q=true) → v x=true → v y=true
def raw (q : P) : Signal := fun x => x q
def meet (u v : Signal) : Signal := fun x => u x && v x
def join (u v : Signal) : Signal := fun x => u x || v x




theorem forced {v : Signal} (m : mono v) {i : F} (hi : fires v i) {r : P}
    (off : v (out r)=false) : has r (col i)=true := by
  by_contra ne
  have ex : out r (col i)=true := by simpa [out] using ne
  have sub : ∀ q,one (col i) q=true → out r q=true := by
    intro q eq
    have qeq : q=col i := by simpa [one] using eq
    simpa [qeq] using ex
  have yes := m _ _ sub hi.1
  rw [off] at yes
  contradiction

def uniform (c : F → F) (v : Signal) :=
  ∀ i j,row i=row j → fires v i → fires v j → c i=c j

theorem uniqueRow {v : Signal} (m : mono v) {i j a b : F}
    (ij : row i=row j) (ab : row a=row b) (hij : i≠j) (hab : a≠b)
    (fi : fires v i) (fj : fires v j) (fa : fires v a) (fb : fires v b) : row i=row a := by
  have dif : col i ≠ col j := fun e => hij (flags i j ij e)
  exact common _ _ _ _ (edgeHere i) (by simpa only [ij] using edgeHere j)
    (forced m fi fa.2) (forced m fj fa.2) dif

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
  | addAnd {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (meet u v :: bank) n
  | addOr {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (join u v :: bank) (n+1)

theorem account {bank n} (built : Built bank n) :
    (∀ v∈bank,mono v) ∧ ∃ c : F→F,(∀ v∈bank,uniform c v) ∧ 104≤(palette c).card+n := by
  induction built with
  | start =>
    constructor
    · intro v h
      rcases List.mem_cons.mp h with rfl|hh
      · intro x y le val
        rfl
      · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hh
        intro x y le val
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
  | @addAnd bank n prev u v hu hv ih =>
    obtain ⟨mons,c,valid,num⟩ := ih
    have mg : mono (meet u v) := by
      intro x y le z
      have p : u x=true ∧ v x=true := by simpa [meet] using z
      simp [meet,mons u hu x y le p.1,mons v hv x y le p.2]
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
      intro x y le z
      have p : u x=true ∨ v x=true := by simpa [join] using z
      rcases p with h|h
      · simp [join,mons u hu x y le h]
      · simp [join,mons v hv x y le h]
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
    (signal : ∀ i, fires (port (owner i)) i) : 104 ≤ k+n := by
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
end PEqualNP.Outside.Feature9743.ColorCapacity

namespace PEqualNP.Outside.Feature9743.AnyBank
open SentinelBank
theorem edgeFeature {k : Nat} (N : V → Finset V) (A B : Fin k → Finset V) (decode : Finset (Fin k) → Prop)
    (computes : ∀ R C, decode (active A B R C) ↔ (∃ r∈R, ∃ c∈C, c∈N r))
    (r c : V) (edge : c∈N r) : ∃ i, r∈A i ∧ c∈B i ∧ B i ⊆ N r := by
  classical
  let Z := Finset.univ \ N r
  have pos : decode (active A B {r} (insert c Z)) :=
    (computes _ _).mpr ⟨r,by simp,c,Finset.mem_insert_self _ _,edge⟩
  have neg : ¬decode (active A B {r} Z) := by
    intro hyp
    obtain ⟨u,hu,v,hv,inc⟩ := (computes _ _).mp hyp
    have eq : u = r := Finset.mem_singleton.mp hu
    exact (Finset.mem_sdiff.mp hv).2 (eq ▸ inc)
  have sub : active A B {r} Z ⊆ active A B {r} (insert c Z) := by
    intro i hi
    obtain ⟨hr,w,hw⟩ := (Finset.mem_filter.mp hi).2
    have ⟨wb,wz⟩ := Finset.mem_inter.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr,
      ⟨w,Finset.mem_inter.mpr ⟨wb,Finset.mem_insert_of_mem wz⟩⟩⟩
  have diff : ¬active A B {r} (insert c Z) ⊆ active A B {r} Z := by
    intro rev
    exact neg (Finset.Subset.antisymm rev sub ▸ pos)
  obtain ⟨i,ip,im⟩ := Finset.not_subset.mp diff
  obtain ⟨⟨u,hu⟩,v,hv⟩ := (Finset.mem_filter.mp ip).2
  have ⟨ua,ur⟩ := Finset.mem_inter.mp hu
  have ⟨vb,vc⟩ := Finset.mem_inter.mp hv
  have ha : r∈A i := (Finset.mem_singleton.mp ur) ▸ ua
  have all : B i ⊆ N r := by
    intro w wb
    by_contra wn
    have wz : w∈Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,wn⟩
    exact im (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨u,hu⟩,⟨w,Finset.mem_inter.mpr ⟨wb,wz⟩⟩⟩)
  have eq : v = c := (Finset.mem_insert.mp vc).resolve_right
    (fun vz => (Finset.mem_sdiff.mp vz).2 (all vb))
  exact ⟨i,ha,eq ▸ vb,all⟩
end PEqualNP.Outside.Feature9743.AnyBank

namespace PEqualNP.Outside.Feature9743.SharedRoute
open SentinelBank ColorCapacity AnyBank
noncomputable def idx : F ≃ ↥cells := Fintype.equivOfCardEq (by simp [card19])
noncomputable def rr (i : F) : V := (idx i).val.1
noncomputable def cc (i : F) : V := (idx i).val.2
theorem onEdge (i : F) : cc i ∈ nb (rr i) := (Finset.mem_filter.mp (idx i).property).2
theorem distinct (i j : F) (a : rr i = rr j) (b : cc i = cc j) : i=j :=
  idx.injective (Subtype.ext (Prod.ext a b))
theorem rect {p q a b : V} (pa : a ∈ nb p) (pb : b ∈ nb p)
    (qa : a ∈ nb q) (qb : b ∈ nb q) : p=q ∨ a=b := by
  by_cases eq : p=q
  · exact Or.inl eq
  · exact Or.inr (Finset.card_le_one.mp (linear p q eq) a (Finset.mem_inter.mpr ⟨pa,qa⟩)
      b (Finset.mem_inter.mpr ⟨pb,qb⟩))
def rel (p q : P) : Bool := (p.1 == q.1) &&
  (if p.1 then decide (p.2 ∈ nb q.2) else decide (q.2 ∈ nb p.2))
noncomputable def sr (m : F → Bool) (i : F) : P :=
  if m i then (true,cc i) else (false,rr i)
noncomputable def sc (m : F → Bool) (i : F) : P :=
  if m i then (true,rr i) else (false,cc i)
theorem relationLinear (u v x y : P) (ux : rel u x=true) (uy : rel u y=true)
    (vx : rel v x=true) (vy : rel v y=true) (ne : x≠y) : u=v := by
  obtain ⟨u,p⟩ := u
  obtain ⟨v,q⟩ := v
  obtain ⟨x,a⟩ := x
  obtain ⟨y,b⟩ := y
  cases u <;> cases v <;> cases x <;> cases y <;> simp_all [rel]
  · exact (rect ux uy vx vy).resolve_right ne
  · exact (rect ux vx uy vy).resolve_left ne
noncomputable def orient (m : F→Bool) : Layout where
  row := sr m
  col := sc m
  has := rel
  flags := by
    intro i j R C
    cases hi : m i <;> cases hj : m j <;> simp_all [sr,sc]
    · exact distinct i j R C
    · exact distinct i j C R
  edgeHere := by
    intro i
    cases e : m i <;> simp [sr,sc,e,rel,onEdge]
  common := relationLinear

theorem tiny {A B : Finset V} (multi : 1 < (clean A B).card) : B.card ≤ 1 := by
  by_contra large
  have one : (clean A B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    by_contra ne
    have small := linear r s ne
    have sub : B ⊆ nb r ∩ nb s := fun _ hc => Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hr).2 hc,(Finset.mem_filter.mp hs).2 hc⟩
    have := Finset.card_le_card sub
    omega
  omega
def shore (b : Bool) (S : Finset V) : Signal := fun x => decide (∃ v ∈ S, x (b,v) = true)
theorem shoreOn (b : Bool) {S : Finset V} {v : V} (hv : v∈S) :
    shore b S (one (b,v)) = true := by
  apply decide_eq_true
  exact ⟨v,hv,by simp [one]⟩
theorem shoreOff (b : Bool) {S : Finset V} (p : P)
    (all : ∀ v ∈ S, rel p (b,v) = true) : shore b S (fun q => !rel p q) = false := by
  apply decide_eq_false
  rintro ⟨v,hv,bad⟩
  simp [all v hv] at bad

theorem ports7 {k : Nat} (A B : Fin k → Finset V) (decoder : Finset (Fin k) → Prop)
    (computes : ∀ R C, decoder (active A B R C) ↔ target R C) : 21 ≤ k := by
  classical
  choose who ha hb hc using fun r => edgeFeature nb A B decoder computes r (mate r) (mate_ok r)
  have inj : Function.Injective who := by
    intro r s eq
    have hr : mate s ∈ B (who r) := eq.symm ▸ hb s
    have hs : mate r ∈ B (who s) := eq ▸ hb r
    rcases rect (hc r (hb r)) (hc r hr) (hc s hs) (hc s (hb s)) with e|e
    · exact e
    · exact mate_inj e
  simpa only [V,Fintype.card_fin] using (Fintype.card_le_of_injective who inj)

/-- A feature with a single column that cleanly represents multiple rows
    can be routed on the column side provided its complete row shore is safe. -/
theorem sharedEncoderCost {k n : Nat} (A B : Fin k → Finset V) (decode : Finset (Fin k) → Prop)
    (computes : ∀ R C, decode (active A B R C) ↔ target R C)
    (safe : ∀ j c, B j = {c} → 1 < (clean (A j) (B j)).card → ∀ r∈A j, c∈nb r)
    {bank : List Signal} (built : Built bank n)
    (rows : ∀ j, shore true (A j) ∈ bank) (cols : ∀ j, shore false (B j) ∈ bank) :
    104 ≤ k+n ∧ 124 ≤ k+k+n-1 := by
  classical
  choose own ha hb sub using fun i : F =>
    edgeFeature nb A B decode computes (rr i) (cc i) (onEdge i)
  let vertical (j : Fin k) : Bool := decide (1 < (clean (A j) (B j)).card)
  let mode (i : F) : Bool := vertical (own i)
  letI : Layout := orient mode
  let port (j : Fin k) : Signal := if vertical j then shore true (A j) else shore false (B j)
  have ac (i : F) : rr i ∈ clean (A (own i)) (B (own i)) := Finset.mem_filter.mpr ⟨ha i,sub i⟩
  have vs (j : Fin k) (h : vertical j=true) : 1 < (clean (A j) (B j)).card := of_decide_eq_true h
  have hs (j : Fin k) (h : vertical j=false) : (clean (A j) (B j)).card ≤ 1 := by
    have hx : ¬ 1 < (clean (A j) (B j)).card := of_decide_eq_false h
    omega
  have centers (i j : F) (eq : own i = own j) : sr mode i = sr mode j := by
    have mi : mode i = mode j := congrArg vertical eq
    cases vi : vertical (own i) with
    | true =>
      have vj : vertical (own j)=true := eq ▸ vi
      have b := Finset.card_le_one.mp (tiny (vs _ vi)) (cc i) (hb i) (cc j) (by simpa only [eq] using hb j)
      simp [sr,mode,vi,vj,b]
    | false =>
      have vj : vertical (own j)=false := eq ▸ vi
      have a := Finset.card_le_one.mp (hs _ vi) (rr i) (ac i) (rr j) (by simpa only [eq] using ac j)
      simp [sr,mode,vi,vj,a]
  have fire (i : F) : fires (port (own i)) i := by
    change port (own i) (one (sc mode i)) = true ∧
      port (own i) (fun q => !rel (sr mode i) q) = false
    cases vi : vertical (own i) with
    | false =>
      simp only [sc,sr,mode,port,vi,Bool.false_eq_true,ite_false]
      refine ⟨shoreOn false (hb i),shoreOff false _ ?_⟩
      intro v hv
      simpa [rel] using sub i hv
    | true =>
      simp only [sc,sr,mode,port,vi,ite_true]
      have singleton : B (own i) = {cc i} := by
        ext v
        constructor
        · intro hv
          exact Finset.mem_singleton.mpr (Finset.card_le_one.mp (tiny (vs _ vi)) _ hv _ (hb i))
        · intro hv
          simpa only [Finset.mem_singleton.mp hv] using hb i
      refine ⟨shoreOn true (ha i),shoreOff true _ ?_⟩
      intro v hv
      simpa [rel] using safe (own i) (cc i) singleton (vs _ vi) v hv
  have avail : ∀ j, port j ∈ bank := by
    intro j
    cases h : vertical j <;> simp [port,h,rows,cols]
  have budget := routed built own port avail centers fire
  have low := ports7 A B decode computes
  exact ⟨budget,by omega⟩
end PEqualNP.Outside.Feature9743.SharedRoute

namespace PEqualNP.Outside.Feature9743.Saturation
open SentinelBank AnyBank
def cn (c : V) : Finset V := Finset.univ.filter fun r => c ∈ nb r
theorem colWitness {k : Nat} (A B : Fin k → Finset V) (dec : Finset (Fin k) → Prop)
    (computes : ∀ R C, dec (active A B R C) ↔ target R C)
    (r c : V) (edge : c ∈ nb r) :
    ∃ i, r∈A i ∧ c∈B i ∧ A i ⊆ cn c := by
  classical
  have flip : ∀ C R, active B A C R = active A B R C := by
    intro C R
    ext j
    simp [active,and_comm]
  have other : ∀ C R, dec (active B A C R) ↔ (∃ c ∈ C, ∃ r ∈ R, r∈cn c) := by
    intro C R
    rw [flip,computes]
    constructor
    · rintro ⟨r,hr,c,hc,inc⟩
      exact ⟨c,hc,r,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc⟩⟩
    · rintro ⟨c,hc,r,hr,inc⟩
      exact ⟨r,hr,c,hc,(Finset.mem_filter.mp inc).2⟩
  obtain ⟨i,hc,hr,all⟩ := edgeFeature cn B A dec other c r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩)
  exact ⟨i,hr,hc,all⟩

theorem columnOwners {k : Nat} (A B : Fin k → Finset V) (dec : Finset (Fin k) → Prop)
    (computes : ∀ R C, dec (active A B R C) ↔ target R C) :
    ∃ who : V → Fin k, Function.Injective who ∧ ∀ r, r∈A (who r) ∧ mate r∈B (who r) ∧ A (who r) ⊆ cn (mate r) := by
  classical
  choose who ha hb cl using fun r => colWitness A B dec computes r (mate r) (mate_ok r)
  refine ⟨who,?_,fun r => ⟨ha r,hb r,cl r⟩⟩
  intro r s eq
  by_contra ne
  have cross (q p : V) (same : who q = who p) : mate p ∈ nb q :=
    (Finset.mem_filter.mp (cl p (same ▸ ha q))).2
  have both (r s : V) (same : who r = who s) : mate r ∈ nb r ∩ nb s :=
    Finset.mem_inter.mpr ⟨mate_ok r,cross s r same.symm⟩
  have swapped := both s r eq.symm
  have bs : mate s ∈ nb r ∩ nb s := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp swapped).2,(Finset.mem_inter.mp swapped).1⟩
  exact ne (mate_inj (Finset.card_le_one.mp (linear r s ne) _ (both r s eq) _ bs))

theorem saturated (A B : Fin 21 → Finset V) (dec : Finset (Fin 21) → Prop)
    (computes : ∀ R C, dec (active A B R C) ↔ target R C) :
    ∀ j c, B j={c} → ∀ r∈A j, c∈nb r := by
  obtain ⟨who,inj,owner⟩ := columnOwners A B dec computes
  have onto : Function.Surjective who := (Finite.injective_iff_surjective).mp inj
  intro j c sing r hr
  obtain ⟨q,rfl⟩ := onto j
  obtain ⟨_,hm,all⟩ := owner q
  have eq : mate q = c := Finset.mem_singleton.mp (sing ▸ hm)
  exact eq ▸ (Finset.mem_filter.mp (all hr)).2
open ColorCapacity SharedRoute

theorem sevenFeatureFloor (A B : Fin 21 → Finset V) (dec : Finset (Fin 21) → Prop)
    (computes : ∀ R C, dec (active A B R C) ↔ target R C)
    {bank : List Signal} {n : Nat} (built : Built bank n)
    (rows : ∀ j, shore true (A j) ∈ bank) (cols : ∀ j, shore false (B j) ∈ bank) :
    83 ≤ n := by
  have safe := saturated A B dec computes
  have cost := (sharedEncoderCost A B dec computes
    (fun j c one _ => safe j c one) built rows cols).1
  omega
end PEqualNP.Outside.Feature9743.Saturation

namespace PEqualNP.Outside.Feature9743.Ticket
open Finset
abbrev V := Fin 21
def board : Array Nat := #[1179808,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
def N (b : Bool) (r : V) : Finset V := univ.filter fun c =>
  if b then (board[c.val]!).testBit r.val else (board[r.val]!).testBit c.val
theorem symmetric (b : Bool) (r c : V) : c ∈ N b r ↔ r ∈ N (!b) c := by
  cases b <;> simp [N]
theorem degree : ∀ b r, (N b r).card ≤ 5 := by decide +kernel
theorem linear : ∀ b r s, r ≠ s → ((N b r) ∩ (N b s)).card ≤ 1 := by decide +kernel
def good (b : Bool) (A B : Finset V) : Prop := ∀ r ∈ A, B ⊆ N b r
noncomputable instance (b : Bool) (A B : Finset V) : Decidable (good b A B) := Classical.propDecidable _
def hit (b : Bool) (A B : Finset V) : Finset V :=
  if B.Nonempty then A.filter fun r => B ⊆ N b r else ∅
noncomputable def weight (b : Bool) (A B : Finset V) : Nat :=
  if good b A B then 1 else (hit b A B).card
theorem flipGood (b : Bool) {A B : Finset V} : good b A B ↔ good (!b) B A := by
  constructor
  · intro h c hc r hr
    exact (symmetric b r c).mp (h r hr hc)
  · intro h r hr c hc
    exact (symmetric b r c).mpr (h c hc hr)
theorem hit_mem {b A B r} (hB : B.Nonempty) :
    r ∈ hit b A B ↔ r ∈ A ∧ B ⊆ N b r := by simp [hit,hB]
theorem hitBound (b : Bool) (A B : Finset V) : (hit b A B).card ≤ 5 := by
  by_cases h : B.Nonempty
  · obtain ⟨c,hc⟩ := h
    have sub : hit b A B ⊆ N (!b) c := by
      intro r hr
      exact (symmetric b r c).mp (((hit_mem ⟨c,hc⟩).mp hr).2 hc)
    exact (card_le_card sub).trans (degree _ _)
  · simp [hit,h]
theorem singleOpp (b : Bool) (A B : Finset V) (two : 1 < (hit b A B).card) :
    ∃ c, B={c} := by
  by_cases nz : B.Nonempty
  · obtain ⟨c,hc⟩ := nz
    have small : B.card ≤ 1 := by
      by_contra more
      have sml : (hit b A B).card ≤ 1 := by
        apply card_le_one.mpr
        intro r hr s hs
        by_contra ne
        have sub : B ⊆ N b r ∩ N b s := fun _ h =>
          mem_inter.mpr ⟨((hit_mem ⟨c,hc⟩).mp hr).2 h,((hit_mem ⟨c,hc⟩).mp hs).2 h⟩
        exact more ((card_le_card sub).trans (linear _ _ _ ne))
      omega
    refine ⟨c,?_⟩
    ext d
    exact ⟨fun hd => mem_singleton.mpr (card_le_one.mp small _ hd _ hc),
      fun hd => (mem_singleton.mp hd) ▸ hc⟩
  · simp [hit,nz] at two
attribute [local irreducible] N board in
theorem highKills (b : Bool) (A B : Finset V) (two : 1 < weight b A B) :
    weight (!b) B A = 0 := by
  by_cases h : good b A B
  · simp only [weight,if_pos h] at two
    omega
  · have hg : ¬ good (!b) B A := fun hg => h ((flipGood b).mpr hg)
    have n : 1 < (hit b A B).card := by simpa only [weight,if_neg h] using two
    obtain ⟨c,rfl⟩ := singleOpp b A B n
    have empty : hit (!b) {c} A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      by_cases nz : A.Nonempty
      · obtain ⟨atc,sub⟩ := (hit_mem nz).mp hr
        have eq : r=c := mem_singleton.mp atc
        subst r
        apply hg
        intro q hq
        simpa only [mem_singleton.mp hq] using sub
      · simp [hit,nz] at hr
    simp [weight,hg,empty]
end PEqualNP.Outside.Feature9743.Ticket
namespace PEqualNP.Outside.Feature9743.TwoShore
open scoped BigOperators
open Finset SentinelBank ColorCapacity SharedRoute
noncomputable abbrev src (b : Bool) (i : F) : V := if b then cc i else rr i
noncomputable abbrev dst (b : Bool) (i : F) : V := if b then rr i else cc i
def first {k : Nat} (b : Bool) (A B : Fin k → Finset V) (j : Fin k) :=
  if b then B j else A j
def nextSet {k : Nat} (b : Bool) (A B : Fin k → Finset V) (j : Fin k) :=
  if b then A j else B j
theorem zeroBoard (r : V) : Ticket.N false r = nb r := rfl
theorem oneBoard (c : V) : Ticket.N true c = Saturation.cn c := by
  ext r
  simp [Ticket.N,Saturation.cn,nb,Ticket.board,masks]
theorem relView (b : Bool) (p q : V) :
    rel (b,p) (b,q) = true ↔ q ∈ Ticket.N b p := by
  cases b <;> simp [rel,Ticket.N,nb,Ticket.board,masks]
theorem sourceTicket {k} (A B : Fin k → Finset V) (dec : Finset (Fin k) → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ target R C) (b : Bool) (i : F) :
    ∃ j, src b i ∈ first b A B j ∧ dst b i ∈ nextSet b A B j ∧
      nextSet b A B j ⊆ Ticket.N b (src b i) := by
  cases b with
  | false =>
    simpa only [src,dst,first,nextSet,Bool.false_eq_true,ite_false,zeroBoard] using
      AnyBank.edgeFeature nb A B dec h (rr i) (cc i) (onEdge i)
  | true =>
    obtain ⟨j,a,c,sub⟩ := Saturation.colWitness A B dec h (rr i) (cc i) (onEdge i)
    exact ⟨j,c,a, by simpa only [src,nextSet,ite_true,oneBoard] using sub⟩

theorem paletteCover [Layout] {k n : Nat} {bank : List Signal} (built : Built bank n)
    (own : F → Fin k) (key : F → V) (keys : Fin k → Finset V)
    (hkey : ∀ i,key i ∈ keys (own i)) (port : Fin k → Signal)
    (avail : ∀ j, port j ∈ bank)
    (center : ∀ i j, own i=own j → key i=key j → Layout.row i=Layout.row j)
    (fire : ∀ i,fires (port (own i)) i) :
    104 ≤ (∑ j,(keys j).card) + n := by
  classical
  obtain ⟨_,col,uni,price⟩ := account built
  let paint (j : Fin k) (v : V) :=
    if h : ∃ i, own i=j ∧ key i=v then col (Classical.choose h) else 0
  have hue (i : F) : paint (own i) (key i) = col i := by
    have here : ∃ z, own z=own i ∧ key z=key i := ⟨i,rfl,rfl⟩
    simp only [paint,dif_pos here]
    obtain ⟨o,q⟩ := Classical.choose_spec here
    apply uni (port (own i)) (avail _) _ i (center _ i o q) _ (fire i)
    exact (congrArg (fun z => fires (port z) (Classical.choose here)) o).mp (fire _)
  have sub : palette col ⊆ univ.biUnion (fun j => (keys j).image (paint j)) := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨own i,mem_univ _,mem_image.mpr ⟨key i,hkey i,hue i⟩⟩
  have cnt := (card_le_card sub).trans (card_biUnion_le)
  have small : (∑ j, ((keys j).image (paint j)).card) ≤ ∑ j,(keys j).card :=
    sum_le_sum fun j _ => card_image_le
  omega

theorem fullTiny (b : Bool) (A B : Finset V) (g : Ticket.good b A B) (two : 1 < A.card) :
    B.card ≤ 1 := by
  by_cases h : B.Nonempty
  · have all : Ticket.hit b A B = A := by
      ext r
      exact ⟨fun m => ((Ticket.hit_mem h).mp m).1,fun m => (Ticket.hit_mem h).mpr ⟨m,g _ m⟩⟩
    obtain ⟨c,e⟩ := Ticket.singleOpp b A B (by simpa [all] using two)
    simp [e]
  · simp [not_nonempty_iff_eq_empty.mp h]

attribute [local irreducible] Ticket.N Ticket.board in
theorem directionCost {k n : Nat} (A B : Fin k → Finset V) (dec : Finset (Fin k) → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ target R C)
    {bank : List Signal} (built : Built bank n)
    (rows : ∀ j, shore true (A j) ∈ bank) (cols : ∀ j, shore false (B j) ∈ bank) (b : Bool) :
    104 ≤ (∑ j, Ticket.weight b (first b A B j) (nextSet b A B j)) + n := by
  classical
  let L := first b A B
  let R := nextSet b A B
  choose own ha hc safe using sourceTicket A B dec h b
  let clean (j : Fin k) := Ticket.good b (L j) (R j)
  let turn (j : Fin k) := decide (clean j ∧ 1 < (L j).card)
  let mode (i : F) := if turn (own i) then !b else b
  letI : Layout := orient mode
  let key (i : F) : V := if clean (own i) then 0 else src b i
  let keys (j : Fin k) : Finset V := if clean j then {0} else Ticket.hit b (L j) (R j)
  let port (j : Fin k) := if turn j then shore (!b) (L j) else shore b (R j)
  have st (i : F) : sr mode i =
      if turn (own i) then (!b,dst b i) else (b,src b i) := by
    cases b <;> cases z : turn (own i) <;> simp [sr,mode,src,dst,z]
  have en (i : F) : sc mode i =
      if turn (own i) then (!b,src b i) else (b,dst b i) := by
    cases b <;> cases z : turn (own i) <;> simp [sc,mode,src,dst,z]
  have hk (i : F) : key i ∈ keys (own i) := by
    by_cases g : clean (own i)
    · simp [key,keys,g]
    · simp only [key,keys,if_neg g]
      exact (Ticket.hit_mem ⟨_,hc i⟩).mpr ⟨ha i,safe i⟩
  have cen (i j : F) (ownEq : own i=own j) (keyEq : key i=key j) :
       sr mode i=sr mode j := by
    rw [st,st,ownEq]
    cases t : turn (own j) with
    | true =>
      obtain ⟨g,two⟩ := of_decide_eq_true (show decide (clean (own j) ∧ 1 < (L (own j)).card)=true from t)
      have same := card_le_one.mp (fullTiny b _ _ g two) _ (ownEq ▸ hc i) _ (hc j)
      simp only [ite_true,same]
    | false =>
      by_cases g : clean (own j)
      · have nt := of_decide_eq_false (show decide (clean (own j) ∧ 1 < (L (own j)).card)=false from t)
        have sm : (L (own j)).card ≤ 1 := by
          by_contra big
          exact nt ⟨g,by omega⟩
        have same := card_le_one.mp sm _ (ownEq ▸ ha i) _ (ha j)
        simp [same]
      · have eq : src b i=src b j := by simpa [key,ownEq,g] using keyEq
        simp [eq]
  have fire (i : F) : fires (port (own i)) i := by
    change port (own i) (one (sc mode i))=true ∧ port (own i) (fun q => !rel (sr mode i) q)=false
    rw [st,en]
    cases t : turn (own i) with
    | false =>
      simp only [port,t,Bool.false_eq_true,ite_false]
      refine ⟨shoreOn b (hc i),shoreOff b _ ?_⟩
      exact fun v hv => (relView _ _ _).mpr (safe i hv)
    | true =>
      have g := (of_decide_eq_true (show decide (clean (own i) ∧ 1 < (L (own i)).card)=true from t)).1
      simp only [port,t,ite_true]
      refine ⟨shoreOn (!b) (ha i),shoreOff (!b) _ ?_⟩
      intro v hv
      exact (relView _ _ _).mpr ((Ticket.symmetric b v (dst b i)).mp (g v hv (hc i)))
  have av (j : Fin k) : port j ∈ bank := by
    cases b <;> cases t : turn j <;> simp [port,t,L,R,first,nextSet,rows,cols]
  have cost := paletteCover built own key keys hk port av cen fire
  have size (j : Fin k) : (keys j).card = Ticket.weight b (L j) (R j) := by
    by_cases g : clean j
    · simp [keys,g,Ticket.weight,show Ticket.good b (L j) (R j) from g]
    · simp [keys,g,Ticket.weight,show ¬Ticket.good b (L j) (R j) from g]
  simpa only [size] using cost
end PEqualNP.Outside.Feature9743.TwoShore
namespace PEqualNP.Outside.Feature9743.TwoShore
open scoped BigOperators
open Finset SentinelBank ColorCapacity SharedRoute
attribute [local irreducible] Ticket.N Ticket.board in
theorem positiveWeight {b A B r c} (a : r∈A) (p : c∈B) (s : B ⊆ Ticket.N b r) :
    0 < Ticket.weight b A B := by
  by_cases g : Ticket.good b A B
  · simp [Ticket.weight,g]
  · simp only [Ticket.weight,if_neg g]
    exact Finset.card_pos.mpr ⟨r,(Ticket.hit_mem ⟨c,p⟩).mpr ⟨a,s⟩⟩

end PEqualNP.Outside.Feature9743.TwoShore
namespace PEqualNP.Outside.Shore9743
open Finset
abbrev V := Fin 21
def nb (p : V) : Finset V := univ.filter fun q => (#[1179808,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480][p.val]!).testBit q.val
def mate (p : V) : V := p+5
def back (p : V) : V := p-5
def step (c : V) : V := c+2
def visit : Nat → V → V
 | 0,c => c
 | n+1,c => step (visit n c)
theorem orbit : ∀ i j : V, ∃ n : V, visit n.val i=j := by decide +kernel
theorem inverse : ∀ c, mate (back c)=c := by decide +kernel
theorem inj : Function.Injective mate := by
  have h : ∀ x y, mate x=mate y → x=y := by decide +kernel
  exact fun _ _ e => h _ _ e
theorem edges : ∀ r, mate r ∈ nb r ∧ step (mate r) ∈ nb r := by decide +kernel
theorem minimumCover (rows cols : Finset V)
    (cover : ∀ r c, c∈nb r → r∈rows ∨ c∈cols)
    (budget : rows.card+cols.card≤21) (nonempty : cols.Nonempty) :
    cols=univ ∧ rows=∅ := by
  classical
  let S : Finset V := univ \ rows
  have sub : S.image mate ⊆ cols := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact (cover _ _ (edges r).1).resolve_left ((mem_sdiff.mp hr).2)
  have cardS : S.card+rows.card=21 := by
    simpa [S] using card_sdiff_add_card_eq_card (subset_univ rows)
  have eq : S.image mate=cols := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injective _ inj]
    omega
  have close (c : V) (hc : c∈cols) : step c∈cols := by
    rw [←eq] at hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact (cover _ _ (edges r).2).resolve_left ((mem_sdiff.mp hr).2)
  obtain ⟨seed,hs⟩ := nonempty
  have always (n : Nat) : visit n seed ∈ cols := by
    induction n with
    | zero => exact hs
    | succ n ih => exact close _ ih
  have full : cols=univ := by
    apply eq_univ_iff_forall.mpr
    intro c
    obtain ⟨n,e⟩ := orbit seed c
    exact e ▸ always n.val
  have count : cols.card=21 := by simp [full]
  exact ⟨full,card_eq_zero.mp (by omega)⟩
end PEqualNP.Outside.Shore9743
namespace PEqualNP.Outside.Shore9743
open Finset
def hood (b : Bool) (r : V) : Finset V :=
  if b then univ.filter fun c => r ∈ nb c else nb r
def M (b : Bool) (r : V) : V := if b then r-5 else r+5
def S (b : Bool) (r : V) : V := if b then r-2 else r+2
def walks (b : Bool) : Nat → V → V
 | 0,v => v
 | n+1,v => S b (walks b n v)
set_option maxHeartbeats 900000 in
theorem reaches : ∀ b r c, ∃ n : V, walks b n.val r=c := by decide +kernel
theorem neighbors : ∀ b r, M b r ∈ hood b r ∧ S b (M b r) ∈ hood b r := by decide +kernel
theorem mOnto : ∀ b c, ∃ r, M b r=c := by decide +kernel
theorem nocycle : ∀ b r s, r≠s → ((hood b r) ∩ (hood b s)).card ≤ 1 := by
  decide +kernel
theorem multiple : ∀ b c, ∃ r s, r≠s ∧ c∈hood b r ∧ c∈hood b s := by decide +kernel

def witness (b : Bool) (A B : Finset V) (r c : V) := r∈A ∧ c∈B ∧ B⊆hood b r
noncomputable def pick (h : Finset V) : V := if w : h.Nonempty then w.choose else 0
theorem pickEq {X : Finset V} {x : V} (small : X.card≤1) (mem : x∈X) : pick X=x := by
  have nz : X.Nonempty := ⟨x,mem⟩
  simp only [pick,dif_pos nz]
  exact card_le_one.mp small _ nz.choose_spec _ mem
noncomputable def center (b : Bool) (A B : Finset V) : Bool × V := by
  classical
  exact if B.card≤1 then (true,pick B) else
    (false,pick (A.filter fun r => B⊆hood b r))
theorem covers {b A B r c} (h : witness b A B r c) :
    center b A B = (false,r) ∨ center b A B=(true,c) := by
  classical
  obtain ⟨ha,hc,sub⟩ := h
  by_cases sz : B.card≤1
  · exact Or.inr (by simp [center,sz,pickEq sz hc])
  · have sm : (A.filter fun x => B⊆hood b x).card≤1 := by
      apply card_le_one.mpr
      intro x hx y hy
      by_contra ne
      have s : B⊆hood b x ∩ hood b y := fun _ mem =>
        mem_inter.mpr ⟨(mem_filter.mp hx).2 mem,(mem_filter.mp hy).2 mem⟩
      exact sz ((card_le_card s).trans (nocycle _ _ _ ne))
    exact Or.inl (by simp [center,sz,pickEq sm (mem_filter.mpr ⟨ha,sub⟩)])

def label (b : Bool) (p : Bool × V) : V := if p.1 then p.2 else M b p.2

theorem rigidity {k : Nat} (small : k≤22) (b : Bool) (A B : Fin k → Finset V)
    (dead : Fin k) (avoid : ∀ r c, ¬ witness b (A dead) (B dead) r c)
    (seen : ∀ r c, c∈hood b r → ∃ j, witness b (A j) (B j) r c)
    (seed : ∃ j, j≠dead ∧ (B j).card≤1) :
    ∀ c : V, ∃ j, B j={c} ∧ ∀ r, c∈hood b r → r∈A j := by
  classical
  let U : Finset (Fin k) := univ.erase dead
  let C (j : Fin k) := center b (A j) (B j)
  let L (j : Fin k) := label b (C j)
  have coversAll (r c : V) (edge : c∈hood b r) :
      ∃ j∈U, witness b (A j) (B j) r c ∧ (C j=(false,r) ∨ C j=(true,c)) := by
    obtain ⟨j,h⟩ := seen r c edge
    have ne : j≠dead := fun eq => avoid r c (eq ▸ h)
    exact ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,h,covers h⟩
  have image : U.image L=univ := by
    apply eq_univ_iff_forall.mpr
    intro c
    obtain ⟨r,rfl⟩ := mOnto b c
    obtain ⟨j,hj,_,z⟩ := coversAll r (M b r) (neighbors b r).1
    exact mem_image.mpr ⟨j,hj,by rcases z with z|z <;> simp [L,label,z]⟩
  have inj : Set.InjOn L (↑U : Set (Fin k)) := by
    apply card_image_iff.mp
    rw [image]
    have num : U.card = k-1 := by simp [U]
    have low := card_image_le (s:=U) (f:=L)
    rw [image] at low
    simp only [card_univ,Fintype.card_fin,V] at low ⊢
    omega
  let on (c : V) := ∃ j∈U, C j=(true,c)
  obtain ⟨j,ne,sz⟩ := seed
  have start : on (pick (B j)) :=
    ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,by simp [C,center,sz]⟩
  have unique (j l : Fin k) (hj : j∈U) (hl : l∈U) (e : L j=L l) : j=l := inj hj hl e
  have closed (c : V) (hc : on c) : on (S b c) := by
    obtain ⟨r,e⟩ := mOnto b c
    obtain ⟨l,hl,el⟩ := hc
    obtain ⟨j,hj,_,z⟩ := coversAll r (S b c) (e ▸ (neighbors b r).2)
    rcases z with row|col
    · have eq := unique j l hj hl (by simp [L,label,row,el,e])
      have bad : (false,r)=(true,c) := row.symm.trans ((congrArg C eq).trans el)
      cases bad
    · exact ⟨j,hj,col⟩
  have all (c : V) : on c := by
    have walk (n : Nat) : on (walks b n (pick (B j))) := by
      induction n with
      | zero => exact start
      | succ n ih => exact closed _ ih
    obtain ⟨n,e⟩ := reaches b (pick (B j)) c
    exact e ▸ walk n.val
  have noRow (j : Fin k) (hj : j∈U) (r : V) (e : C j=(false,r)) : False := by
    obtain ⟨l,hl,h⟩ := all (M b r)
    have eq := unique j l hj hl (by simp [L,label,e,h])
    have bad : (false,r)=(true,M b r) := e.symm.trans ((congrArg C eq).trans h)
    cases bad
  intro c
  obtain ⟨j,hj,cent⟩ := all c
  have each (r : V) (edge : c∈hood b r) : witness b (A j) (B j) r c := by
    obtain ⟨l,hl,src,el⟩ := coversAll r c edge
    have col := el.resolve_left (noRow l hl r)
    have eq := unique l j hl hj (by simp [L,label,col,cent])
    exact eq ▸ src
  have card : (B j).card≤1 := by
    by_contra big
    simp [C,center,big] at cent
  obtain ⟨r,_,_,edge,_⟩ := multiple b c
  have mem := (each r edge).2.1
  exact ⟨j,by ext v; exact ⟨fun hv => mem_singleton.mpr (card_le_one.mp card _ hv _ mem),
    fun hv => (mem_singleton.mp hv) ▸ mem⟩,fun v e => (each v e).1⟩
end PEqualNP.Outside.Shore9743
namespace PEqualNP.Outside.Feature9743.TwoShore
open Finset SentinelBank ColorCapacity SharedRoute
abbrev physical := PEqualNP.Outside.Shore9743.witness

theorem equalBoard (b : Bool) (r : V) :
    Ticket.N b r=PEqualNP.Outside.Shore9743.hood b r := by
  cases b <;> ext c <;> simp [Ticket.N,Ticket.board,PEqualNP.Outside.Shore9743.hood,
    PEqualNP.Outside.Shore9743.nb]

theorem rowPositive {b A B r c} (h : physical b A B r c) : 0 < Ticket.weight b A B := by
  obtain ⟨a,p,s⟩ := h
  exact positiveWeight a p (by simpa only [equalBoard] using s)

theorem highSingleton {b A B} (high : 1 < Ticket.weight b A B) :
    ∃ c, B={c} := by
  by_cases g : Ticket.good b A B
  · simp [Ticket.weight,g] at high
  · exact Ticket.singleOpp b A B (by simpa [Ticket.weight,g] using high)

theorem largeExists {k : Nat} (w : Fin k → Nat) (high : k < ∑ j,w j) :
    ∃ j, 1 < w j := by
  by_contra! h
  have all := sum_le_sum (s:=univ) (fun j _ => h j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at all
  omega

theorem oppositeIncompatible {k} (small : k≤22) (A B : Fin k → Finset V)
    (row : ∀ r c, c∈PEqualNP.Outside.Shore9743.hood false r → ∃ j, physical false (A j) (B j) r c)
    (col : ∀ r c, c∈PEqualNP.Outside.Shore9743.hood true r → ∃ j, physical true (B j) (A j) r c)
    (hi : ∃ j, 1 < Ticket.weight false (A j) (B j))
    (lo : ∃ j, 1 < Ticket.weight true (B j) (A j)) : False := by
  classical
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,lo⟩ := lo
  have lzero : Ticket.weight false (A j) (B j)=0 := Ticket.highKills true _ _ lo
  have rzero : Ticket.weight true (B i) (A i)=0 := Ticket.highKills false _ _ hi
  have diff : i≠j := by intro e; subst j; omega
  have rseed : ∃ l, l≠j ∧ (B l).card≤1 := by
    obtain ⟨c,e⟩ := highSingleton hi
    exact ⟨i,diff,by simp [e]⟩
  have cseed : ∃ l, l≠i ∧ (A l).card≤1 := by
    obtain ⟨c,e⟩ := highSingleton lo
    exact ⟨j,Ne.symm diff,by simp [e]⟩
  have nr (r c) (w : physical false (A j) (B j) r c) : False := by
    have z := rowPositive w
    omega
  have nc (r c) (w : physical true (B i) (A i) r c) : False := by
    have z := rowPositive w
    omega
  choose f fb fa using PEqualNP.Outside.Shore9743.rigidity small false A B j nr row rseed
  choose g ga gb using PEqualNP.Outside.Shore9743.rigidity small true B A i nc col cseed
  have injf : Function.Injective f := by
    intro x y e
    have h := (fb x).symm.trans ((congrArg B e).trans (fb y))
    simpa using h
  have injg : Function.Injective g := by
    intro x y e
    have h := (ga x).symm.trans ((congrArg A e).trans (ga y))
    simpa using h
  have dis : Disjoint (univ.image f) (univ.image g) := by
    rw [disjoint_left]
    intro z hz gz
    obtain ⟨c,_,ec⟩ := mem_image.mp hz
    obtain ⟨r,_,er⟩ := mem_image.mp gz
    have eq : f c=g r := ec.trans er.symm
    obtain ⟨u,v,ne,uc,vc⟩ := PEqualNP.Outside.Shore9743.multiple false c
    have au := fa c u uc
    have av := fa c v vc
    rw [eq,ga r] at au av
    exact ne ((mem_singleton.mp au).trans (mem_singleton.mp av).symm)
  have sz := card_le_univ ((univ.image f) ∪ (univ.image g))
  rw [card_union_of_disjoint dis,card_image_of_injective _ injf,card_image_of_injective _ injg] at sz
  simp only [card_univ,Fintype.card_fin,V] at sz
  omega

theorem price22 {k n : Nat} (small : k≤22) (A B : Fin k → Finset V) (dec : Finset (Fin k) → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ target R C)
    {bank : List Signal} (built : Built bank n)
    (rows : ∀ j, shore true (A j) ∈ bank) (cols : ∀ j, shore false (B j) ∈ bank) :
    124 ≤ n+k+(k-1) := by
  classical
  have low := ports7 A B dec h
  have d := directionCost A B dec h built rows cols false
  have e := directionCost A B dec h built rows cols true
  change 104 ≤ (∑ j,Ticket.weight false (A j) (B j)) + n at d
  change 104 ≤ (∑ j,Ticket.weight true (B j) (A j)) + n at e
  by_contra violate
  have r (p q : V) (inc : q ∈ PEqualNP.Outside.Shore9743.hood false p) :
     ∃ j,physical false (A j) (B j) p q := by
    obtain ⟨j,a,b,s⟩ := AnyBank.edgeFeature nb A B dec h p q (by simpa only [←equalBoard,zeroBoard] using inc)
    exact ⟨j,a,b,by simpa only [←equalBoard,zeroBoard] using s⟩
  have c (p q : V) (inc : q ∈ PEqualNP.Outside.Shore9743.hood true p) :
     ∃ j,physical true (B j) (A j) p q := by
    have cc : q ∈ Saturation.cn p := by simpa only [←equalBoard,oneBoard] using inc
    obtain ⟨j,ha,hb,s⟩ := Saturation.colWitness A B dec h q p ((mem_filter.mp cc).2)
    exact ⟨j,hb,ha,by simpa only [←equalBoard,oneBoard] using s⟩
  exact oppositeIncompatible small A B r c (largeExists _ (by omega)) (largeExists _ (by omega))
end PEqualNP.Outside.Feature9743.TwoShore
