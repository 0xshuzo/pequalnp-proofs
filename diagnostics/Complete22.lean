import PEqualNP.Defs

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
    115 ≤ ∑ i, ((A i).card + (B i).card) := by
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
  rw [card95] at e
  change 20 ≤ _ at m
  rw [Finset.sum_add_distrib] at add
  omega
end PEqualNP.Outside.L_meta_9838.SentinelBank

namespace PEqualNP.Outside.L_meta_9838.ColorCapacity
open Finset
abbrev P := Bool × Fin 20
abbrev F := Fin 95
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
    (∀ v∈bank,mono v) ∧ ∃ c : F→F,(∀ v∈bank,uniform c v) ∧ 95≤(palette c).card+n := by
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
end PEqualNP.Outside.L_meta_9838.ColorCapacity

namespace PEqualNP.Outside.L_meta_9838.AnyBank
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
end PEqualNP.Outside.L_meta_9838.AnyBank

namespace PEqualNP.Outside.L_meta_9838.SharedRoute
open SentinelBank ColorCapacity AnyBank
noncomputable def idx : F ≃ ↥cells := Fintype.equivOfCardEq (by simp [card95])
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

theorem ports20 {k : Nat} (A B : Fin k → Finset V) (decoder : Finset (Fin k) → Prop)
    (computes : ∀ R C, decoder (active A B R C) ↔ target R C) : 20 ≤ k := by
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
    95 ≤ k+n ∧ 114 ≤ k+k+n-1 := by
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
  have low := ports20 A B decode computes
  exact ⟨budget,by omega⟩
end PEqualNP.Outside.L_meta_9838.SharedRoute

namespace PEqualNP.Outside.L_meta_9838.Saturation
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

theorem saturated (A B : Fin 20 → Finset V) (dec : Finset (Fin 20) → Prop)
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

theorem twentyFeatureFloor (A B : Fin 20 → Finset V) (dec : Finset (Fin 20) → Prop)
    (computes : ∀ R C, dec (active A B R C) ↔ target R C)
    {bank : List Signal} {n : Nat} (built : Built bank n)
    (rows : ∀ j, shore true (A j) ∈ bank) (cols : ∀ j, shore false (B j) ∈ bank) :
    75 ≤ n := by
  have safe := saturated A B dec computes
  have cost := (sharedEncoderCost A B dec computes
    (fun j c one _ => safe j c one) built rows cols).1
  omega
end PEqualNP.Outside.L_meta_9838.Saturation

namespace PEqualNP.Outside.L_meta_9838.MixedCover
open Finset SentinelBank
def front : Array Nat := #[
0,194542065546067114100853570490471476329817981225406333020257949616161,194487864680526738900307281361220811704433944127313753414911656004674,138828673180082008347662432820349503180718597479328776609853718237283,194487917761172078323105523241667071554533206545564894595842060719236,0,194014939904765907193055459161728115681136861421213615912454313941185,0,194014939854549380419262416186969790252842628235989899563566771735809,194014939854401973783572277734726099816415398795642949695678218277154,
194014939854549091484770452699245082923733693860457610315416553723203,194015711184759571835529130750818108700302429421268455613365942065508,194014939802565450684231821963983258478282404085420706426809122954629,194542219411462146829152399039437735717637476412852115419104240116134,194487917808296216819327288350077592346405905878976442729285298890183,138882767332733211414454350798331137444822346685319182240875323828712,194014936587265436040326448280078227447708417915451493310740124151305,0,83223783179130886748560325988422425756623054513183606287811158289985,139040996348423321806994017999001927238911373833867655402169257538146,
194700241080605287834693662049623100242549349415886901814077022014464,0,194487864679938547440806084801442989748854027905436918656430447332418,138828724601216611422841461802279338693795964352407650301415141773411,194487917761612574916597057381213496334370542052367703949626606490756,138883027760369180819717890948571793506235683117153438954498799342752,0,194542272643006290487995377828261074959997937044058706505302396864736,0,194700086814603566475696258336121184086662422498660270730047034528034,
194015711184810288189723206751607392355855411102182332225410006586691,194015711184808755364065658530374421213609870679812937236374642596196,193910398690654528813552914329261056211548088079823607212588403137925,194014989467088964960250469943410030200870895514786886001288868700582,194487917808590216697771816498817949696122851176674378063187718645191,138882767332683979995615036983390856225809140635848277806949965736424,194015450807390846636569788471326292308908654412552343376914316537353,194433408964361905014451504500469266182198463661091013485136185960992,0,138883079182140341374314974627802824530902386789667827036162064233058,
246722814377085269461186422125859589017261504625145604012863027940352,0,0,889703460226548356561752749159220549917167501504148657821453955207267,191221384018842193646831131428183313172496736185478317576851426514052,730262348773995951535801128015787434138401604670677285441165135615136,246722660162724193547758058259478805102843821463098968674975471573185,0,786079715657054241080673743886852022415156572732990037147883200056577,0,
786079716208799662469329489526429921201861516953672573000153817224515,786079562042494815609974907898645594948085968410506654862119854774628,786079714550955609355071587080119290085601147268032388099902095629701,786024641617282421745743583978683230048031994754462024513365168529830,730420365315966692405697099600939651071065764855015985764235238385095,730153176664122054303083979215705989886427164764011998029461568596456,246614156539076708382417306256012476799966583461631319289303512133129,836362937858768507748239377554361835089759724072708609387609742420512,835783772277345675047514702221751972862565919046666794764390819769921,0,
0,786025617381567873772376991488672956739622655402852880889003618895905,0,0,83434253496074344450438052906966510500247078463414513592611427718276,730420471929061193972928347166718736735633721168521155237464072426656,246722660162920353397490405451960300457505011449552466200653924079809,786132423978157857240622669491923598839251556492998256850858667116768,0,785289874021925061521938661894562827238271691613126294069845618364706,
0,786079562343550499809206267440986261072345109775281367931969080760676,786078995094319731680215882625813065434660693585401669411863100005765,785867444911530286244869093294216551648684353196809187574288387318182,730473021612010198118507823681858384600023345563761290091170091181511,730364418612969238615058326934385573762362382697072983185286583790056,246614105117500219890028476179952538048989345060437307778581383360009,836520906898872870485678778245874027517889667401285140391914965084704,890283140326156204107698606361184770872730743097881878140347775266369,83381751564453590669775064700129033455068441406236530655054067774050,
302382059311999298268012257289471834638374669818869700550135706029056,302382006028770884817858202873474083802343399579792856867571084855329,302327651348541107134196752742105758365429302712775592584347859881026,0,0,138883027258005457058307720712546656779460142549756590869270686241952,302382110733086540742590241015458896056278512177306954771786540193985,302382059311068981063733032036432597328313492882727447092985565776096,302382059311069124454488902655651388302699619078226229782319919795457,0,
302381905045016826016096138984849643176847944409486714026300325303619,0,302381287226474970419075733386914583975259338775446295380447522594181,302382056949893712414840402839665542546104281052858148375447274430886,302327704476751369083112639087255083319704586826194171419198879114695,138882767483187733087114803530373505882321951471127078807586064542184,302381233091276926037131719402756081575510153975412201984533471964681,302272629790788347161547803590334922080357802931703466832988438309408,83223063270347860023203289303515983651609141134264726992901379796545,138883027258102192749616306695125950158941926559437466042788385239650,
138883079331612341842881064537848936869145530730302378513635902229504,0,730366424826520868520058319242358045253176706222272948145995238149186,836362989933655175692629495934745806896469767687847003350480838561891,0,0,138883079383253852967247845317400309573525193272149881771441039546561,786132372355272610734732554816836108729502836629591278241680962324704,786079715657054241080491100652879313077596940794413915648829073657089,786079715657348143821779250343882835096067195148645193689112646029602,
0,785921799593921169703915773425245517787745635968409726918269594868068,0,947784321469535962956560775459810000547639810676005460433534547567014,730419748251757697094009433840415869772496139421519251208176702793159,730363801648949006735582303266151706531784700389026266949742417652200,138774369920690962806097406429032114490529538349030758066142990315017,836362989280785636645972510974609604689075067320553617210827166231072,835783772528380704605674090830648282898278491002107830343285901700673,191220818375274478568078445676254527299335625242221523382449251922530,
246196253119413292288017169944789918322918993630762810084277296827392,786077810277637695343481774505666465380801121514009122392746220357665,0,674024092125707016912183480804992799793646087966594803760946050338915,83381031557692044640839841512372504464037257799613827587570491593860,0,0,786079715656906834541762466895634056873157459548406602424825307957472,785289719203340693979518447480683458591440700107218205907470914948353,785289873469392989236124868043916499097430264425324780778669443682594,
786079715706631715340230523625070981478229541174616800364529073853763,0,786078994642172343084206590008953108691228836887030495671301758655877,0,892179891253244370876067579925927609484100397212033239821106649966023,892123944449960169298935370887685702134496790147542958164834109598184,246087595080733635199595801786050692914213982263299263780205554576905,674761534825177859450690038295283941240731530319675749620475570465312,835783772076429379377499148136958553176391164517887394937677171732033,83223782976546038948275488843837915510187704954736921672813086618210,
138883027708825989283261273893555798497922600976846775588358265506816,246879339933550821857144912497199363911994095493099603019597364627489,730418618626247565828091901810638141062170226216592623730223445249090,0,83381031557446653792358289818335208100718121036702410910548214551684,730472459136717975096978364707836042638778122614246180239007799219360,0,0,246722865298408906123280436772679231356839892117933076107379601575169,246880782313894372009452273555837516833426451786108847030547105747234,
246880782364256677091269207730008540135601399205159337095766347158851,246722814828890718444648259334764433559936132758228005890177472239972,0,139039349081468494249825788884824592089912088455595986725326065934758,0,730153639311383686329202508996248009502874342056933441757219319687656,138248065572435019233131963814697483070482205333185491821290322406921,835783566641357487308515730477815925486602292963362867123937643899424,835783566388359714507304870951990276524554965410169120744946601111105,83381031706426720196453574177686092550314744882610581032801082651234,
138356517873367635717406202040175054587065052394156490589000501824512,785341087485722204168354558557209356066838099223029821307920080472097,891388919691647169253563056134018987902342514655748647001413801544770,674024349235499859207054944387574529623746740460240380787978432254051,0,191273525994719554260892798497118286074151126336456381605092656321696,138356517724289010460546869064067165655048871137800017859355715246273,0,0,785289924891410405290200086837461208638261797981162667144323584528674,
785289925443303426652078726262144595521147290326790821990284094936387,785289925843909395429280347545644087811045318358247452065501690567012,785289101485032904764092344336398254203374707310006742493358268489093,0,892022385563828395528758723023015965113219327115003248316225113499079,0,138247602724208530393818721183995673582430853006068577876416704032265,674603309277881654158099258679791427150764558198908548191980565867040,674024092626302812133298932143744150683968246373852428195884785282625,83223063068301684405348607066266490553670978806284042319462849426018,
138356466702090818282451728680918256610426844932570968795419941800960,246826684038554886363723377057408115685590016443630654879027875055649,730208456389017744976457839396042687810412481973426418144181594688578,674024349436366827723935427873198844038775261044544870899045486399587,83223063119943961263129836751235018633554537234634030209053847852164,0,138356466301977930042215679144257814795831774336636974765092400994497,246090940126821266260586862219058175579173815675653553462048499927264,0,0,
246090940126770644327615267101062789705147753302778142440285937145155,947049554123642245836698981701107063183779201118902479267375642679652,246090939471840186217913914414339887007541631888114965794910735048069,138985973077460129734167579836369084778250372958848363236667115872678,0,191428817169619677412908546278764753718319114850239683103370228771304,0,674023886638012623653640754684900284166312369566155565083343175854624,674024040802452372415177114086410299476825181840028814398935566724673,83223063268728011767319141852927996843353965150980966209016065274466,
138883079331317910808070443988316925950642251671632288915328167054336,246141845309647689700908270952153075252139589980490697091277097306145,730208199279029030687252309665717947660393765684857090382211829533762,674761534825228434470780930594692489498697207297786020792803035025507,83223063320811073544500990276621951231012104972057743332674067633284,191273525994768163150503759760264021530685237053939445717802674197664,0,246090991548838634237059128314031701927869678626536183345288425212128,246090991548544682387893891168581970681380689179737637930478036323585,0,
0,246090992501044101107625046210568325291352113667273965618731259631972,1000969240213345483388842352988573611661468034542309113230113487854981,786077297612221010340158182470754095632986516716810582185768637604262,730261779964905347623351559433206943629859152982137426164178552825287,0,138247808462347790988309864203849353198675067479818609623034917039625,0,674024092224517343955437906518547336151733061164165408274539167166017,83223063269169321282960115088180632433511849397795174844397236367970,
138356466702091295548553866574644822985710286124628548656730616105984,246826375205493261933844947714371058297829096041061687747805868754977,730366424826520818850878252169126867384487277353386693204419146746946,674814190970915640166586038169019102013370488442927518897312644567139,83223063320614914067040602557944571956193862822021990459225317446788,191221538284894969631059973858334148023319077089089347744571586679968,138356465799809647212262397281849844344034178055922984717151039068353,0,246090940126821265743393643963931318527400252421421828861335255125249,246090940126576352393713451642824400733974307977588289923570191339810,
0,0,246090939471789803930384510562128967886097466601816074500793338043781,138985973077409316806457398535794490148042003974482416048454583624102,82696961343270243142414750825481911559664545564303947169193689294279,191165536792011956213526880135249933099875909746095243523322256271848,0,674024040703537830994131618040071895712574655951655386308316429330976,0,83223063067809703995476626552198573483605122780930466626329893253730,
138356517822707833204142943489735689932163797010495119805155355134976,786077810728998576528317081832451054946898047995215390377098129475617,730365962027871854177842836042696806327918982483294162328922353634370,836520907199879516699513378115958524034223995012320407687543856926819,83381031758314003280606017379954644027931620852664230621065194378372,191273525994768257340264888625354235905218238466030817290331499959456,138356465799858878910750826160250562413603727519855424476635326519489,786079715657053809830771144891124351653161661463219173848535237101792,0,246090940126527167321694089860524595717806365623038677258973448802594,
246090992301157642440751802594109478869385601237814911373945541563715,0,0,786024693288469771175045389685893030823138254050244860959798412616102,730420211449587792906011449585039181103169984951432880416763048043975,191112674805741558984934442910970708304242493161381208852253552126440,138247808462443188554846419860748840325175120682241523925293864594953,0,835783720752048354308607569358511868183159945377982653332817993870913,0,
0,786025617329535003611659199334899128151423262444832893401351698024481,891967880234040117201809368099261286274706823212645361773367481404482,836520752982768901383938845117504959015196561631256096451556396863587,83381751465983569626288603114519590045902928711915212521087634117764,191221384069401135988802443913292860986652535388401416122883622737056,138356517925156791196501687298260321278171290532415898808668027820225,246933489931962880959241481718351022482990915628265808577705077344480,246090992251873786478868537303416669545730704513971074471944297647361,0,
246090940829853732844246081070902067153471023870152895066023253054787,246880783015353685855254059797705588458311742979771556896294068132196,0,0,892179992388287536831733332522795760386400756211270610292056678409671,892124045233288042023641865049563433125160152257538844474571367098856,138774370220517582399818068867254980400993847107844716577432655113737,836362989629161716423997096341107038155018836486988786457315159616032,0,83381597194582908376697996773809741027054054839089013397529601618530,
194014939854691514559181057525900188644215569618583218902334440475648,194015504035593665541500145866399291039071449694300794353654229403681,194645884036258811243341763789752829640164725647687547528618124053570,138828723947366180572954477762361953358796979900800240009708611670115,194645732132997508739408143902701054464355241535052920751343685211268,138356312236153836541740473643043782845131372795857771206091387081888,194014939853862772934893516697935897743671874894611529732217128556737,194014939853862773215043684684056814879270985490673549693175972727008,194014939904618163031049249915242310999373697291131746650663067847937,194014939853862292765422792679702327975563705145029971239522503266594,
0,194014939853859272668794295704644632975862088027129694376876003662180,194014939652204601256834839646258912245158325277720543610432265788805,0,0,138356307210105070429908110670342365504038050976162908098917888928232,194699980450581061213555410263063320028652175916170117275111553248777,194432843070298167514043086561342061570020634629028272964356117408288,83223063167115941511186298239736365669025523725512896877753204813377,0,
0,0,730154102661728749313894834549027746921034990352537770276099767471170,674706718300518193831808932956269750787746795451845117323215411187811,191063362350191414583745724184952727472818765701536078596011831989380,730472920427191335625694016721428781476499625692751425042698903655584,138882873442284923778453876962302760872869891830057582862528186357953,947681479596971795711614766487278327272800116285417325927963796146400,947681479145020948312216882364407005723749820005268290389552826420481,246722866251299305293528283543367820506505263343060284180125350924578,
947681479093576123506693087288334736446589290426697420194715017745731,0,246880676751671667123347733339308312274489166191106080278955507981701,947100404216905578288345774068044269195922326063802833044160489365926,0,0,138719963566718730024435580183041503797219183113143925429090508090889,674548954946910817309924531560054147439574175851652372712898314152480,674548696328749996054710159068586548149135435238944780930196291792449,191063309669072211136925065648514585062148091362655926023823894884962,
194541501209462073967802371814423573215271631010552994052145822043136,194541958532122975986312509993953839406927178576570846080479427332129,0,246613950901224002472925290700449999944210656544254844733473019760739,194487196193712135700851369748821664898103060038297411195567763231876,246722607081932021895538976465866093616360420806899751028959960274080,194541500558019630197458983164812641853129427380475149623495668996289,194542323310151362790087069273704424995870388641991269135876845963488,194541501110404151474695035988152834668843455122825130242390693776641,194541500557872987657976226085846958407452682533961076443659319415074,
194542118174416267546948826349541112657766967093131537968820352521539,194541501209071286060209837296945064650686554535277359830195884104036,0,194541446469504410024384840060586379671471480005056768222422805946790,194487142007167440183504332276599363065354122452834032701948312364487,0,0,193852492775421956504956517769541353612663622834664981765743268375072,83169428696871850605262941386420558121987592129428880985240410598977,246722607030583696558677110847513940045762753441529781882291191657058,
138828671469028799758471516929571405100087516827611057573549967412224,0,619417918887751416733999331011636579959525719183190946244761718164546,0,135404633647167019137379799638343180759181988566617299635089480750212,674761072027071256915805324601922789664914728687427794800411976832160,138828673028548466236264754756779062421473890032792861748454044670145,246826428587046592186534038253349389943846747567272957440470014986464,246668511320477389124996457306944400797417255577514815471210931162369,246668460149640063094451045216713203927460295324734298975635800101154,
1001546966326120607977722306824713072813334627793104752152415173940547,246668715149245112313372974417839894743934215079458725744046666783076,246614156435403048406214848965620064984120310603705342638730965818757,0,674968299891710227970665748556827502758337158999040264406697972803015,779122722144704301284358662644555550123156705072578280738265553676776,0,0,619154430910549860825394533992782491773281698205263291871320943963713,135404271832224986313983814948810671195698130331378970591139874845282,
83434354629497710182149345496018507657658912845972098041863700745216,675022654622697793789089132013238844511190614488677495561640056227873,0,79902431756616185207399943639515648902035292779722009078207437967459,0,835783720856949641897883340020917148942587257054088593396966671684768,83223063270398626794181548823056334737551551831464641825938481551553,730419802991030911761570381449227208847718893962482122705305492228320,730419802990442288165125411621301839024373682763564135705977374903553,730472459588765510716188929007588006820679610717126802853596721615138,
730472458633076672729714156767622987508007439028227095824030157313347,730420264130164539933303867220953577606556780770509322060234667432292,730418618722902295578666258326392178739923036569319006092445830487429,674023934542105353007032390660331826392397516404043427497718081560998,0,562810863531041203560250864998706699244533461948852032762601773967848,25825238319896106004435333723726836542839706109881752748284883512841,0,0,674076695590569211536915756436845773933067617993497919742479008641634,
83223729895804489131059269159685510540240490699309871716566117125120,674706717747838810786273960245311149466665101002137243301280599803937,619154021094371172313730617712872196319253305434152062497999120567362,0,134877609390815036920376533256976395934023718645072766974290166944900,0,83223063270398243904044938261062537268363942231515428275054168971457,730261834754248116020698925443159188947653608891000222585680722888928,730262348773113615776734764475387968126132763809305553052671045537025,730261834754344613755836914853016906261474679052786302444581458055458,
730472972853104002863144585479753016572483964029413835481230159975747,730262501380731369116711913348074005670823042419212368536546519128420,730365962828151751167658773653127225960243630384592482423774319615365,674023934993762343029644580621301066722292879733712261687352325743014,674020489718594971679385845759736481875753581368650628993722540828103,0,25825032832693313355796036450454516225201650726180358278570326896137,79955704965086588896587349140091437038471459460114714369582944528928,0,0
]
def back : Array Nat := #[
0,982759490776371707793907729829565991056510278874258341135360,25522930035658961134467246942024336447659825722290608308512,882349663460352169181292968752765860182020913139354249996576,830513949204939528621679487927816619379042398169500836242688,0,427215916858789640399624914425753002061801438576160014639104,0,854102079929641376943474434239165543539211207868912163136512,803885258607776774619241538191666839065489013478272464650528,
14539722868607929266993277711990133316760350924922950789408,502592040828954063362849664599297244746236436289430523062560,516710018108559451868540094417978893743447781651035306961184,14539774453931228073167033810527624226824202385439945238816,14542809007725353597566905378456067663175190879572504979744,516683961548500946944056499820892233125981646087989896784160,464849555072191698717050781436584833473383455421918640153856,0,904295717962884963132846368949611041002002585505835513095168,12930651710979776878076112006922082064177275387694069088512,
413780854751352860098435584217703674290803949552824682061824,0,13409989490595173201436323606041787678086266230051031777289,13413380655313231301514674345551885938758123824691255715849,915696181348417674278164310680425821232356822760650109690888,13264734660701154863744309484343318186523530210731768488960,0,866271631325519680490078960601727432212750151295667060114432,0,13607965720089389159524231710867979006690968674789714362377,
13370428636286408225933301282174944653304744755401480742921,13027149634607400376579220671788907209428835856815873173513,515195118018782601655334198079822620907949124752287379859465,515186709429875837490310127689450631806258807581199932172297,515606018553657051537425608817768364514388266053715137767433,515163725967623147060566482479096822573483176885340911020041,463770725970503919209093971212504547784288394178743145669640,464531610010925707846430053400032710410134049065584655934464,0,11408686504662722195050996533093808489459919225754254344200,
416669661377784145121301163873042990687745901290724870095136,0,0,482292461044204568122723932841673805861200616533267017892202,417891105128100894261647195454934936054750836408747559321929,480959091528189108401906404997045867354079455764791301603648,428877184129677200860721866920522727354038909766743111303177,0,479152579897207082735363090044717756484820141324189643603978,0,
469736927156861538436923293434552423999675135796684087361898,480721711717323272260322066435277658693744986119271136756074,481065134174279917058900209202834024893797179346351189000554,469732376860685283052033400271031066042881247144311738728810,469732344971907036328600560422775579937711047037619132563818,469731363208466171826179802774270320727586812229391584985450,417869468965828635999998170226465479261012447200797964730697,467672744196806912923210571677845569865966331367923258851648,452468860243982192841710958412790188821178054320534789128202,0,
0,1034666936217903063966705032867836655776049718899948955632650,0,0,578359958364783950569834629159356321822751435482131010170185,970573372591568288126325444725600783126388679750097834093888,529652564387773786581629589944256082727689973521871874828297,820223207093454996480940571572965637411667729787634423170368,0,871463775881298407964585617183825508812151071495660189516138,
0,971904922464557633623412534925625631524196650304988361273706,971904922295845538233358000732365928597097423942664737272170,971897402818768958034113766922313118734547690442307113333098,620387144655648993908041314880472701025909715432124942659946,620823171064882516548513808579400221582327902197066452971882,568961214144569596278986699432120679717082657559298395090249,568106377954737006981343205872847245056731759196738353638720,1004861279384437167891972848611449005727736074661380747176970,16159669344765488586111070989386423502176407850427811365193,
917224043023883865561403483953239158786474430971299911214336,29106145175884737572286172429506253016944616290748593406985,25964288742248146246781765282629907690228550572482637103433,0,0,516315581944678670946305993233463133706450148153942620875040,776223726074574275592765852449287090084920920130415050957832,25826556785559679584422250296484056591012258390431349671200,502886288910246309028926537724971097805025912390441316165641,0,
16158042795279950794256637194462462162714597429510737505609,0,568542085284652311706171972873939721560510814030198731058505,27150488704571594718166131584703174669793450751609113292105,568520024588264634289480586269449519034417788744539507666249,16160190433965513771473198393179658877538416376583188524361,516684734904556626249163080311224638477617621519697021610280,530441173742217212267681458103875567153792003768795651221792,502610336549870118365553147234007893930081697803161211086857,14542831454426430636896192954913639716616180621065211674920,
517205780755264890452971551969044697258031421506483664234784,0,1022507876008428246016991117629927517907361074163718071288170,620773650650123849180061128613996891492923032682217088233834,0,0,827481100115787263017358686583981837928442294967230144030729,820214059999275959396176609763029654670619133229896346993984,579586207658999658022847939987441580054292460723668103769098,929534629173012000715987895589843442452270549627894463070570,
0,971903390093243080013629771274928777567676686155853402124650,0,620971287809186541301203470091923368660254417751837914870122,620382786605193905016790623662801149304525127210493115019626,971897977019376685065683668042101895022445306402781127946602,568519910739328318061807578670876134296227604491706106785097,568106376163345453884871868507195366818525722198159048191296,553343846711355291669283228199113123021161168887208484416522,16162728520257019842767885078577828957792516656352123519305,
517100229523768136803315492637341363473491269063552609069344,931103712863296792229005966697130854388944961784671841387530,0,620773267076975446610664650186346869020435134448598357389674,581098816219314818598734558509710615425206918144033357704521,0,0,819930547914507281985879248582245425798116226349193767519552,579578305323680011799433979110500535781217068242808143391754,871463775462819399340177165401049989986886308499253137637738,
620387368529415898035569358521202713029600303484213411197290,0,620730408053323316513548282517034168999483103810440615342442,0,620388915993681109062967428323976827294608919834396283285866,971905638897423169766980046897644432836774584688515725308266,568519862349841369791955896922742834733988975779212911062345,1020055882553889156990532682430775230917193586557584649104704,552902487676758772602253572551277666642505382155499712424970,16554765526443871965972975811128821706740756413938634424649,
918837789716735546004702219433962710249828243828711409887520,1031929640492978233977551120837932018839321085642389032633354,921973325028824509135256107116456456343778391684875104059754,0,568544604222414945890279289028844993349264298785802698501449,568944299900915563816601262835306481849589384163098537372992,0,0,579584416394377663395819216770428785593690374855668946480138,871471418757218612238316675656239887900002642443966340268394,
620730628483047509541191647119540427859970588149568412594538,971897384325578118324789586832286806288242619726369860792682,0,620387348640368375345063896446739220732698510833985194996074,0,620380261877347771093502622755153821296170624671497411015018,1020471169836030211108977217907966009700691386561219083513161,568106359933112866335968190443004956897703099108021880892736,552902471531878451584064990452026224584103728534163507522570,16159651555374973627399024734926245629751547568961635057993,
918841828335535225583085480797682795051300904705043270248736,1034666361251249981546135877745082685824280501968080376005642,1035069397095146465741189858049905962456570340095473221665130,1022115212301633360071370512342571507895027915396562327449962,0,568944026883499259464648584412642766421552021487291483958592,927914194457585868953356878715637632755651113722653513721865,0,0,871469378604699507547217140746259179300563764940774103712106,
871469378604811412686750973299511106842414207631441097929066,971903006370150742790191637604429571002809705722194357039466,971899941357784376968127611794668903733929557855993759969642,0,634511820169131804727071077710665844117056108107298117169514,0,568519473193388331943251546205176910073121325358144520858953,568105753325428878654320340626984697184300198522958005022016,955028694987345021606552082586813771589696521381612338162698,16162105401735080914668968936059580725454090462375149142345,
969040809378841500337354418565760951574598447593162309413152,1034657720339119675331502652682488098361208103774089036268554,1022495548705836903491216482452138413724085795697399217291626,1022397468862472326737941389546646484913116798170573843738986,568532055439239722732758950917798849729578042366223054155081,0,827462741470605338248182002092628114453647419881515613792265,920394805007900518607653608699845333467948423360379525367104,0,0,
631353885995369170825171972190727866682159177317065461608810,620957436387331167850766876734921130679149233052005909836138,971886655115321009701693734989074016840709379920095175160170,620369005103632231783133050125262622906707140004367863034218,0,1072319325286724090789832913295877635178532051458727224979818,0,568092326544699876889129541490017608095276343402682069167424,552890018716738088041423974779721813682160943592193243098122,16147198552805592853051742687214861705882345086314097246537,
516714951176629925894459312196429202628081289929578754648352,931046615955159264507388909974135652282920781982584961074186,921632504913725814561020067097468208075115428429348621812074,1022066133813900961572674919433852463683654784356954007417194,568494910381104574332800503666963176347617803448005027048777,568551660596510240708030695375520687210075464687603368209728,0,920067819113442396668994267111312880425726073512129231947072,579535050149941146655960139689640020223573861243919764859914,0,
0,971853911517987406008833263769076284861644202034530525557098,637595182038558630723416571695308845496373112312382137741674,620337753564372793485140596304709311665299828695983318282602,620333124189291634763577147828944781562878325213517549318506,0,568470391988580286540188006022628495747212657188389357235529,0,552854310139523489234905595223118395984659559050974131006474,16113019711725424713879087304252266742877368780203862884681,
967519054682095191353167036296749495180755729073640771201312,918873096947759953962386642684271326806512012050638632748042,1019355580578429104529730550368441632370964408258603312513386,1019306724437723040905515637303217888252112651928998541013354,565392037691061204831824180109161085132752102178402165206345,868607249145439989515765179238012437159657675654183538535744,515175409610132365439596526174086137775049099120439615399945,0,918529768410469478260434638116719355149901576411540730457098,868312958879727395197189465601089528384695145614094108066154,
0,0,968746585220950808482427412298358299101719758518135915196778,617228933712684353935746080318020117228256051696864548270442,617228766844273686004682016000083573568432771711971835162986,968745633606543128499855308697596071344901728967313498485098,0,566521533627472342822582961177374157749416285351925899472192,0,13007079037490678357390925913646585572024981052855851254089,
416232662081483304239481986525934098882566139977583756880160,482192811356259801614053535297165857640901714097337903973386,469630944332116905566290391402425569002139574919041466270058,482185482942750871957340420110314904682124964610651402023274,417794566823503062846260893124294186636829526514228445719881,468069328195742675337693860457316307263143459614636272659776,427210169992745726424831065900655353943894437624642265262089,468069572137895446152936395546966625728386273764084988347712,0,469632707113537013364575095756939217017760710289731800662378,
469637259515739128248188063834914973762098211752474942910826,0,0,469635829629326847637628033535260185047456546897080911049066,469635797733515203951188771047732719980090602304174943547754,469634817428368960666120495835329524139606363243756135035242,417771389371794399456197320232356089024935898021058330373449,0,452372307207858646834418836784718151955091000998739723037706,0,
0,1019417072793844388297135639368721918456668537960163770205194,968767900613541281460225868670519085709868640728165489082730,968762011580066905712409366110662844772007122000729762443626,916925300474938180308334728311335371362488045318809974091081,918837853461900444399662279033425982671810176182175678213440,916929794697879498056171230944872462611421261180830723975177,868870590912872358794421290957872803524021138024064065307968,918547972351884569099772637535866152009111993733468288756746,0,
918543566427231712663672452847900703403317238646427316400490,617248813110266461893400842495300543399873641141372482662762,0,0,617250365062231982829867516838976519516723693411621891649898,617249390790164498751403907006203301938173343996319654916458,967115870372258249100519000278754202478713268444643447942473,566537100445975717459820356863733505214285708766763646594368,0,13022643096687470754733534715245089349846169158988517966153,
364978524666472051336133227422269871326595557183090002535680,431577573766511275162765166969482691536344539322175804736521,402552299772761942422304917631717369402977004402163569426761,417869592716870016301827366812253417084952461787514687991113,366066596513412214846196736036837248349725071132466465843496,415883430603915171414339357965199728418264342654891533379872,378611604999430871343029645497052783897228006668844676752392,429197751851083131212432093640327398434661110777179784152352,402205716328097970296217634754509869047169840395789825779721,417452706025886480187720293455116609922854234048986883653961,
0,402201310405519177762078803338941949780450239746812577983817,402204279596036163901126686919504764529859670033773746335049,0,0,402201932991469156685787081151717850933952666291594950225225,366671788578039826907925195158442443813451278907307964344616,415885585677094186788506123830455721594977412210546786543904,401761436305902982762273319838018555950354362175823630673929,0,
0,0,986020334994140502770296479272659772283437059720566871720298,971899921045520818058155980720694941644041169913201256575338,568986871147136695071944376691181625006996849094727548939593,568993050934398493839163057501696935804866195637676107246912,528133605391415273922854989519768313610556541013840596674569,970922188884593588797432671320931636556070265990359537780032,580172605856784150571345351218879543010441595196275658107914,981710957487907119252594444504471484567379462518677874016618,
922274650430946787341104166485721127645484042594623475954026,0,620386821271570792994061176736386937700926364439070823068010,620972233662042162048529868330151095066002930671770378088810,0,0,568519460099248590474278556163950872597864020185996926004553,568105735927086840634276581804360450524065654224693224680768,552903379927857232889593269018945301111565803592859403037706,16163624848715357526412733323666053995724717094608585457993,
465399292986457607371504727808274116892229509946506672645376,27131668287857476299151542866989839879070910933582803698697,0,579859868902421482542586405963894303424872101827781682277705,517136332063585457078668536965768316595999147139628362213672,503014432050241281716013954167238112664920626248922194880800,827411519585140782928331841685531137948796899781903882986504,804462446705953016331935272290963906350459797994112487327008,502916364167892835177774905349656454919660547307082651576329,854139822065261913536347979142738496926413555957097133605193,
553231257859115301557756037512576375307897009259919097998665,16146740577480871353185978070504896450441824536095848017225,0,16146739689751312233458117618868489729190414558830156721481,954573418684016319663547720720853731499456757838599861710153,0,0,14136097449224876959000054417214366547076054182313196890400,944375880343439673944428908642721237735000461157744355337,28650313421857221711786789184622173851995896378002175754536,
516695412663826058668212213588464938416898980080505773402400,0,1072269479664374774205819441605583892815158599446502303629674,0,1020432867333372534603589575878740557181829988976093343133001,568532075878387675795539616281460019403032568472843503152448,527680292810185514440005551650508138840175212989063625025545,970266872781880042577493821286014426756642577602441709454656,579517240372841822638561650289709068596200899281502206995466,971835908769417684310518235244157039079759185040547624911210,
637580241360059233720988922829936828469862230551588668191082,1022052813942929586013976479882994018275851364640095493075306,620318211557218237505459896512153522409826561241999691133290,0,636010983886540312643796431564365129777387487180534663524714,1022051959397722730518190928913489731343218247336249447068010,0,0,552839417312297537050606054188672607325193297857194405276682,16096688447093233580081291968889871535767291897816090509641,
515098627780735148348030762104208508671701558277069712959776,1069094234585236247298187050470353365855852690085588221920266,0,617145974877254616070894087914594150519704881532020745843050,0,566927867932007512345908362835551680805423198128302181461312,866606986283928734948279080174462148067599496663520493545481,868225638440805791662889680066180274804622089479861601404224,566927820126110490754176631505858857678140080055238334131210,968668221720772576004153276566166669449782449420881609752938,
617150524542017781469944966768290625725599545355149522252138,617144634011489294717174851538447361732582260525876912763242,617144633990434309826914214429695158253165409776607970111850,617144489322271772805594507533427638444730785731982477668714,0,617145160527139219211120013090179523333726466885357022916970,565283259263138104515753196911064693209205099075667716615497,0,0,12927376082521793400399635041499054928257633817597198041417,
413581010857306459950591766871343397429684709022138016770336,465020804120734833364245415132489449322914703036221982344202,465020814304882019701043196741317486419749642087879652966762,0,413187160669821998004826097016933609533364018161411812633929,0,413185628457756881813718447115591935912436261596471318915081,465362558154581293756990077662956508271580444221339202848064,465316577302326924512949122492400994700822864000045671296010,465022344144690953352695517759520583702208387634905134530922,
465028471125003432908065118010693626823467009546905801732458,465022345640448809989996240779648828083011864331486161711466,465025412098110237229836371321589310335568548683407960748394,465025405115273827384309806400378367264018117278756650791274,465025380421470998517127498839059760413489082162681569784170,0,413161109835514308387470840708906165807044262022019577949513,464533480731519897089052124888266371303348838524170907561280,0,0
]
def part (r c : V) (i : Fin 23) (d : Nat) : V :=
  ⟨((front[20*r.val+c.val]! >>> (10*i.val+d)) % 32) % 20, Nat.mod_lt _ (by decide)⟩
def who (r c : V) (s : Bool × V) : Nat :=
  (back[20*r.val+c.val]! >>> (5*(s.2.val + (if s.1 then 20 else 0)))) % 32
def ok (r c : V) (i : Fin 23) : Prop :=
  let u := part r c i 0
  let v := part r c i 5
  v ∈ nb u ∧ (u ≠ r → who r c (false,u) = i.val) ∧ (v ≠ c → who r c (true,v) = i.val)
instance (r c : V) (i : Fin 23) : Decidable (ok r c i) := by unfold ok; infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row0 : ∀ c : V, c∉nb 0 → ∀ z, ok 0 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row1 : ∀ c : V, c∉nb 1 → ∀ z, ok 1 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row2 : ∀ c : V, c∉nb 2 → ∀ z, ok 2 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row3 : ∀ c : V, c∉nb 3 → ∀ z, ok 3 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row4 : ∀ c : V, c∉nb 4 → ∀ z, ok 4 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row5 : ∀ c : V, c∉nb 5 → ∀ z, ok 5 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row6 : ∀ c : V, c∉nb 6 → ∀ z, ok 6 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row7 : ∀ c : V, c∉nb 7 → ∀ z, ok 7 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row8 : ∀ c : V, c∉nb 8 → ∀ z, ok 8 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row9 : ∀ c : V, c∉nb 9 → ∀ z, ok 9 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row10 : ∀ c : V, c∉nb 10 → ∀ z, ok 10 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row11 : ∀ c : V, c∉nb 11 → ∀ z, ok 11 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row12 : ∀ c : V, c∉nb 12 → ∀ z, ok 12 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row13 : ∀ c : V, c∉nb 13 → ∀ z, ok 13 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row14 : ∀ c : V, c∉nb 14 → ∀ z, ok 14 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row15 : ∀ c : V, c∉nb 15 → ∀ z, ok 15 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row16 : ∀ c : V, c∉nb 16 → ∀ z, ok 16 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row17 : ∀ c : V, c∉nb 17 → ∀ z, ok 17 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row18 : ∀ c : V, c∉nb 18 → ∀ z, ok 18 c z := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem row19 : ∀ c : V, c∉nb 19 → ∀ z, ok 19 c z := by decide +kernel
theorem allOK (r c : V) (ne : c ∉ nb r) (z : Fin 23) : ok r c z := by
  fin_cases r
  · exact row0 c ne z
  · exact row1 c ne z
  · exact row2 c ne z
  · exact row3 c ne z
  · exact row4 c ne z
  · exact row5 c ne z
  · exact row6 c ne z
  · exact row7 c ne z
  · exact row8 c ne z
  · exact row9 c ne z
  · exact row10 c ne z
  · exact row11 c ne z
  · exact row12 c ne z
  · exact row13 c ne z
  · exact row14 c ne z
  · exact row15 c ne z
  · exact row16 c ne z
  · exact row17 c ne z
  · exact row18 c ne z
  · exact row19 c ne z
theorem mixed (S : Finset (Bool × V))
    (cover : ∀ r c : V, c ∈ nb r → (false,r) ∈ S ∨ (true,c) ∈ S)
    (r c : V) (hr : (false,r) ∉ S) (hc : (true,c) ∉ S) : 23 ≤ S.card := by
  classical
  have ne : c ∉ nb r := fun hv => (cover r c hv).elim hr hc
  have pick (i : Fin 23) : ∃ t : ↥S, who r c t.val = i.val := by
    obtain ⟨good,left,right⟩ := allOK r c ne i
    rcases cover _ _ good with hm|hm
    · exact ⟨⟨_,hm⟩,left (fun eq => hr (eq ▸ hm))⟩
    · exact ⟨⟨_,hm⟩,right (fun eq => hc (eq ▸ hm))⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext ((hf i).symm.trans (eq ▸ hf j))
  simpa using Fintype.card_le_of_injective f inj
theorem whole (S : Finset (Bool × V))
    (cover : ∀ r c : V, c ∈ nb r → (false,r) ∈ S ∨ (true,c) ∈ S)
    (small : S.card ≤ 22) : (∀ r : V, (false,r) ∈ S) ∨ (∀ c : V, (true,c) ∈ S) := by
  classical
  by_contra! h
  obtain ⟨⟨r,hr⟩,c,hc⟩ := h
  have := mixed S cover r c hr hc
  omega
end PEqualNP.Outside.L_meta_9838.MixedCover

namespace PEqualNP.Outside.L_meta_9838.Augmented
open Finset SentinelBank AnyBank ColorCapacity SharedRoute

def broad {k} (A B : Fin k → Finset V) (c : V) : Finset V :=
  (univ.filter fun j => B j={c} ∧ 1 < (clean (A j) (B j)).card).biUnion A

def simple (W : V → Finset V) :=
  ∀ c d a b : V, a∈W c → b∈W c → a∈W d → b∈W d → a≠b → c=d

def has (W : V → Finset V) (p q : P) : Bool :=
  (p.1 == q.1) && (if p.1 then decide (q.2∈W p.2) else decide (q.2∈nb p.2))

theorem square {W : V → Finset V} (h : simple W) (p q a b : P)
    (pa : has W p a=true) (pb : has W p b=true)
    (qa : has W q a=true) (qb : has W q b=true) (ne : a≠b) : p=q := by
  obtain ⟨p,i⟩ := p
  obtain ⟨q,j⟩ := q
  obtain ⟨a,u⟩ := a
  obtain ⟨b,v⟩ := b
  cases p <;> cases q <;> cases a <;> cases b <;> simp_all [has]
  · exact (rect pa pb qa qb).resolve_right ne
  · exact h _ _ _ _ pa pb qa qb ne

noncomputable def arrangement (W : V → Finset V) (h : simple W) (m : F → Bool)
    (hb : ∀ i, m i=true → rr i∈ W (cc i)) : Layout where
  row := sr m
  col := sc m
  has := has W
  flags := (orient m).flags
  edgeHere := by
    intro i
    cases e : m i <;> simp [sr,sc,e,has,onEdge,hb i]
  common := square h

theorem off (W : V → Finset V) (b : Bool) {S : Finset V} (p : P)
    (all : ∀ v ∈ S, has W p (b,v) = true) : shore b S (fun q => !has W p q) = false := by
  apply decide_eq_false
  rintro ⟨v,hv,bad⟩
  simp [all v hv] at bad

theorem mass {k n} (A B : Fin k → Finset V) (decode : Finset (Fin k) → Prop)
    (computes : ∀ R C, decode (active A B R C) ↔ target R C)
    (h : simple (broad A B)) {bank : List Signal} (built : Built bank n)
    (rows : ∀ j, shore true (A j) ∈ bank) (cols : ∀ j, shore false (B j) ∈ bank) :
    95 ≤ k+n := by
  classical
  choose own ha hb sub using fun i : F =>
    edgeFeature nb A B decode computes (rr i) (cc i) (onEdge i)
  let vertical (j : Fin k) : Bool := decide (1 < (clean (A j) (B j)).card)
  let mode (i : F) : Bool := vertical (own i)
  let port (j : Fin k) : Signal := if vertical j then shore true (A j) else shore false (B j)
  have vs (j : Fin k) (v : vertical j=true) : 1 < (clean (A j) (B j)).card := of_decide_eq_true v
  have hs (j : Fin k) (v : vertical j=false) : (clean (A j) (B j)).card ≤ 1 := by
    have hx : ¬ 1 < (clean (A j) (B j)).card := of_decide_eq_false v
    omega
  have ac (i : F) : rr i ∈ clean (A (own i)) (B (own i)) := mem_filter.mpr ⟨ha i,sub i⟩
  have single (i : F) (vm : mode i=true) : B (own i) = {cc i} := by
    ext v
    exact ⟨fun hv => mem_singleton.mpr (card_le_one.mp (tiny (vs _ vm)) _ hv _ (hb i)),
      fun hv => (mem_singleton.mp hv) ▸ hb i⟩
  have upto (i : F) (vm : mode i=true) : A (own i) ⊆ broad A B (cc i) := by
    intro v hv
    exact mem_biUnion.mpr ⟨own i,mem_filter.mpr ⟨mem_univ _,single i vm,vs _ vm⟩,hv⟩
  letI : Layout := arrangement (broad A B) h mode (fun i vi => upto i vi (ha i))
  have centers (i j : F) (eq : own i = own j) : sr mode i = sr mode j := by
    have mi : mode i = mode j := congrArg vertical eq
    cases vi : vertical (own i) with
    | true =>
      have vj : vertical (own j)=true := eq ▸ vi
      have bc := card_le_one.mp (tiny (vs _ vi)) (cc i) (hb i) (cc j) (by simpa only [eq] using hb j)
      simp [sr,mode,vi,vj,bc]
    | false =>
      have vj : vertical (own j)=false := eq ▸ vi
      have ar := card_le_one.mp (hs _ vi) (rr i) (ac i) (rr j) (by simpa only [eq] using ac j)
      simp [sr,mode,vi,vj,ar]
  have fire (i : F) : fires (port (own i)) i := by
    change port (own i) (one (sc mode i)) = true ∧ port (own i) (fun q => !has (broad A B) (sr mode i) q) = false
    cases vi : vertical (own i) with
    | false =>
      simp only [sc,sr,mode,port,vi,Bool.false_eq_true,ite_false]
      refine ⟨shoreOn false (hb i),off _ false _ ?_⟩
      intro v hv
      simpa [has] using sub i hv
    | true =>
      simp only [sc,sr,mode,port,vi,ite_true]
      refine ⟨shoreOn true (ha i),off _ true _ ?_⟩
      intro v hv
      simpa [has] using upto i vi hv
  have avail (j) : port j ∈ bank := by
    cases e : vertical j <;> simp [port,e,cols,rows]
  exact routed built own port avail centers fire

end PEqualNP.Outside.L_meta_9838.Augmented

namespace PEqualNP.Outside.L_meta_9838.AugmentedReverse
open Finset SentinelBank AnyBank ColorCapacity SharedRoute

def tn (c : V) : Finset V := univ.filter fun r => c∈nb r
def cleanT (B A : Finset V) := B.filter fun c => A ⊆ tn c
noncomputable def srT (mode : F → Bool) (i : F) : P := if mode i then (false,rr i) else (true,cc i)
noncomputable def scT (mode : F → Bool) (i : F) : P := if mode i then (false,cc i) else (true,rr i)
theorem tinyT {A B : Finset V} (multi : 1<(cleanT A B).card) : B.card≤1 := by
  apply card_le_one.mpr
  intro u hu v hv
  by_contra ne
  obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp multi
  have p := (mem_filter.mp hr).2
  have q := (mem_filter.mp hs).2
  exact rs ((rect (mem_filter.mp (p hu)).2 (mem_filter.mp (q hu)).2
    (mem_filter.mp (p hv)).2 (mem_filter.mp (q hv)).2).resolve_left ne)
def broad {k} (A B : Fin k → Finset V) (c : V) : Finset V :=
  (univ.filter fun j => B j={c} ∧ 1 < (cleanT (A j) (B j)).card).biUnion A

def simple (W : V → Finset V) :=
  ∀ c d a b : V, a∈W c → b∈W c → a∈W d → b∈W d → a≠b → c=d

def has (W : V → Finset V) (p q : P) : Bool :=
  (p.1 == q.1) && (if p.1 then decide (q.2∈tn p.2) else decide (q.2∈W p.2))

theorem square {W : V → Finset V} (h : simple W) (p q a b : P)
    (pa : has W p a=true) (pb : has W p b=true)
    (qa : has W q a=true) (qb : has W q b=true) (ne : a≠b) : p=q := by
  obtain ⟨p,i⟩ := p
  obtain ⟨q,j⟩ := q
  obtain ⟨a,u⟩ := a
  obtain ⟨b,v⟩ := b
  cases p <;> cases q <;> cases a <;> cases b <;> simp_all [has]
  · exact h _ _ _ _ pa pb qa qb ne
  · exact (rect (mem_filter.mp pa).2 (mem_filter.mp qa).2 (mem_filter.mp pb).2 (mem_filter.mp qb).2).resolve_left ne

noncomputable def arrangement (W : V → Finset V) (h : simple W) (m : F → Bool)
    (hb : ∀ i, m i=true → cc i∈ W (rr i)) : Layout where
  row := srT m
  col := scT m
  has := has W
  flags := by
    intro i j R C
    cases hi : m i <;> cases hj : m j <;> simp_all [srT,scT]
    · exact distinct i j C R
    · exact distinct i j R C
  edgeHere := by
    intro i
    cases e : m i <;> simp [srT,scT,e,has,tn,onEdge,hb i]
  common := square h

theorem off (W : V → Finset V) (b : Bool) {S : Finset V} (p : P)
    (all : ∀ v ∈ S, has W p (b,v) = true) : shore b S (fun q => !has W p q) = false := by
  apply decide_eq_false
  rintro ⟨v,hv,bad⟩
  simp [all v hv] at bad

theorem mass {k n} (A B : Fin k → Finset V) (decode : Finset (Fin k) → Prop)
    (computes : ∀ R C, decode (active B A R C) ↔ target R C)
    (h : simple (broad A B)) {bank : List Signal} (built : Built bank n)
    (rows : ∀ j, shore false (A j) ∈ bank) (cols : ∀ j, shore true (B j) ∈ bank) :
    95 ≤ k+n := by
  classical
  choose own hb ha sub using fun i : F =>
    Saturation.colWitness B A decode computes (rr i) (cc i) (onEdge i)
  let vertical (j : Fin k) : Bool := decide (1 < (cleanT (A j) (B j)).card)
  let mode (i : F) : Bool := vertical (own i)
  let port (j : Fin k) : Signal := if vertical j then shore false (A j) else shore true (B j)
  have vs (j : Fin k) (v : vertical j=true) : 1 < (cleanT (A j) (B j)).card := of_decide_eq_true v
  have hs (j : Fin k) (v : vertical j=false) : (cleanT (A j) (B j)).card ≤ 1 := by
    have hx : ¬ 1 < (cleanT (A j) (B j)).card := of_decide_eq_false v
    omega
  have ac (i : F) : cc i ∈ cleanT (A (own i)) (B (own i)) := mem_filter.mpr ⟨ha i,sub i⟩
  have single (i : F) (vm : mode i=true) : B (own i) = {rr i} := by
    ext v
    exact ⟨fun hv => mem_singleton.mpr (card_le_one.mp (tinyT (vs _ vm)) _ hv _ (hb i)),
      fun hv => (mem_singleton.mp hv) ▸ hb i⟩
  have upto (i : F) (vm : mode i=true) : A (own i) ⊆ broad A B (rr i) := by
    intro v hv
    exact mem_biUnion.mpr ⟨own i,mem_filter.mpr ⟨mem_univ _,single i vm,vs _ vm⟩,hv⟩
  letI : Layout := arrangement (broad A B) h mode (fun i vi => upto i vi (ha i))
  have centers (i j : F) (eq : own i = own j) : srT mode i = srT mode j := by
    have mi : mode i = mode j := congrArg vertical eq
    cases vi : vertical (own i) with
    | true =>
      have vj : vertical (own j)=true := eq ▸ vi
      have bc := card_le_one.mp (tinyT (vs _ vi)) (rr i) (hb i) (rr j) (by simpa only [eq] using hb j)
      simp [srT,mode,vi,vj,bc]
    | false =>
      have vj : vertical (own j)=false := eq ▸ vi
      have ar := card_le_one.mp (hs _ vi) (cc i) (ac i) (cc j) (by simpa only [eq] using ac j)
      simp [srT,mode,vi,vj,ar]
  have fire (i : F) : fires (port (own i)) i := by
    change port (own i) (one (scT mode i)) = true ∧ port (own i) (fun q => !has (broad A B) (srT mode i) q) = false
    cases vi : vertical (own i) with
    | false =>
      simp only [scT,srT,mode,port,vi,Bool.false_eq_true,ite_false]
      refine ⟨shoreOn true (hb i),off _ true _ ?_⟩
      intro v hv
      simpa [has,tn,Saturation.cn] using sub i hv
    | true =>
      simp only [scT,srT,mode,port,vi,ite_true]
      refine ⟨shoreOn false (ha i),off _ false _ ?_⟩
      intro v hv
      simpa [has] using upto i vi hv
  have avail (j) : port j ∈ bank := by
    cases e : vertical j <;> simp [port,e,cols,rows]
  exact routed built own port avail centers fire

end PEqualNP.Outside.L_meta_9838.AugmentedReverse

namespace PEqualNP.Outside.L_meta_9838.RectangleGeometry
open Finset SentinelBank
abbrev I := Fin 22
abbrev Nhood := V → Finset V
abbrev Point := Bool × V
def dual (N : Nhood) (c : V) := univ.filter fun r => c ∈ N r
def cleanG (N : Nhood) (A B : Finset V) := A.filter fun r => B ⊆ N r
def simple (W : Nhood) := ∀ c d a b : V, a∈W c → b∈W c → a∈W d → b∈W d → a≠b → c=d
def aug (N : Nhood) (A B : I → Finset V) (c : V) :=
  (univ.filter fun j => B j={c} ∧ 1 < (cleanG N (A j) (B j)).card).biUnion A
def covers (N : Nhood) (A B : I → Finset V) :=
  ∀ r c : V, c∈N r → ∃ j, r∈cleanG N (A j) (B j) ∧ c∈B j
def whole (N : Nhood) := ∀ S : Finset Point,
  (∀ r c : V, c∈N r → (false,r) ∈ S ∨ (true,c) ∈ S) →
  S.card≤22 → (∀ r : V,(false,r) ∈ S) ∨ ∀ c : V,(true,c) ∈ S
def live (N : Nhood) (A B : I → Finset V) :=
  univ.filter fun j => (B j).Nonempty ∧ (cleanG N (A j) (B j)).Nonempty
noncomputable def pick (S : Finset V) : V := if h : S.Nonempty then h.choose else 0
theorem pick_mem {S : Finset V} (hs : S.Nonempty) : pick S ∈ S := by
  simpa only [pick,dif_pos hs] using hs.choose_spec
noncomputable def center (N : Nhood) (A B : I → Finset V) (j : I) : Point :=
  if 1 < (cleanG N (A j) (B j)).card then (true, pick (B j)) else (false, pick (cleanG N (A j) (B j)))

theorem smallB {N : Nhood} (linear : simple N) (A B : Finset V)
    (multi : 1 < (cleanG N A B).card) : B.card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ne
  rcases one_lt_card.mp multi with ⟨r,hr,s,hs,rs⟩
  have p := (mem_filter.mp hr).2
  have q := (mem_filter.mp hs).2
  exact rs (linear _ _ _ _ (p ha) (p hb) (q ha) (q hb) ne)

theorem broken {N : Nhood} (sq : simple N) (A B : I → Finset V) (h : ¬simple (aug (dual N) B A)) :
    ∃ j, j ∉ live N A B := by
  classical
  by_contra! hAll
  apply h
  have safe (r v : V) (hv : v∈aug (dual N) B A r) : v∈N r := by
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
    have one := (mem_filter.mp hj).2.1
    obtain ⟨s,hs⟩ := (mem_filter.mp (hAll j)).2.2
    have sr : s=r := mem_singleton.mp (one ▸ (mem_filter.mp hs).1)
    exact sr ▸ (mem_filter.mp hs).2 hv
  intro r s a b ra rb sa sb ne
  exact sq _ _ _ _ (safe _ _ ra) (safe _ _ rb) (safe _ _ sa) (safe _ _ sb) ne

theorem singleCols (N : Nhood) (sq : simple N) (all : whole N)
    (A B : I → Finset V) (cv : covers N A B)
    (nonlinear : ¬simple (aug N A B)) (dead : ∃ j, j∉live N A B) :
    ∀ c, ∃ j, B j={c} := by
  classical
  let S := (live N A B).image (center N A B)
  have coversS (r c : V) (e : c∈N r) : (false,r)∈S ∨ (true,c)∈S := by
    obtain ⟨j,hr,hc⟩ := cv r c e
    have lb : (B j).Nonempty := ⟨c,hc⟩
    have lr : (cleanG N (A j) (B j)).Nonempty := ⟨r,hr⟩
    have lj : j∈live N A B := mem_filter.mpr ⟨mem_univ _,lb,lr⟩
    by_cases v : 1 < (cleanG N (A j) (B j)).card
    · have eq := card_le_one.mp (smallB sq _ _ v) _ (pick_mem lb) _ hc
      exact Or.inr (mem_image.mpr ⟨j,lj,by simp [center,v,eq]⟩)
    · have eq := card_le_one.mp (Nat.le_of_not_gt v) _ (pick_mem lr) _ hr
      exact Or.inl (mem_image.mpr ⟨j,lj,by simp [center,v,eq]⟩)
  obtain ⟨j0,hj0⟩ := dead
  have sub : live N A B ⊆ (univ : Finset I).erase j0 := by
    intro j hj
    exact mem_erase.mpr ⟨fun eq => hj0 (eq ▸ hj),mem_univ _⟩
  have cap : S.card ≤ 21 := by
    have le := (card_image_le (s:=live N A B) (f:=center N A B)).trans (card_le_card sub)
    simpa [S,I] using le
  have owned {c a : V} (ha : a ∈ aug N A B c) : (true,c) ∈ S := by
    obtain ⟨j,hj,_⟩ := mem_biUnion.mp ha
    obtain ⟨one,multi⟩ := (mem_filter.mp hj).2
    have b : (B j).Nonempty := one ▸ singleton_nonempty c
    have ll : (cleanG N (A j) (B j)).Nonempty := card_pos.mp (by omega)
    have eq : pick (B j) = c := by
      apply mem_singleton.mp
      rw [←one]
      exact pick_mem b
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,b,ll⟩,by simp [center,multi,eq]⟩
  rcases all S coversS (by omega) with R|C
  · unfold simple at nonlinear
    push_neg at nonlinear
    obtain ⟨c,d,a,b,ac,_,ad,_,_,cd⟩ := nonlinear
    let L : Finset Point := (univ : Finset V).image (Prod.mk false)
    have lower : insert (true,c) (insert (true,d) L) ⊆ S := by
      apply insert_subset (owned ac)
      apply insert_subset (owned ad)
      intro t ht
      obtain ⟨r,_,rfl⟩ := mem_image.mp ht
      exact R r
    have dc : (true,c) ≠ (true,d) := fun eq => cd (congrArg Prod.snd eq)
    have cardL : L.card=20 := by
      rw [show L=(univ : Finset V).image (Prod.mk false) from rfl,card_image_of_injective]
      · simp [V]
      · exact fun _ _ eq => congrArg Prod.snd eq
    have nd (x : V) : (true,x) ∉ L := by simp [L]
    have lc := card_le_card lower
    rw [card_insert_of_notMem (by simp [dc,nd]),card_insert_of_notMem (nd d),cardL] at lc
    omega
  · intro c
    obtain ⟨j,lj,eq⟩ := mem_image.mp (C c)
    have b := (mem_filter.mp lj).2.1
    by_cases hv : 1 < (cleanG N (A j) (B j)).card
    · have pc : pick (B j) = c := by simpa [center,hv] using eq
      refine ⟨j,?_⟩
      ext z
      have uniq := card_le_one.mp (smallB sq _ _ hv)
      exact ⟨fun hz => mem_singleton.mpr ((uniq _ hz _ (pick_mem b)).trans pc),
        fun hz => (mem_singleton.mp hz) ▸ pc ▸ pick_mem b⟩
    · simp [center,hv] at eq
end PEqualNP.Outside.L_meta_9838.RectangleGeometry

namespace PEqualNP.Outside.L_meta_9838.RectangleGeometry
open Finset SentinelBank
abbrev I22 := Fin 22
def cset (N : V → Finset V) (A B : Finset V) := A.filter fun r => B ⊆ N r

theorem overfull (A B : I22 → Finset V)
    (cov : ∀ r c : V, c∈nb r → ∃ j, r∈cset nb (A j) (B j) ∧ c∈B j)
    (rows : ∀ r : V, ∃ j, A j={r}) (cols : ∀ c : V, ∃ j, B j={c}) : False := by
  classical
  choose f hf using rows
  choose g hg using cols
  have oneinj {H : I22 → Finset V} {k : V → I22} (h : ∀ r, H (k r)={r}) : Function.Injective k := by
    intro x y he
    have eq : ({x} : Finset V)={y} := (h x).symm.trans (he ▸ h y)
    simpa using eq
  let R : Finset I22 := univ.image f
  let C : Finset I22 := univ.image g
  let W : Finset I22 := (univ \ R) ∪ (univ \ C)
  have sizeR : R.card=20 := by simp [R,card_image_of_injective _ (oneinj hf),V]
  have sizeC : C.card=20 := by simp [C,card_image_of_injective _ (oneinj hg),V]
  have small : W.card≤4 := by
    have h := card_union_le (univ \ R) (univ \ C)
    simpa [W,card_sdiff_of_subset (subset_univ _),sizeR,sizeC,I22] using h
  let F (i : I22) := (cset nb (A i) (B i)).product (B i)
  have big (i : I22) : (F i).card≤5 := by
    by_cases h : 1 < (cset nb (A i) (B i)).card
    · obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp h
      have sub : B i ⊆ nb r ∩ nb s := fun v hv => mem_inter.mpr ⟨(mem_filter.mp hr).2 hv,(mem_filter.mp hs).2 hv⟩
      have one := (card_le_card sub).trans (linear r s rs)
      by_cases null : B i=∅
      · simp [F,null]
      obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr null
      have incl : cset nb (A i) (B i) ⊆ univ.filter (fun v => c∈nb v) := by
        intro v hv
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2 hc⟩
      have max : ∀ c : V, (univ.filter (fun v : V => c∈nb v)).card ≤ 5 := by decide +kernel
      have lim := (card_le_card incl).trans (max c)
      exact (card_product _ _).le.trans ((Nat.mul_le_mul lim one).trans (by decide))
    · have one := Nat.le_of_not_gt h
      by_cases null : cset nb (A i) (B i)=∅
      · simp [F,null]
      obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr null
      have cap : ∀ r : V, (nb r).card≤5 := by decide +kernel
      have lim := (card_le_card (mem_filter.mp hr).2).trans (cap r)
      exact (card_product _ _).le.trans ((Nat.mul_le_mul one lim).trans (by decide))
  have rest (i : I22) (hi : i∈univ \ W) : (F i).card≤1 := by
    have r : i∈R := by simpa [W] using (not_or.mp (show ¬(i∈univ \ R ∨ i∈univ \ C) from fun e => (mem_sdiff.mp hi).2 (mem_union.mpr e))).1
    have c : i∈C := by simpa [W] using (not_or.mp (show ¬(i∈univ \ R ∨ i∈univ \ C) from fun e => (mem_sdiff.mp hi).2 (mem_union.mpr e))).2
    obtain ⟨x,_,ex⟩ := mem_image.mp r
    obtain ⟨y,_,ey⟩ := mem_image.mp c
    have one : (A i).card=1 := by rw [←ex,hf x,card_singleton]
    have two : (B i).card=1 := by rw [←ey,hg y,card_singleton]
    have ac := card_le_card (filter_subset (fun p => B i ⊆ nb p) (A i))
    rw [one] at ac
    simpa [F,card_product,two,cset] using ac
  have sub : cells ⊆ univ.biUnion F := by
    rintro ⟨r,c⟩ hc
    obtain ⟨j,ha,hb⟩ := cov r c (mem_filter.mp hc).2
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_product.mpr ⟨ha,hb⟩⟩
  have num := (card_le_card sub).trans (card_biUnion_le)
  rw [card95] at num
  have boundW : ∑ i ∈ W, (F i).card ≤ 4*5 := calc
    _ ≤ ∑ _i ∈ W, 5 := sum_le_sum fun i _ => big i
    _ = W.card*5 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ small
  have boundT : ∑ i ∈ univ \ W, (F i).card ≤ 22 := calc
    _ ≤ ∑ _i ∈ univ \ W, 1 := sum_le_sum rest
    _ = (univ \ W).card := by simp
    _ ≤ 22 := by simpa [I22] using card_le_card (sdiff_subset (s:=univ) (t:=W))
  rw [← sum_sdiff (subset_univ W)] at num
  omega
end PEqualNP.Outside.L_meta_9838.RectangleGeometry

namespace PEqualNP.Outside.L_meta_9838.RectangleGeometry
open Finset SentinelBank ColorCapacity SharedRoute

theorem flipWhole : whole (dual nb) := by
  classical
  intro S h hs
  let flip (p : Point) : Point := (!p.1,p.2)
  have mem (b : Bool) (x : V) : (b,x)∈S.image flip ↔ (!b,x)∈S := by
    constructor
    · intro hx
      obtain ⟨⟨d,y⟩,hy,e⟩ := mem_image.mp hx
      have be : !d=b := congrArg Prod.fst e
      have ve : y=x := congrArg Prod.snd e
      subst y
      subst b
      simpa using hy
    · intro hx
      exact mem_image.mpr ⟨(!b,x),hx,by simp [flip]⟩
  have cov (r c : V) (he : c∈nb r) : (false,r) ∈ S.image flip ∨ (true,c) ∈ S.image flip := by
    rcases h c r (mem_filter.mpr ⟨mem_univ _,he⟩) with x|x
    · exact Or.inr ((mem true c).mpr x)
    · exact Or.inl ((mem false r).mpr x)
  rcases MixedCover.whole _ cov (card_image_le.trans hs) with x|x
  · exact Or.inr fun r => (mem false r).mp (x r)
  · exact Or.inl fun c => (mem true c).mp (x c)

theorem price22 (A B : Fin 22 → Finset V) (dec : Finset (Fin 22) → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ target R C)
    {bank : List Signal} {n : Nat} (built : Built bank n)
    (rows : ∀ j, shore true (A j) ∈ bank) (cols : ∀ j, shore false (B j) ∈ bank) : 73 ≤ n := by
  classical
  by_cases fw : simple (aug nb A B)
  · have := Augmented.mass A B dec h fw built rows cols
    omega
  by_cases rev : simple (aug (dual nb) B A)
  · have := AugmentedReverse.mass B A dec h rev built cols rows
    omega
  have sq : simple nb := fun r s a b pa pb qa qb ne => (rect pa pb qa qb).resolve_right ne
  have st : simple (dual nb) := fun r s a b pa pb qa qb ne =>
    (rect (mem_filter.mp pa).2 (mem_filter.mp qa).2 (mem_filter.mp pb).2 (mem_filter.mp qb).2).resolve_left ne
  have dd : dual (dual nb) = nb := by funext r; ext c; simp [dual]
  have C : covers nb A B := by
    intro r c hr
    obtain ⟨j,ha,hb,hs⟩ := AnyBank.edgeFeature nb A B dec h r c hr
    exact ⟨j,mem_filter.mpr ⟨ha,hs⟩,hb⟩
  have Ct : covers (dual nb) B A := by
    intro c r hc
    obtain ⟨j,ha,hb,hs⟩ := Saturation.colWitness A B dec h r c (mem_filter.mp hc).2
    exact ⟨j,mem_filter.mpr ⟨hb,hs⟩,ha⟩
  have ca := singleCols nb sq MixedCover.whole A B C fw (broken sq A B rev)
  have ra := singleCols (dual nb) st flipWhole B A Ct rev (broken st B A (by simpa only [dd] using fw))
  exact False.elim (overfull A B C ra ca)
end PEqualNP.Outside.L_meta_9838.RectangleGeometry
