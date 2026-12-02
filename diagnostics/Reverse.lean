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
      simpa [has] using sub i hv
    | true =>
      simp only [scT,srT,mode,port,vi,ite_true]
      refine ⟨shoreOn false (ha i),off _ false _ ?_⟩
      intro v hv
      simpa [has] using upto i vi hv
  have avail (j) : port j ∈ bank := by
    cases e : vertical j <;> simp [port,e,cols,rows]
  exact routed built own port avail centers fire

end PEqualNP.Outside.L_meta_9838.AugmentedReverse
