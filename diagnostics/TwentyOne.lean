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

namespace PEqualNP.Outside.L_meta_9838.TwentyOne
open Finset SentinelBank AnyBank
abbrev Hood := V → Finset V
def dual (N : Hood) (c : V) : Finset V := univ.filter fun r => c ∈ N r
def square (N : Hood) := ∀ {p q a b : V}, a ∈ N p → b ∈ N p → a ∈ N q → b ∈ N q → p=q ∨ a=b
def valid (N : Hood) (m : V → V) := Function.Injective m ∧ ∀ r, m r ∈ N r
def full (N : Hood) := ∀ r c, c ∈ N r → ∃ m, valid N m ∧ m r = c
def tracks (N : Hood) (A B : Finset V) := ∀ m, valid N m →
    ∃ r, r ∈ A ∧ m r ∈ B ∧ B ⊆ N r
abbrev Cover (N : Hood) (A B : V → Finset V) := ∀ r c, c∈N r → ∃ j, r∈A j ∧ c∈B j ∧ B j⊆N r
theorem owners (N : Hood) (sq : square N) (A B : V → Finset V)
    (h : Cover N A B) (j : V) :
    tracks N (A j) (B j) := by
  intro m hm
  choose who ha hb hc using fun r => h r (m r) (hm.2 r)
  have inj : Function.Injective who := by
    intro r s eq
    have mr : m r ∈ B (who s) := eq ▸ hb r
    have ms : m s ∈ B (who r) := eq.symm ▸ hb s
    rcases sq (hc r (hb r)) (hc r ms) (hc s mr) (hc s (hb s)) with w|w
    · exact w
    · exact hm.1 w
  obtain ⟨r,rfl⟩ := (Finite.injective_iff_surjective.mp inj) j
  exact ⟨r,ha r,hb r,hc r⟩

theorem thick (N : Hood) (sq : square N) (allEdges : full N) (A B : Finset V)
    (many : 1 < B.card) (t : tracks N A B) (m : V → V) (hm : valid N m) :
    ∃ r ∈ A, B = N r := by
  obtain ⟨r,hr,_,sub⟩ := t m hm
  refine ⟨r,hr,Subset.antisymm sub ?_⟩
  intro c edge
  obtain ⟨p,hp,pc⟩ := allEdges r c edge
  obtain ⟨s,_,hs,other⟩ := t p hp
  have eq : r=s := by
    by_contra ne
    have small : B.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
      (sq (sub ha) (sub hb) (other ha) (other hb)).resolve_left ne
    omega
  simpa only [←eq,pc] using hs

def rowMatch : Fin 8 → V → V := ![![0,18,2,8,9,10,5,14,13,16,6,7,17,12,19,11,15,1,4,3], ![5,18,1,2,4,12,6,3,7,8,9,10,19,0,13,11,16,17,14,15], ![7,18,19,10,11,1,2,6,4,9,15,16,8,13,14,0,12,3,17,5], ![17,6,9,8,3,5,13,7,15,14,10,11,12,0,19,1,2,16,4,18], ![0,1,7,3,4,10,6,14,8,5,17,18,11,9,13,15,12,16,2,19], ![17,8,2,0,9,1,5,6,4,16,15,7,19,18,10,11,12,13,14,3], ![7,1,19,0,11,4,5,12,15,8,6,16,17,9,10,14,2,13,18,3], ![17,8,19,2,9,5,11,7,13,14,6,16,12,18,10,0,15,1,4,3]]
set_option maxHeartbeats 2000000 in
theorem rowOk (i : Fin 8) : valid nb (rowMatch i) := by
  have hi : ∀ k a b, rowMatch k a = rowMatch k b → a=b := by decide +kernel
  have he : ∀ k r, rowMatch k r ∈ nb r := by decide +kernel
  exact ⟨hi i,he i⟩
set_option maxHeartbeats 2000000 in
theorem rowFull : full nb := by
  have deck : ∀ r c, c ∈ nb r → ∃ i, rowMatch i r=c := by decide +kernel
  intro r c edge
  obtain ⟨i,ok⟩ := deck r c edge
  exact ⟨rowMatch i,rowOk i,ok⟩
def colMatch : Fin 8 → V → V := ![![0,17,2,19,18,6,10,11,3,4,5,15,13,8,7,16,9,12,1,14], ![13,2,3,7,4,0,6,8,9,10,11,15,5,14,18,19,16,17,1,12], ![15,5,6,17,8,19,7,0,12,9,3,4,16,13,14,10,11,18,1,2], ![13,15,16,4,18,5,1,7,3,2,10,11,12,6,9,8,17,0,19,14], ![0,1,18,3,4,9,6,2,8,13,5,12,16,14,7,15,17,10,11,19], ![3,5,2,19,8,6,7,11,1,4,14,15,16,17,18,10,9,0,13,12], ![3,1,16,19,5,6,10,0,9,13,14,4,7,17,15,8,11,12,18,2], ![15,17,3,19,18,5,10,7,1,4,14,6,12,8,9,16,11,0,13,2]]
set_option maxHeartbeats 2000000 in
theorem colOk (i : Fin 8) : valid (dual nb) (colMatch i) := by
  have hi : ∀ k a b, colMatch k a = colMatch k b → a=b := by decide +kernel
  have he : ∀ k r, colMatch k r ∈ (dual nb) r := by decide +kernel
  exact ⟨hi i,he i⟩
set_option maxHeartbeats 2000000 in
theorem colFull : full (dual nb) := by
  have deck : ∀ r c, c ∈ (dual nb) r → ∃ i, colMatch i r=c := by decide +kernel
  intro r c edge
  obtain ⟨i,ok⟩ := deck r c edge
  exact ⟨colMatch i,colOk i,ok⟩

theorem nsq : square nb := by
  intro p q a b pa pb qa qb
  by_cases h : p=q
  · exact Or.inl h
  · exact Or.inr (card_le_one.mp (linear p q h) a (mem_inter.mpr ⟨pa,qa⟩) b (mem_inter.mpr ⟨pb,qb⟩))
theorem csq : square (dual nb) := by
  intro p q a b pa pb qa qb
  exact (nsq (mem_filter.mp pa).2 (mem_filter.mp qa).2 (mem_filter.mp pb).2 (mem_filter.mp qb).2).symm
def RowKind (N : Hood) (B : V → Finset V) (r : V) := ∃ j, B j = N r
def ColKind (B : V → Finset V) (c : V) := ∃ j, B j = {c}
def linked (N : Hood) := ∀ r : V, ∃ t a b : V, a∈N 0 ∧ a∈N t ∧ b∈N t ∧ b∈N r

theorem ownerMap (N : Hood) (sq : square N) (A B : V → Finset V)
    (h : Cover N A B)
    (m : V→V) (hm : valid N m) :
    ∃ f : V→V, Function.Bijective f ∧ ∀ r, r∈A (f r) ∧ m r∈B (f r) ∧ B (f r)⊆N r := by
  choose f ha hb hc using fun r => h r (m r) (hm.2 r)
  have inj : Function.Injective f := by
    intro r s eq
    have mr : m r ∈ B (f s) := eq ▸ hb r
    have ms : m s ∈ B (f r) := eq.symm ▸ hb s
    exact (sq (hc r (hb r)) (hc r ms) (hc s mr) (hc s (hb s))).elim id (fun e => hm.1 e)
  exact ⟨f,⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun r => ⟨ha r,hb r,hc r⟩⟩

theorem soleNeighbor (N : Hood) (sq : square N) (r s : V) (big : 1 < (N r).card)
    (sub : N r ⊆ N s) : r=s := by
  by_contra ne
  have small : (N r).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    (sq ha hb (sub ha) (sub hb)).resolve_left ne
  omega

theorem oppositeKinds (N : Hood) (sq : square N) (cover : full N) (big : ∀ r, 1 < (N r).card)
    (A B : V → Finset V)
    (h : Cover N A B)
    (r c : V) (edge : c∈N r) : RowKind N B r ↔ ¬ColKind B c := by
  classical
  obtain ⟨m,hm,mc⟩ := cover r c edge
  obtain ⟨f,hf,t⟩ := ownerMap N sq A B h m hm
  constructor
  · rintro ⟨j,hj⟩ ⟨k,hk⟩
    obtain ⟨a,rfl⟩ := hf.2 j
    obtain ⟨b,rfl⟩ := hf.2 k
    have ar : r=a := soleNeighbor N sq r a (big r) (hj ▸ (t a).2.2)
    have bc : m b=c := mem_singleton.mp (hk ▸ (t b).2.1)
    have br := hm.1 (bc.trans mc.symm)
    subst a
    subst b
    have eq : N r = {c} := hj.symm.trans hk
    have bad := big r
    rw [eq,card_singleton] at bad
    omega
  · intro none
    have many : 1 < (B (f r)).card := by
      by_contra! small
      apply none
      refine ⟨f r,?_⟩
      have mem : c∈B (f r) := mc ▸ (t r).2.1
      ext v
      exact ⟨fun hv => mem_singleton.mpr (card_le_one.mp small _ hv _ mem),
        fun hv => (mem_singleton.mp hv) ▸ mem⟩
    obtain ⟨s,_,eq⟩ := thick N sq cover _ _ many (owners N sq A B h (f r)) m hm
    have sr : s=r := soleNeighbor N sq s r (big s) (eq ▸ (t r).2.2)
    exact ⟨f r,sr ▸ eq⟩

theorem uniformKinds (N : Hood) (sq : square N) (cover : full N) (big : ∀ r, 1 < (N r).card)
    (connect : linked N) (A B : V → Finset V)
    (h : Cover N A B)
    (m : V→V) (hm : valid N m) :
    (∀ r, RowKind N B r) ∨ (∀ c, ColKind B c) := by
  classical
  have eq (r s c : V) (pr : c∈N r) (ps : c∈N s) : RowKind N B r ↔ RowKind N B s :=
    (oppositeKinds N sq cover big A B h r c pr).trans
      (oppositeKinds N sq cover big A B h s c ps).symm
  have same (r : V) : RowKind N B 0 ↔ RowKind N B r := by
    obtain ⟨t,a,b,ha,hat,hbt,hb⟩ := connect r
    exact (eq 0 t a ha hat).trans (eq t r b hbt hb)
  by_cases root : RowKind N B 0
  · exact Or.inl fun r => (same r).mp root
  · right
    intro c
    obtain ⟨r,rfl⟩ := (Finite.injective_iff_surjective.mp hm.1) c
    by_contra no
    exact root ((same r).mpr ((oppositeKinds N sq cover big A B h r (m r) (hm.2 r)).mpr no))

def linkRowT : V → V := ![0,2,0,0,2,0,0,0,0,0,0,0,0,0,2,0,2,0,0,0]
def linkRowA : V → V := ![0,7,0,0,7,0,0,0,0,0,0,0,0,0,7,0,7,0,0,0]
def linkRowB : V → V := ![0,1,7,0,9,5,5,7,7,5,17,7,17,0,19,0,2,17,17,5]
theorem connRow : linked nb := by
  have ok : ∀ r : V, linkRowA r ∈ nb 0 ∧ linkRowA r ∈ nb (linkRowT r) ∧
      linkRowB r ∈ nb (linkRowT r) ∧ linkRowB r ∈ nb r := by decide +kernel
  exact fun r => ⟨linkRowT r,linkRowA r,linkRowB r,ok r⟩
theorem bigRow : ∀ r, 1 < (nb r).card := by decide +kernel
def linkColT : V → V := ![0,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,0,1]
def linkColA : V → V := ![0,0,0,0,15,0,15,0,0,0,0,0,0,0,0,0,15,0,0,15]
def linkColB : V → V := ![0,15,3,3,5,0,1,0,3,13,3,15,13,13,15,15,17,0,13,2]
theorem connCol : linked (dual nb) := by
  have ok : ∀ r : V, linkColA r ∈ (dual nb) 0 ∧ linkColA r ∈ (dual nb) (linkColT r) ∧
      linkColB r ∈ (dual nb) (linkColT r) ∧ linkColB r ∈ (dual nb) r := by decide +kernel
  exact fun r => ⟨linkColT r,linkColA r,linkColB r,ok r⟩
theorem bigCol : ∀ r, 1 < ((dual nb) r).card := by decide +kernel
abbrev I := Fin 21

/-- A dirty singleton column forces the suppliers for one whole shore. -/
theorem dirty (A B : I → Finset V) (dec : Finset I → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ target R C)
    (j : I) (c : V) (sing : B j = {c}) (bad : ∃ r ∈ A j, c ∉ nb r) :
    (∀ v, ∃ i, A i = dual nb v) ∨ (∀ r, ∃ i, B i = nb r) := by
  classical
  let S := (univ : Finset I).erase j
  have count : Fintype.card V = Fintype.card ↥S := by
    simp [V,S,I]
  let e : V ≃ ↥S := Fintype.equivOfCardEq count
  let d (u : V) : I := (e u).val
  have rep (i : I) (hi : i ≠ j) : ∃ u, d u = i := by
    let x : ↥S := ⟨i,mem_erase.mpr ⟨hi,mem_univ i⟩⟩
    exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x)⟩
  have cover : Cover (dual nb) (B ∘ d) (A ∘ d) := by
    intro q r hr
    obtain ⟨i,ha,hb,hs⟩ := Saturation.colWitness A B dec h r q (mem_filter.mp hr).2
    have ne : i ≠ j := by
      rintro rfl
      obtain ⟨r0,hr0,hn⟩ := bad
      have eq := mem_singleton.mp (sing ▸ hb)
      exact hn (eq ▸ (mem_filter.mp (hs hr0)).2)
    obtain ⟨u,rfl⟩ := rep i ne
    exact ⟨u,hb,ha,hs⟩
  rcases uniformKinds (dual nb) csq colFull bigCol connCol _ _ cover _ (colOk 0) with full|single
  · exact Or.inl fun v => by obtain ⟨u,hu⟩ := full v; exact ⟨d u,hu⟩
  right
  choose f hf using single
  have inj : Function.Injective f := by
    intro r s eq
    have he : ({r} : Finset V) = {s} := (hf r).symm.trans (eq ▸ hf s)
    simpa using he
  have onto := Finite.injective_iff_surjective.mp inj
  have identify (u r : V) (mem : r∈A (d u)) : u = f r := by
    obtain ⟨v,rfl⟩ := onto u
    have hv : A (d (f v)) = {v} := hf v
    exact congrArg f (mem_singleton.mp (hv ▸ mem)).symm
  intro r
  refine ⟨d (f r),Subset.antisymm ?_ ?_⟩
  · have other : ∃ q ∈ nb r, q ≠ c := by
      by_contra! no
      have small := card_le_one.mpr (fun x hx y hy => (no x hx).trans (no y hy).symm)
      have := bigRow r
      omega
    obtain ⟨q,hq,hn⟩ := other
    obtain ⟨i,ha,hb,hs⟩ := edgeFeature nb A B dec h r q hq
    have ne : i ≠ j := by rintro rfl; exact hn (mem_singleton.mp (sing ▸ hb))
    obtain ⟨u,rfl⟩ := rep i ne
    exact identify u r ha ▸ hs
  · intro q hq
    obtain ⟨u,hb,ha,_⟩ := cover q r (mem_filter.mpr ⟨mem_univ _,hq⟩)
    exact identify u r ha ▸ hb

open ColorCapacity SharedRoute

theorem costFull {bank : List Signal} {n : Nat} (built : Built bank n)
    (full : (∀ c : V, shore true (dual nb c) ∈ bank) ∨
      (∀ r : V, shore false (nb r) ∈ bank)) : 75 ≤ n := by
  classical
  rcases full with all|all
  · let mode : F → Bool := fun _ => true
    letI : Layout := orient mode
    have center (i j : F) (e : cc i = cc j) : sr mode i = sr mode j := by simp [sr,mode,e]
    have fire (i : F) : fires (shore true (dual nb (cc i))) i := by
      change shore true _ (one (sc mode i)) = true ∧ shore true _ (fun q => !rel (sr mode i) q) = false
      simp only [sc,sr,mode,ite_true]
      refine ⟨shoreOn true (mem_filter.mpr ⟨mem_univ _,onEdge i⟩), shoreOff true _ ?_⟩
      intro v hv
      simpa [rel] using (mem_filter.mp hv).2
    have := routed built cc (fun c => shore true (dual nb c)) all center fire
    omega
  · let mode : F → Bool := fun _ => false
    letI : Layout := orient mode
    have center (i j : F) (e : rr i = rr j) : sr mode i = sr mode j := by simp [sr,mode,e]
    have fire (i : F) : fires (shore false (nb (rr i))) i := by
      change shore false _ (one (sc mode i)) = true ∧ shore false _ (fun q => !rel (sr mode i) q) = false
      simp only [sc,sr,mode,Bool.false_eq_true,ite_false]
      refine ⟨shoreOn false (onEdge i), shoreOff false _ ?_⟩
      intro v hv
      simpa [rel] using hv
    have := routed built rr (fun r => shore false (nb r)) all center fire
    omega

theorem price21 (A B : I → Finset V) (dec : Finset I → Prop)
    (h : ∀ R C, dec (active A B R C) ↔ target R C)
    {bank : List Signal} {n : Nat} (built : Built bank n)
    (rows : ∀ j, shore true (A j) ∈ bank) (cols : ∀ j, shore false (B j) ∈ bank) :
    74 ≤ n := by
  classical
  by_cases safe : ∀ j c, B j = {c} → 1 < (clean (A j) (B j)).card → ∀ r∈A j, c∈nb r
  · have := (sharedEncoderCost A B dec h safe built rows cols).1
    omega
  push_neg at safe
  obtain ⟨j,c,sing,_,r,hr,bad⟩ := safe
  have all := dirty A B dec h j c sing ⟨r,hr,bad⟩
  have cost : 75 ≤ n := costFull built (all.imp
    (fun s c => by obtain ⟨i,hi⟩ := s c; rw [←hi]; exact rows i)
    (fun s r0 => by obtain ⟨i,hi⟩ := s r0; rw [←hi]; exact cols i))
  omega

end PEqualNP.Outside.L_meta_9838.TwentyOne
