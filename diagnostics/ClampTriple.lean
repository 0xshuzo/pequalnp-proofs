import PEqualNP.Defs
namespace Research9755.Star
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
abbrev P := Fin 10
abbrev F := Fin 14
abbrev X := P → Bool
abbrev Signal := X → Bool
def endA : F → P := ![0,0,1,1,2,2,3,3,4,5,5,6,6,7]
def endB : F → P := ![4,5,2,6,3,7,4,8,9,7,8,8,9,9]
def ng : P → Nat := ![48,68,138,276,521,385,770,548,104,208]
def has (p q : P) := (ng p).testBit q.val
class Model where
  row : F → P
  col : F → P
  flags : ∀ i j,row i=row j → col i=col j → i=j
  edgeHere : ∀ i,has (row i) (col i)=true
  ends : ∀ i,row i=endA i ∨ row i=endB i
variable [board : Model]
local notation "row" => board.row
local notation "col" => board.col
local notation "flags" => board.flags
local notation "edgeHere" => board.edgeHere
def out (p : P) : X := fun j => !(has p j)
def one (q : P) : X := fun j => decide (j=q)
def fires (v : Signal) (i : F) := v (one (col i)) = true ∧ v (out (row i)) = false
def mono (v : Signal) := ∀ x y : X,(∀ q,x q=true → y q=true) → v x=true → v y=true
def raw (q : P) : Signal := fun x => x q
def meet (u v : Signal) : Signal := fun x => u x && v x
def join (u v : Signal) : Signal := fun x => u x || v x
theorem common : ∀ (p q a b : P),has p a=true → has p b=true → has q a=true → has q b=true → a≠b → p=q := by decide +kernel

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
  | start : Built ((fun _ => true) :: List.ofFn raw) 0
  | addAnd {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (meet u v :: bank) n
  | addOr {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (join u v :: bank) (n+1)

theorem account {bank n} (built : Built bank n) :
    (∀ v∈bank,mono v) ∧ ∃ c : F→F,(∀ v∈bank,uniform c v) ∧ 14≤(palette c).card+n := by
  induction built with
  | start =>
    constructor
    · intro v h
      rcases List.mem_cons.mp h with rfl|hh
      · intro x y le val
        rfl
      · obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hh
        intro x y le val
        exact le q val
    · refine ⟨id,?_,by simp [palette]⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hh
      · intro i j eq fi fj
        exact Bool.noConfusion fi.2
      · obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hh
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

theorem coverTable : ∀ S : Finset P, (∀ i : F,endA i∈S ∨ endB i∈S) → 6≤S.card := by
  decide +kernel

theorem supplierPrice {bank n} (built : Built bank n) {k : Nat}
    (own : F → Fin k) (ctr : Fin k → P) (route : ∀ i,row i=ctr (own i))
    (v : Fin k → Signal) (avail : ∀ i,v (own i)∈bank)
    (ok : ∀ i,fires (v (own i)) i) : 19 ≤ n + k + (k-1) := by
  classical
  obtain ⟨_,c,uniforms,le⟩ := account (board := board) built
  let pick : Fin k → F := fun p => if a : ∃ i : F,own i=p then Classical.choose a else 0
  have repr (i : F) : own (pick (own i))=own i := by
    have a : ∃ j : F,own j=own i := ⟨i,rfl⟩
    simp only [pick,dif_pos a]
    exact Classical.choose_spec a
  have sub : palette c ⊆ univ.image (fun p => c (pick p)) := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    let j := pick (own i)
    have same : own j=own i := repr i
    have equal : row j=row i := (route j).trans ((congrArg ctr same).trans (route i).symm)
    refine mem_image.mpr ⟨own i,mem_univ _,?_⟩
    exact uniforms _ (avail i) j i equal (by simpa only [same] using ok j) (ok i)
  have a := card_le_card sub
  have b : (univ.image (fun p : Fin k=>c (pick p))).card ≤ (univ : Finset (Fin k)).card := Finset.card_image_le
  simp only [card_univ,Fintype.card_fin] at b
  let centers := (univ : Finset (Fin k)).image ctr
  have hcover : ∀ i : F, endA i∈centers ∨ endB i∈centers := by
    intro i
    have h : row i∈centers := mem_image.mpr ⟨own i,mem_univ _,(route i).symm⟩
    rcases board.ends i with eq|eq
    · exact Or.inl (eq ▸ h)
    · exact Or.inr (eq ▸ h)
  have c6 := coverTable _ hcover
  have sk : centers.card ≤ (univ : Finset (Fin k)).card := Finset.card_image_le
  simp only [card_univ,Fintype.card_fin] at sk
  omega
end Research9755.Star
namespace Research9755.Star
open Finset
def oriented (i : F) (a b : P) : Prop :=
  (a=endA i ∧ b=endB i) ∨ (a=endB i ∧ b=endA i)
theorem uniqEnds : ∀ i j : F,
    (endA i=endA j ∧ endB i=endB j) ∨ (endA i=endB j ∧ endB i=endA j) → i=j := by decide +kernel
theorem uniqOrient {i j : F} {a b : P} (h : oriented i a b) (g : oriented j a b) : i=j := by
  apply uniqEnds
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases g with ⟨g₁,g₂⟩|⟨g₁,g₂⟩
  · exact Or.inl ⟨h₁.symm.trans g₁,h₂.symm.trans g₂⟩
  · exact Or.inr ⟨h₁.symm.trans g₁,h₂.symm.trans g₂⟩
  · exact Or.inr ⟨h₂.symm.trans g₂,h₁.symm.trans g₁⟩
  · exact Or.inl ⟨h₂.symm.trans g₂,h₁.symm.trans g₁⟩
theorem symmetric : ∀ a b : P,has a b=has b a := by decide +kernel
theorem narrow (A B : Finset P) (legal : ∀ p∈A,∀ q∈B,has p q=true) : A.card≤1 ∨ B.card≤1 := by
  by_contra! many
  obtain ⟨a,ha,b,hb,dif⟩ := Finset.one_lt_card.mp many.1
  obtain ⟨p,hp,q,hq,neq⟩ := Finset.one_lt_card.mp many.2
  have squareFree : ∀ (u v c d : P),has u c=true → has u d=true → has v c=true → has v d=true → c≠d → u=v := by decide +kernel
  exact dif (squareFree a b p q (legal _ ha _ hp) (legal _ ha _ hq) (legal _ hb _ hp) (legal _ hb _ hq) neq)
def anyOn (A : Finset P) : Signal := fun x => decide (∃ p∈A,x p=true)

theorem bicliquePrice {bank n k} (built : Built bank n)
    (A B : Fin k → Finset P) (haveA : ∀ j,(A j).Nonempty → anyOn (A j)∈bank) (haveB : ∀ j,(B j).Nonempty → anyOn (B j)∈bank)
    (legal : ∀ j,∀ p∈A j,∀ q∈B j,has p q=true)
    (covers : ∀ i : F,∃ j p q, oriented i p q ∧ p∈A j ∧ q∈B j) : 19≤n+k+(k-1) := by
  classical
  let L := fun j => if (A j).card≤1 then A j else B j
  let R := fun j => if (A j).card≤1 then B j else A j
  have skinny (j) : (L j).card≤1 := by
    by_cases h : (A j).card≤1
    · simpa [L,h] using h
    · simpa [L,h] using (narrow _ _ (legal j)).resolve_left h
  have valid (j) (p q : P) (hp : p∈L j) (hq : q∈R j) : has p q=true := by
    by_cases h : (A j).card≤1
    · exact legal j p (by simpa [L,h] using hp) q (by simpa [R,h] using hq)
    · rw [symmetric p q]
      exact legal j q (by simpa [R,h] using hq) p (by simpa [L,h] using hp)
  have chooseRoute (i : F) : ∃ j p q, oriented i p q ∧ p∈L j ∧ q∈R j := by
    obtain ⟨j,p,q,d,hp,hq⟩ := covers i
    by_cases h : (A j).card≤1
    · exact ⟨j,p,q,d,by simpa [L,h] using hp,by simpa [R,h] using hq⟩
    · have rev : oriented i q p := by
        rcases d with ⟨a,b⟩|⟨a,b⟩
        · exact Or.inr ⟨b,a⟩
        · exact Or.inl ⟨b,a⟩
      exact ⟨j,q,p,rev,by simpa [L,h] using hq,by simpa [R,h] using hp⟩
  choose own rr cc directions onLeft onRight using chooseRoute
  let chosen : Model := {
    row := rr
    col := cc
    flags := fun i j w z => uniqOrient (by simpa only [w,z] using directions i) (directions j)
    edgeHere := fun i => valid _ _ _ (onLeft i) (onRight i)
    ends := fun i => (directions i).elim (fun z => Or.inl z.1) (fun z => Or.inr z.1) }
  let ctr : Fin k → P := fun j => if h : (L j).Nonempty then Classical.choose h else 0
  have center (i : F) : rr i=ctr (own i) := by
    have non : (L (own i)).Nonempty := ⟨rr i,onLeft i⟩
    have hctr : ctr (own i)∈L (own i) := by
      simp only [ctr,dif_pos non]
      exact Classical.choose_spec non
    by_contra diff
    have lt := Finset.one_lt_card.mpr ⟨_,onLeft i,_,hctr,diff⟩
    exact (Nat.not_lt_of_ge (skinny _)) lt
  apply supplierPrice (board := chosen) built own ctr center (fun j => anyOn (R j))
  · intro i
    let j := own i
    change anyOn (R j) ∈ bank
    have non : (R j).Nonempty := ⟨cc i,onRight i⟩
    by_cases h : (A j).card≤1
    · simpa [R,h] using haveB j (by simpa [R,h] using non)
    · simpa [R,h] using haveA j (by simpa [R,h] using non)
  · intro i
    change anyOn (R (own i)) (one (cc i))=true ∧ anyOn (R (own i)) (out (rr i))=false
    constructor
    · apply decide_eq_true
      exact ⟨cc i,onRight i,by simp [one]⟩
    · apply decide_eq_false
      rintro ⟨p,hp,yes⟩
      have adj := valid (own i) (rr i) p (onLeft i) hp
      simp [out,adj] at yes
end Research9755.Star

namespace Research9755.Star
open Finset
def side (i : F) (b : Bool) : P := if b then endB i else endA i
def pair (i : F) : Finset P := {endA i,endB i}
def Fix (i j : F) (u v : P) := ∃ k : F,k≠i ∧ k≠j ∧ pair k ⊆ pair i ∪ {u,v}
instance (i j : F) (u v : P) : Decidable (Fix i j u v) :=
  inferInstanceAs (Decidable (∃ k : F,k≠i ∧ k≠j ∧ pair k⊆pair i∪{u,v}))
def Compatible (i j : F) (u v : P) := has u v=true ∨ Fix i j u v ∧ Fix j i u v
instance (i j : F) (u v : P) : Decidable (Compatible i j u v) :=
  inferInstanceAs (Decidable (has u v=true ∨ Fix i j u v ∧ Fix j i u v))
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem crossing : ∀ (i j : F) (s t : Bool),i≠j →
  Compatible i j (side i s) (side j (!t)) → Compatible i j (side j t) (side i (!s)) →
  side i s=side j t ∨ side i (!s)=side j (!t) := by decide +kernel
theorem cleanLeft : ∀ (i j : F) (s t : Bool) (v : P), i≠j → side i s=side j t →
  Compatible i j (side i s) v → has (side i s) v=true := by decide +kernel
theorem cleanRight : ∀ (i j : F) (s t : Bool) (u : P), i≠j → side i (!s)=side j (!t) →
  Compatible i j u (side i (!s)) → has u (side i (!s))=true := by decide +kernel
theorem orientedSide (i : F) (b : Bool) : oriented i (side i b) (side i (!b)) := by
  cases b <;> simp [oriented,side]
theorem validSide : ∀ (i : F) (b : Bool),has (side i b) (side i (!b))=true := by decide +kernel
def Allow (A B T : Finset P) := T=A ∨ T=B ∨ T.card≤1
def Replacement (A B C D : Finset P) (I : Set F) :=
  Allow A B C ∧ Allow A B D ∧ (∀ p∈C,∀ q∈D,has p q=true) ∧
  ∀ i∈I,∃ p q,oriented i p q ∧ p∈C ∧ q∈D
theorem replace (A B : Finset P) (I : Set F) (role : F→Bool)
    (left : ∀ i∈I,side i (role i)∈A) (right : ∀ i∈I,side i (!(role i))∈B)
    (clean : ∀ i∈I,∀ j∈I,∀ p∈A,∀ q∈B,Compatible i j p q) :
    ∃ C D,Replacement A B C D I := by
  classical
  let l := fun i => side i (role i)
  let r := fun i => side i (!(role i))
  have contacts {i j : F} (hi : i∈I) (hj : j∈I) : l i=l j ∨ r i=r j := by
    by_cases same : i=j
    · exact Or.inl (congrArg l same)
    exact crossing i j _ _ same (clean i hi j hj _ (left i hi) _ (right j hj))
      (clean i hi j hj _ (left j hj) _ (right i hi))
  by_cases two : ∃ i∈I,∃ j∈I,i≠j
  · obtain ⟨i,hi,j,hj,diff⟩ := two
    rcases contacts hi hj with eq|eq
    · have ab : r i ≠ r j := fun z => diff (uniqOrient (orientedSide i _) (by
        change oriented j (l i) (r i); rw [eq,z]; exact orientedSide j _))
      refine ⟨{l i},B,Or.inr (Or.inr (by simp)),Or.inr (Or.inl rfl),?_,?_⟩
      · intro p hp q hq
        have h : p=l i := Finset.mem_singleton.mp hp
        subst p
        exact cleanLeft i j _ _ q diff eq (clean i hi j hj _ (left i hi) _ hq)
      · intro x hx
        have xx : l x=l i := by
          rcases contacts hx hi with z|z
          · exact z
          rcases contacts hx hj with w|w
          · exact w.trans eq.symm
          · exact False.elim (ab (z.symm.trans w))
        exact ⟨l x,r x,orientedSide x _,Finset.mem_singleton.mpr xx,right x hx⟩
    · have ab : l i ≠ l j := fun z => diff (uniqOrient (orientedSide i _) (by
        change oriented j (l i) (r i); rw [eq,z]; exact orientedSide j _))
      refine ⟨A,{r i},Or.inl rfl,Or.inr (Or.inr (by simp)),?_,?_⟩
      · intro p hp q hq
        have h : q=r i := Finset.mem_singleton.mp hq
        subst q
        exact cleanRight i j _ _ p diff eq (clean i hi j hj _ hp _ (right i hi))
      · intro x hx
        have xx : r x=r i := by
          rcases contacts hx hi with z|z
          · rcases contacts hx hj with w|w
            · exact False.elim (ab (z.symm.trans w))
            · exact w.trans eq.symm
          · exact z
        exact ⟨l x,r x,orientedSide x _,left x hx,Finset.mem_singleton.mpr xx⟩
  · by_cases any : ∃ i,i∈I
    · obtain ⟨i,hi⟩ := any
      refine ⟨{l i},{r i},Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),?_,?_⟩
      · intro p hp q hq
        rw [Finset.mem_singleton.mp hp,Finset.mem_singleton.mp hq]
        exact validSide i _
      · intro x hx
        have e : x=i := by by_contra n; exact two ⟨x,hx,i,hi,n⟩
        subst x
        exact ⟨l i,r i,orientedSide i _,by simp,by simp⟩
    · exact ⟨∅,∅,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by simp,fun x hx=>False.elim (any ⟨x,hx⟩)⟩
end Research9755.Star
namespace Research9755.Star
open Finset
def Term (A B s : Finset P) := (∃ p∈A,p∈s) ∧ (∃ q∈B,q∈s)
def Full (s : Finset P) := ∃ i : F,pair i⊆s
theorem pairSmall : ∀ (i : F) (a b : P),pair i ⊆ ({a,b} : Finset P) → pair i={a,b} := by decide +kernel
theorem fullPair : ∀ a b : P,Full {a,b} ↔ has a b=true := by
  unfold Full
  decide +kernel
theorem noOne : ∀ a : P,¬ Full {a} := by
  unfold Full
  decide +kernel
theorem roleSide : ∀ (i : F) (a b : P),a∈pair i → b∈pair i → a≠b →
    ∃ z : Bool,side i z=a ∧ side i (!z)=b := by decide +kernel
theorem termPair {A B : Finset P} {p q : P} (pa : p∈A) (qb : q∈B) : Term A B {p,q} :=
  ⟨⟨p,pa,by simp⟩,⟨q,qb,by simp⟩⟩
theorem rawIn {bank n} (built : Built bank n) (p : P) : raw p ∈ bank := by
  induction built with
  | start => exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨p,rfl⟩)
  | addOr _ _ _ ih => exact List.mem_cons_of_mem _ ih
  | addAnd _ _ _ ih => exact List.mem_cons_of_mem _ ih
theorem allowIn {bank n} (built : Built bank n) {A B T : Finset P} (a : anyOn A∈bank) (b : anyOn B∈bank)
    (ok : Allow A B T) (non : T.Nonempty) : anyOn T∈bank := by
  rcases ok with rfl|rfl|small
  · exact a
  · exact b
  · obtain ⟨p,hp⟩ := non
    have eq : T = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro h
        by_contra ne
        have := Finset.one_lt_card.mpr ⟨q,h,p,hp,ne⟩
        omega
      · rintro rfl
        exact hp
    have atom : anyOn {p}=raw p := by funext x; simp [anyOn,raw]
    rw [eq,atom]
    exact rawIn built p

theorem singleInhibitor {bank n k} (built : Built bank n)
    (A B : Fin k → Finset P) (pinA : ∀ j,anyOn (A j)∈bank) (pinB : ∀ j,anyOn (B j)∈bank)
    (g : Fin k→Bool) (H : Finset P→Prop) (up : ∀ ⦃s t⦄,s⊆t → H s → H t)
    (correct : ∀ x, Full x ↔ ∃ j,Term (A j) (B j) x ∧ (g j=false ∨ ¬H x)) :
    19≤n+k+(k-1) := by
  classical
  let norm (s : Finset P) := ∃ j,g j=false ∧ Term (A j) (B j) s
  have ngraph {s : Finset P} (yes : norm s) : ∃ i : F,norm (pair i) ∧ pair i⊆s := by
    obtain ⟨j,off,⟨p,pa,ps⟩,⟨q,qb,qs⟩⟩ := yes
    have tp := termPair pa qb
    have all := (correct {p,q}).mpr ⟨j,tp,Or.inl off⟩
    obtain ⟨i,sub⟩ := all
    have eq := pairSmall i p q sub
    refine ⟨i,?_,?_⟩
    · exact ⟨j,off,eq.symm ▸ tp⟩
    · rw [eq]
      intro z hz
      rcases Finset.mem_insert.mp hz with e|e
      · exact e ▸ ps
      · exact (Finset.mem_singleton.mp e) ▸ qs
  have assign (i : F) : ∃ (j : Fin k) (s : Bool), side i s∈A j ∧ side i (!s)∈B j ∧
        (g j=true → ¬norm (pair i)) := by
    have go : ∃ j, Term (A j) (B j) (pair i) ∧ (g j=false ∨ ¬H (pair i)) ∧ (g j=true → ¬ norm (pair i)) := by
      by_cases normed : norm (pair i)
      · obtain ⟨j,off,tr⟩ := normed
        exact ⟨j,tr,Or.inl off,fun yes => False.elim (Bool.false_ne_true (off.symm.trans yes))⟩
      · obtain ⟨j,tr,active⟩ := (correct (pair i)).mp ⟨i,Finset.Subset.rfl⟩
        exact ⟨j,tr,active,fun _ => normed⟩
    obtain ⟨j,⟨⟨a,ha,pa⟩,⟨b,hb,pb⟩⟩,active,rule⟩ := go
    have ne : a≠b := by
      rintro rfl
      have sub : ({a} : Finset P)⊆pair i := Finset.singleton_subset_iff.mpr pa
      apply noOne a
      apply (correct {a}).mpr
      exact ⟨j,⟨⟨a,ha,by simp⟩,⟨a,hb,by simp⟩⟩,active.imp_right (fun no hs => no (up sub hs))⟩
    obtain ⟨s,sa,sb⟩ := roleSide i a b pa pb ne
    exact ⟨j,s,sa.symm ▸ ha,sb.symm ▸ hb,rule⟩
  choose owner role pa pb rule using assign
  let bag (j : Fin k) : Set F := {i | owner i=j}
  have localPair (j : Fin k) : ∃ C D,Replacement (A j) (B j) C D (bag j) := by
    apply replace (A j) (B j) (bag j) role
    · intro i hi
      have eq : owner i=j := hi
      exact eq ▸ pa i
    · intro i hi
      have eq : owner i=j := hi
      exact eq ▸ pb i
    · intro i hi l hl u hu v hv
      have oi : owner i=j := hi
      have ol : owner l=j := hl
      by_cases edge : has u v=true
      · exact Or.inl edge
      have no : ¬Full {u,v} := fun yes => edge ((fullPair _ _).mp yes)
      have forbidden : ¬(g j=false ∨ ¬H {u,v}) := fun ok => no ((correct _).mpr ⟨j,termPair hu hv,ok⟩)
      have active : g j=true := by cases e : g j <;> simp_all
      have trigger : H {u,v} := by by_contra h; exact forbidden (Or.inr h)
      have ni := rule i (oi.symm ▸ active)
      have nl := rule l (ol.symm ▸ active)
      have getFix {a b : F} (na : ¬norm (pair a)) (nb : ¬norm (pair b)) : Fix a b u v := by
        let s := pair a ∪ {u,v}
        have hs : H s := up Finset.subset_union_right trigger
        obtain ⟨z,tz,gz⟩ := (correct s).mp ⟨a,Finset.subset_union_left⟩
        have normal : norm s := ⟨z,gz.resolve_right (fun n => n hs),tz⟩
        obtain ⟨c,hc,sub⟩ := ngraph normal
        exact ⟨c,fun e=>na (e ▸ hc),fun e=>nb (e ▸ hc),sub⟩
      exact Or.inr ⟨getFix ni nl,getFix nl ni⟩
  choose C D fresh using localPair
  apply bicliquePrice built C D
  · intro j h
    exact allowIn built (pinA j) (pinB j) (fresh j).1 h
  · intro j h
    exact allowIn built (pinA j) (pinB j) (fresh j).2.1 h
  · exact fun j => (fresh j).2.2.1
  · intro i
    obtain ⟨p,q,e,hp,hq⟩ := (fresh (owner i)).2.2.2 i rfl
    exact ⟨owner i,p,q,e,hp,hq⟩
end Research9755.Star
namespace Research9755.Star
open Finset
def touches (i : F) (u v : P) := endA i=u ∨ endA i=v ∨ endB i=u ∨ endB i=v
instance (i : F) (u v : P) : Decidable (touches i u v) :=
  inferInstanceAs (Decidable (endA i=u ∨ endA i=v ∨ endB i=u ∨ endB i=v))
theorem collide : ∀ (i j : F) (u v : P), i≠j → u≠v → has u v=false → touches i u v → touches j u v →
  ¬ (Fix i j u v ∧ Fix j i u v) := by decide +kernel
theorem tripleSize : ∀ (i : F) (u v : P),u≠v → has u v=false → touches i u v →
    (pair i ∪ {u,v}).card=3 := by decide +kernel
theorem pairSize : ∀ i : F,(pair i).card=2 := by decide +kernel
def Novel (lo : Finset P → Prop) (s : Finset P) := s.card=3 ∧ lo s ∧ ∀ t⊆s,t.card≤2 → ¬lo t

theorem forcedTriple (lo hi h : Finset P→Prop) (up : ∀ ⦃s t⦄,s⊆t → h s → h t)
    (correct : ∀ s, Full s ↔ lo s ∨ hi s ∧ ¬h s)
    (u v : P) (ne : u≠v) (bad : has u v=false) (spurious : hi {u,v})
    (i j : F) (diff : i≠j) (touchI : touches i u v) (touchJ : touches j u v)
    (missI : ¬lo (pair i)) (missJ : ¬lo (pair j)) :
    Novel lo (pair i∪{u,v}) ∨ Novel lo (pair j∪{u,v}) := by
  classical
  have triggered : h {u,v} := by
    by_contra no
    have e := (fullPair u v).mp ((correct _).mpr (Or.inr ⟨spurious,no⟩))
    exact Bool.false_ne_true (bad.symm.trans e)
  have forced (a : F) : lo (pair a ∪ {u,v}) := by
    have tr : h (pair a ∪ {u,v}) := up Finset.subset_union_right triggered
    have result := (correct _).mp (show Full (pair a ∪ {u,v}) from ⟨a,Finset.subset_union_left⟩)
    exact result.resolve_right (fun z => z.2 tr)
  have other {a b : F} (touch : touches a u v) (ma : ¬lo (pair a)) (mb : ¬lo (pair b))
      (no : ¬Novel lo (pair a∪{u,v})) : Fix a b u v := by
    have short : ∃ t⊆pair a∪{u,v},t.card≤2 ∧ lo t := by
      by_contra! deny
      exact no ⟨tripleSize a u v ne bad touch,forced a,deny⟩
    obtain ⟨t,sub,sz,yes⟩ := short
    obtain ⟨z,inc⟩ := (correct t).mpr (Or.inl yes)
    have eq : pair z=t := Finset.eq_of_subset_of_card_le inc (by rw [pairSize]; exact sz)
    have hasLo : lo (pair z) := eq.symm ▸ yes
    exact ⟨z,fun e => ma (e ▸ hasLo),fun e => mb (e ▸ hasLo),inc.trans sub⟩
  by_contra! no
  exact collide i j u v diff ne bad touchI touchJ
    ⟨other touchI missI missJ no.1,other touchJ missJ missI no.2⟩
end Research9755.Star
