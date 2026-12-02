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

namespace Research9755.Anti
open Finset
variable {V : Type} [DecidableEq V]
structure InputSide (V : Type) where
  positive : Finset V
  auxiliary : Finset V → Prop
  atEmpty : ∀ x, auxiliary x → auxiliary ∅
  atOne : ∀ x, auxiliary x → ∀ v ∈ x, auxiliary {v}
def hit (s x : Finset V) := ∃ v ∈ s, v ∈ x
def active (s : InputSide V) (x : Finset V) := hit s.positive x ∨ s.auxiliary x
theorem erase (l r : InputSide V) (f : Finset V → Prop)
    (safe : ∀ x, active l x → active r x → f x) (empty : ¬f ∅)
    (one : ∀ v, ¬f {v}) (x : Finset V) :
    (active l x ∧ active r x) ↔ (hit l.positive x ∧ hit r.positive x) := by
  constructor
  · rintro ⟨lh,rh⟩
    rcases lh with lp|la
    · rcases rh with rp|ra
      · exact ⟨lp,rp⟩
      · obtain ⟨v,vs,vx⟩ := lp
        exact False.elim (one v (safe {v} (Or.inl ⟨v,vs,mem_singleton_self _⟩)
          (Or.inr (r.atOne x ra v vx))))
    · rcases rh with rp|ra
      · obtain ⟨v,vs,vx⟩ := rp
        exact False.elim (one v (safe {v} (Or.inr (l.atOne x la v vx))
          (Or.inl ⟨v,vs,mem_singleton_self _⟩)))
      · exact False.elim (empty (safe ∅ (Or.inr (l.atEmpty x la)) (Or.inr (r.atEmpty x ra))))
  · rintro ⟨lpos,rpos⟩
    exact ⟨Or.inl lpos,Or.inl rpos⟩
theorem purity {I : Type} (l r : I → InputSide V) (f : Finset V → Prop)
    (rep : ∀ x, f x ↔ ∃ i, active (l i) x ∧ active (r i) x)
    (empty : ¬f ∅) (one : ∀ v, ¬f {v}) :
    ∀ x, f x ↔ ∃ i, hit (l i).positive x ∧ hit (r i).positive x := by
  intro x
  rw [rep]
  exact exists_congr fun i => erase _ _ f (fun y a b => (rep y).2 ⟨i,a,b⟩) empty one x
end Research9755.Anti
namespace Research9755.Tape
open Research9755.Star Research9755.Anti Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
abbrev Side := InputSide P
def atom (p : P) : Side := ⟨{p},fun _=>False,by simp,by simp⟩
def merge (a b : Side) : Side where
  positive := a.positive ∪ b.positive
  auxiliary := fun x => a.auxiliary x ∨ b.auxiliary x
  atEmpty := fun x h => h.elim (fun t => Or.inl (a.atEmpty x t)) (fun t => Or.inr (b.atEmpty x t))
  atOne := fun x h v hv => h.elim (fun t => Or.inl (a.atOne x t v hv)) (fun t => Or.inr (b.atOne x t v hv))
theorem merge_active (a b : Side) (x : Finset P) : active (merge a b) x ↔ active a x ∨ active b x := by
  simp only [active,merge,hit,mem_union]
  aesop
inductive Tape : List Side → Nat → Prop
  | start (aux : List Side) (hempty : ∀ a∈aux,a.positive=∅) : Tape (aux ++ List.ofFn atom) 0
  | add {ss n} (prev : Tape ss n) {a b : Side} (ha : a∈ss) (hb : b∈ss) : Tape (merge a b :: ss) (n+1)

theorem anyAtom (p : P) : anyOn {p}=raw p := by
  funext x
  simp [anyOn,raw]
theorem anyUnion (A B : Finset P) : anyOn (A∪B)=join (anyOn A) (anyOn B) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [anyOn,join,decide_eq_true_eq,Bool.or_eq_true,mem_union]
  aesop

theorem compile {ss n} (seq : Tape ss n) : ∃ bank m, Built bank m ∧ m≤n ∧
    ∀ a∈ss,a.positive.Nonempty → anyOn a.positive∈bank := by
  induction seq with
  | start aux no =>
    refine ⟨_,0,Built.start,le_rfl,?_⟩
    intro a ha pos
    rcases List.mem_append.mp ha with ha|ha
    · exact False.elim (Finset.not_nonempty_empty (no _ ha ▸ pos))
    · obtain ⟨p,rfl⟩ := List.mem_ofFn.mp ha
      change anyOn {p}∈_
      rw [anyAtom]
      exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨p,rfl⟩)
  | @add ss n prev a b ha hb ih =>
    obtain ⟨bank,m,built,le,valid⟩ := ih
    by_cases aa : a.positive.Nonempty
    · by_cases bb : b.positive.Nonempty
      · refine ⟨_,m+1,Built.addOr built (valid a ha aa) (valid b hb bb),by omega,?_⟩
        intro v hv ne
        rcases List.mem_cons.mp hv with rfl|h
        · exact List.mem_cons.mpr (Or.inl (anyUnion _ _))
        · exact List.mem_cons_of_mem _ (valid v h ne)
      · have empty := Finset.not_nonempty_iff_eq_empty.mp bb
        refine ⟨_,m,built,by omega,?_⟩
        intro v hv ne
        rcases List.mem_cons.mp hv with rfl|h
        · simpa [merge,empty] using valid a ha aa
        · exact valid v h ne
    · have empty := Finset.not_nonempty_iff_eq_empty.mp aa
      refine ⟨_,m,built,by omega,?_⟩
      intro v hv ne
      rcases List.mem_cons.mp hv with rfl|h
      · have bn : b.positive.Nonempty := by simpa [merge,empty] using ne
        simpa [merge,empty] using valid b hb bn
      · exact valid v h ne

def board (s : Finset P) : Prop := ∃ i : F,endA i∈s ∧ endB i∈s
instance (s : Finset P) : Decidable (board s) := inferInstanceAs (Decidable (∃ i : F,endA i∈s ∧ endB i∈s))
theorem cleanEmpty : ¬board ∅ := by decide +kernel
theorem cleanOne : ∀ p : P, ¬board {p} := by decide +kernel
theorem literalPair : ∀ a b : P,board {a,b} ↔ has a b=true := by decide +kernel
theorem diagonal : ∀ a : P,has a a=false := by decide +kernel

theorem noEighteen {ss n k} (seq : Tape ss n) (l r : Fin k → Side)
    (pl : ∀ j,l j∈ss) (pr : ∀ j,r j∈ss)
    (correct : ∀ x,board x ↔ ∃ j,active (l j) x ∧ active (r j) x) : 19≤n+k+(k-1) := by
  classical
  have er := purity l r board correct cleanEmpty cleanOne
  obtain ⟨bank,m,built,le,valid⟩ := compile seq
  have legal (j) (p : P) (hp : p∈(l j).positive) (q : P) (hq : q∈(r j).positive) : has p q=true := by
    apply (literalPair p q).1
    apply (er _).2
    exact ⟨j,⟨p,hp,by simp⟩,⟨q,hq,by simp⟩⟩
  have cov (i : F) : ∃ j p q, oriented i p q ∧ p∈(l j).positive ∧ q∈(r j).positive := by
    have yes : board {endA i,endB i} := ⟨i,by simp,by simp⟩
    obtain ⟨j,⟨p,ha,hp⟩,⟨q,hb,hq⟩⟩ := (er _).1 yes
    refine ⟨j,p,q,?_,ha,hb⟩
    have ne : p≠q := by
      intro w
      have h := legal j p ha q hb
      rw [w,diagonal] at h
      contradiction
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with h|h <;> rcases hq with g|g
    · exact False.elim (ne (h.trans g.symm))
    · exact Or.inl ⟨h,g⟩
    · exact Or.inr ⟨h,g⟩
    · exact False.elim (ne (h.trans g.symm))
  have h := bicliquePrice built (fun j => (l j).positive) (fun j => (r j).positive)
    (fun j => valid _ (pl j)) (fun j => valid _ (pr j)) legal cov
  omega
end Research9755.Tape
