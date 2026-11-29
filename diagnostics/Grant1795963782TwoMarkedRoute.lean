import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9838.TwoMarkedRoute

open Finset
abbrev P := Fin 20
abbrev F := Fin 91
abbrev X := P → Bool
abbrev Signal := X → Bool
class Layout where
  marked : P → Bool
  row : F → P
  col : F → P
  has : P → P → Bool
  flags : ∀ i j,row i=row j → col i=col j → i=j
  edgeHere : ∀ i, has (row i) (col i) = true
  narrow : ∀ i j a b, row i=row j → row a=row b → i≠j → a≠b →
    (has (row a) (col i)=true ∨ marked (col i)=true) →
    (has (row a) (col j)=true ∨ marked (col j)=true) →
    (has (row i) (col a)=true ∨ marked (col a)=true) →
    (has (row i) (col b)=true ∨ marked (col b)=true) → row i=row a
variable [Layout]
open Layout
def out (p : P) : X := fun j => !(marked j) && !(has p j)
def one (q : P) : X := fun j => decide (j=q)
def fires (v : Signal) (i : F) := v (one (col i)) = true ∧ v (out (row i)) = false
def mono (v : Signal) := ∀ x y : X, (∀ q, marked q=true → x q=false) → (∀ q, marked q=true → y q=false) → (∀ q,x q=true → y q=true) → v x=true → v y=true
def raw (q : P) : Signal := fun x => x q
def meet (u v : Signal) : Signal := fun x => u x && v x
def join (u v : Signal) : Signal := fun x => u x || v x




theorem forced {v : Signal} (m : mono v) {i : F} (hi : fires v i) {r : P}
    (off : v (out r)=false) : has r (col i)=true ∨ marked (col i)=true := by
  cases idx : marked (col i) with
  | true => exact Or.inr rfl
  | false =>
    left
    cases h : has r (col i) with
    | true => rfl
    | false =>
      have ex : out r (col i)=true := by simp [out,idx,h]
      have sub : ∀ q,one (col i) q=true → out r q=true := by
        intro q eq
        have qeq : q=col i := by simpa [one] using eq
        exact qeq ▸ ex
      have h1 : ∀ q, marked q=true → one (col i) q=false := by
        intro q mq
        by_cases e : q=col i
        · rw [e,idx] at mq; contradiction
        · simp [one,e]
      have h2 : ∀ q, marked q=true → out r q=false := fun q mq => by simp [out,mq]
      have yes := m _ _ h1 h2 sub hi.1
      rw [off] at yes
      contradiction

def uniform (c : F → F) (v : Signal) :=
  ∀ i j,row i=row j → fires v i → fires v j → c i=c j

theorem uniqueRow {v : Signal} (m : mono v) {i j a b : F}
    (ij : row i=row j) (ab : row a=row b) (hij : i≠j) (hab : a≠b)
    (fi : fires v i) (fj : fires v j) (fa : fires v a) (fb : fires v b) : row i=row a := by
  exact narrow i j a b ij ab hij hab (forced m fi fa.2) (forced m fj fa.2)
    (forced m fa fi.2) (forced m fb fi.2)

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
  | flat {bank n} (old : Built bank n) (v : Signal) (flatOn : ∃ b : Bool, ∀ x : X, (∀ q, marked q=true → x q=false) → v x=b)
      (thin : ∀ i j, row i=row j → fires v i → fires v j → i=j) :
      Built (v::bank) n
  | addAnd {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (meet u v :: bank) n
  | addOr {bank n} (old : Built bank n) {u v} (hu : u∈bank) (hv : v∈bank) :
      Built (join u v :: bank) (n+1)

def complement (j : P) : Signal := fun x => !(x j)
theorem admitRawNeg {bank n} (old : Built bank n) (j : P) (hj : marked j=true) :
    Built (complement j::bank) n := by
  apply Built.flat old (complement j)
  · exact ⟨true,fun x hx => by simp [complement,hx j hj]⟩
  · intro i k _ hi _
    have no := hi.2
    simp [complement,out,hj] at no

theorem account {bank n} (built : Built bank n) :
    (∀ v∈bank,mono v) ∧ ∃ c : F→F,(∀ v∈bank,uniform c v) ∧ 91≤(palette c).card+n := by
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
  | @flat bank n old v flatOn thin ih =>
    obtain ⟨mons,c,valid,num⟩ := ih
    obtain ⟨b,flat⟩ := flatOn
    have mon : mono v := by
      intro x y hx hy _ z
      exact (flat y hy).trans ((flat x hx).symm.trans z)
    refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun eq => by simpa only [eq] using mon) (mons w),c,?_,num⟩
    intro w hw
    rcases List.mem_cons.mp hw with eq|prior
    · subst w
      intro i j r fi fj
      exact congrArg c (thin i j r fi fj)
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
    (signal : ∀ i, fires (port (owner i)) i) : 91 ≤ k+n := by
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

end PEqualNP.Outside.L_meta_9838.TwoMarkedRoute
