import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_171444_aux.Encoding
open PEqualNP
abbrev count (n : Nat) := n*(n-1)/2
abbrev Bits (n : Nat) := Fin (count n)→Bool
def read (x : List Bool) (i j : Nat) := x.getD (UniformTemplate.pairIdx i j) false
def adj {n} (x : Bits n) (i j : Fin n) := i≠j ∧ read (List.ofFn x) i j=true

theorem symm (x : List Bool) (i j : Nat) : read x i j=read x j i := by
  simp only [read,UniformTemplate.pairIdx,min_comm i j,max_comm i j]

theorem agree {n : Nat} (x z : List Bool) (sub : ∀i j : Nat,i<j→j<n→read z i j=read x i j)
    {i j : Nat} (a : i<n) (b : j<n) (ne : i≠j) : read z i j=read x i j := by
  rcases lt_or_gt_of_ne ne with l|r
  · exact sub i j l b
  · rw [symm z i j,symm x i j,sub j i r a]

theorem mono {n} {x z : Bits n} (h : ∀b,x b=true → z b=true) {i j : Fin n} (hx : adj x i j) : adj z i j := by
  refine ⟨hx.1,?_⟩
  let p:=UniformTemplate.pairIdx i j
  change (List.ofFn z).getD p false=true
  have q:=hx.2
  change (List.ofFn x).getD p false=true at q
  by_cases good : p<count n
  · simpa [List.getD_eq_getElem?_getD,good] using h ⟨p,good⟩ (by simpa [List.getD_eq_getElem?_getD,good] using q)
  · simp [List.getD_eq_getElem?_getD,good] at q

def joinV {n m} : Fin n ⊕ Fin m → Fin (n+m)
| .inl i=>⟨i,by omega⟩
| .inr j=>⟨n+j,by omega⟩
def splitV {n m} (j : Fin (n+m)) : Fin n⊕Fin m :=
  if h:j.val<n then .inl ⟨j,h⟩ else .inr ⟨j-n,by omega⟩

theorem join_split {n m} (i : Fin (n+m)) : joinV (splitV i)=i := by
  unfold splitV;split <;> apply Fin.ext <;> simp [joinV] <;> omega

theorem join_inj {n m} : Function.Injective (@joinV n m) := by
  rintro (i|i) (j|j) h <;> have eq:=congrArg Fin.val h <;> simp [joinV] at eq ⊢ <;> first | exact Fin.ext eq | omega

def plusV {n} : Option (Fin n)→Fin(n+1)
| none=>⟨n,by omega⟩
| some i=>⟨i,by omega⟩
def minusV {n} (j : Fin (n+1)) : Option (Fin n) :=
  if h:j.val<n then some ⟨j,h⟩ else none
theorem plus_minus {n} (i : Fin (n+1)) : plusV (minusV i)=i := by
  unfold minusV;split <;> apply Fin.ext <;> simp [plusV] <;> omega
theorem plus_inj {n} : Function.Injective (@plusV n) := by
  rintro (_|i) (_|j) h <;> have eq:=congrArg Fin.val h <;> simp [plusV] at eq ⊢ <;> first | exact Fin.ext eq | omega

def separate {V U : Type} (E : V→V→Prop) (F : U→U→Prop) : V⊕U→V⊕U→Prop
| .inl i,.inl j=>E i j
| .inr i,.inr j=>F i j
| _,_=> False
def apex {V : Type} (E : V→V→Prop) (yes : Bool) : Option V→Option V→Prop
| some i,some j=>E i j
| none,none=>False
| _,_=>yes=true

theorem cone_rel {n} (x : Bits n) (z : Bits (n+1)) (yes : Bool)
    (sub : ∀i j : Nat,i<j→j<n→read (List.ofFn z) i j=read (List.ofFn x) i j)
    (new : ∀i : Nat,i<n→read (List.ofFn z) i n=yes)
    (i j : Option (Fin n)) : apex (adj x) yes i j ↔ adj z (plusV i) (plusV j) := by
  cases i with
  | none =>
    cases j with
    | none=>simp [apex,adj]
    | some j=>
      have ne : n≠j.val := by omega
      simp [apex,adj,plusV,Fin.ext_iff,ne,symm (List.ofFn z) n j,new j j.isLt]
  | some i =>
    cases j with
    | none=>
      have ne : i.val≠n := by omega
      simp [apex,adj,plusV,Fin.ext_iff,ne,new i i.isLt]
    | some j=>
      by_cases e:i=j
      · subst j;simp [apex,adj]
      have ne : i.val≠j.val := fun eq=>e (Fin.ext eq)
      simp [apex,adj,plusV,Fin.ext_iff,ne,agree _ _ sub i.isLt j.isLt ne]

theorem union_rel {n m} (x : Bits n) (y : Bits m) (z : Bits (n+m))
    (mix : ∀i j : Nat,i<j→j<n+m→read (List.ofFn z) i j=
      (if j<n then read (List.ofFn x) i j else if i<n then false else read (List.ofFn y) (i-n) (j-n)))
    (i j : Fin n ⊕ Fin m) : separate (adj x) (adj y) i j ↔ adj z (joinV i) (joinV j) := by
  have old (i j : Nat) (hi : i<j) (hj : j<n) : read (List.ofFn z) i j=read (List.ofFn x) i j := by
    simpa [hj] using mix i j hi (by omega)
  have right (i j : Nat) (hi : i<j) (hj : j<m) :
      read (List.ofFn z) (n+i) (n+j)=read (List.ofFn y) i j := by
    simpa using mix (n+i) (n+j) (by omega) (by omega)
  have rpair (i j : Fin m) (ne : i.val≠j.val) :
      read (List.ofFn z) (n+i) (n+j)=read (List.ofFn y) i j := by
    rcases lt_or_gt_of_ne ne with l|r
    · exact right i j l j.isLt
    · rw [symm (List.ofFn z) (n+i) (n+j), symm (List.ofFn y) i j,right j i r i.isLt]
  have cross (i : Fin n) (j : Fin m) : read (List.ofFn z) i (n+j)=false := by
    simpa [i.isLt] using mix i (n+j) (by omega) (by omega)
  cases i with
  | inl i=>
    cases j with
    | inl j=>
      by_cases eq:i=j
      · subst j;simp [separate,adj]
      have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
      simp [separate,adj,joinV,Fin.ext_iff,ne,agree _ _ old i.isLt j.isLt ne]
    | inr j=>simp [separate,adj,joinV,cross]
  | inr i=>
    cases j with
    | inl j=>simp [separate,adj,joinV,symm (List.ofFn z) (n+i) j,cross]
    | inr j=>
      by_cases eq:i=j
      · subst j;simp [separate,adj]
      have ne : i.val≠j.val := fun h=>eq (Fin.ext h)
      simp [separate,adj,joinV,Fin.ext_iff,ne,rpair i j ne]
end PEqualNP.Outside.L_meta_171444_aux.Encoding
