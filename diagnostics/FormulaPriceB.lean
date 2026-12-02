import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.FormulaPrice
abbrev Pos := Fin 14
abbrev Neg := Fin 15
abbrev Pin := Fin 10
def pos : Pos → ℕ := ![17, 33, 6, 66, 12, 132, 24, 264, 528, 160, 288, 320, 576, 640]
def neg : Neg → ℕ := ![50, 69, 104, 116, 139, 201, 208, 276, 387, 402, 523, 548, 554, 771, 773]
def weight : Pos → Neg → ℤ := ![![4, 0, 0, 2, 1, 5, 1, 1, 4, 8, 0, 0, -8, 1, 5], ![4, 0, 1, 2, 1, 5, 0, 0, 0, -8, 4, 1, 8, 1, 5], ![0, 4, 0, 2, 0, -8, 0, 1, 1, 5, 1, 1, 5, 4, 8], ![0, 4, 1, 2, 4, 8, 1, 0, 1, 5, 1, 0, 5, 0, -8], ![0, 0, 1, 8, 0, 8, -1, 0, -1, -8, 0, 1, 7, -2, 7], ![0, 0, -1, 8, 0, 8, 1, 1, 0, 7, -1, 0, -8, -2, 7], ![0, 0, 1, 8, 0, 7, 1, 0, -2, 7, 0, -1, 8, -1, -8], ![0, 0, 0, -8, 3, 5, 0, 0, 3, 5, 3, 0, 5, 3, 5], ![0, 0, -1, 8, -1, -8, 0, 1, -2, 7, 0, 1, 8, 0, 7], ![0, 0, 1, 8, 0, 7, 1, -1, 0, 8, -2, 0, 7, -1, -8], ![0, 0, 0, 8, -1, -8, -1, 1, 0, 8, -2, 1, 7, 0, 7], ![0, 0, 0, 8, -2, 7, 1, 1, 0, 7, -1, -1, -8, 0, 8], ![0, 0, 1, 8, -2, 7, 0, -1, -1, -8, 0, 1, 7, 0, 8], ![0, 0, 0, -8, 3, 5, 0, 0, 3, 5, 3, 0, 5, 3, 5]]
def mark : Pos → Neg → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1]]
def W (R : Finset Pos) (C : Finset Neg) : ℤ := ∑ b∈C, ∑ a∈R, weight a b
def Q (R : Finset Pos) (C : Finset Neg) : ℕ := ∑ b∈C, ∑ a∈R, mark a b
def price (R : Finset Pos) (C : Finset Neg) : ℤ := W R C + ((Q R C % 2 : ℕ) : ℤ)

def evalMask (m : ℕ) (i : Pin) := m.testBit i.val
def goodR (i : Pin) := Finset.univ.filter (fun a : Pos=>evalMask (pos a) i=true)
def goodC (i : Pin) := Finset.univ.filter (fun b : Neg=>evalMask (neg b) i=false)
def colList (i : Pin) : List Neg := (List.finRange 15).filter (fun b=>!(evalMask (neg b) i))
def high (w : Neg → ℤ) (q : Neg → ℕ) : List Neg → ℤ × ℤ
  | [] => (0,1)
  | b::t =>
    let z := high w q t
    if q b%2=0 then (max z.1 (w b+z.1),max z.2 (w b+z.2))
    else (max z.1 (w b+z.2),max z.2 (w b+z.1))
def pick (z : ℤ × ℤ) (k : ℕ) := if k%2=0 then z.1 else z.2

theorem upper (w : Neg→ℤ) (q : Neg→ℕ) (L : List Neg) (C : Finset Neg) (k : ℕ)
    (sub : C⊆L.toFinset) (nod : L.Nodup) :
    (∑ j∈C,w j) + (((k+∑ j∈C,q j)%2 : ℕ):ℤ) ≤ pick (high w q L) k := by
  induction L generalizing k C with
  | nil =>
    have : C=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx=>by simpa using sub hx)
    subst C
    by_cases v:k%2=0 <;> simp [high,pick,v] <;> omega
  | cons b L ih =>
    have nd := List.nodup_cons.mp nod
    by_cases hb:b∈C
    · have sub2 : C.erase b⊆L.toFinset := by
        intro j hj
        have sj:=sub (Finset.mem_of_mem_erase hj)
        simpa [List.toFinset_cons,Finset.mem_insert,Finset.ne_of_mem_erase hj] using sj
      have prev:=ih (C.erase b) (k+q b) sub2 nd.2
      have sw := Finset.sum_erase_add C w hb
      have sq := Finset.sum_erase_add C q hb
      have modEq : (k + ∑ j∈C,q j)%2 = (k+q b+∑ j∈C.erase b,q j)%2 := by omega
      rw [modEq,←sw]
      by_cases hq:q b%2=0 <;> by_cases hk:k%2=0
      all_goals have par : (k+q b)%2 = (if (k%2=0 ↔ q b%2=0) then 0 else 1) := by
        split <;> omega
      all_goals simp [pick,high,hq,hk,par] at prev ⊢
      all_goals omega
    · have sub2 : C⊆L.toFinset := by
        intro j hj
        have sj:=sub hj
        have ne : j≠b := fun eq=>hb (eq ▸ hj)
        simpa [List.toFinset_cons,Finset.mem_insert,ne] using sj
      have prev:=ih C k sub2 nd.2
      by_cases hq:q b%2=0 <;> by_cases hk:k%2=0 <;> simp [high,pick,hq,hk] at prev ⊢ <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finite : ∀ i : Pin, ∀ R∈(goodR i).powerset,
    (high (fun b=>∑ a∈R,weight a b) (fun b=>∑ a∈R,mark a b) (colList i)).1≤16 := by
  decide +kernel
theorem literal (i : Pin) (R : Finset Pos) (C : Finset Neg) (hr : R⊆goodR i) (hc : C⊆goodC i) :
    price R C≤16 := by
  have prev := upper (fun b=>∑ a∈R,weight a b) (fun b=>∑ a∈R,mark a b) (colList i) C 0
    (by intro b hb; have v := (Finset.mem_filter.mp (hc hb)).2; simpa [colList,v])
    ((List.nodup_finRange _).filter _)
  have pay := finite i R (Finset.mem_powerset.mpr hr)
  apply le_trans _ pay
  simpa [price,W,Q,pick] using prev
set_option maxHeartbeats 0 in
theorem whole : price Finset.univ Finset.univ=305 := by decide +kernel
theorem mergePay (w v : ℤ) (x y : ℕ) :
    w+v+(((x+y)%2:ℕ):ℤ) ≤ (w+((x%2:ℕ):ℤ))+(v+((y%2:ℕ):ℤ)) := by omega
theorem rowsPay (A B : Finset Pos) (C : Finset Neg) (dis : Disjoint A B) :
  price (A ∪ B) C ≤ price A C+price B C := by
  have wt : W (A∪B) C = W A C+W B C := by simp only [W,Finset.sum_union dis,Finset.sum_add_distrib]
  have qt : Q (A∪B) C = Q A C+Q B C := by simp only [Q,Finset.sum_union dis,Finset.sum_add_distrib]
  simpa only [price,wt,qt] using mergePay (W A C) (W B C) (Q A C) (Q B C)
theorem colsPay (R : Finset Pos) (A B : Finset Neg) (dis : Disjoint A B) :
  price R (A∪B) ≤ price R A+price R B := by
  have wt : W R (A∪B) = W R A+W R B := by simp only [W,Finset.sum_union dis]
  have qt : Q R (A∪B) = Q R A+Q R B := by simp only [Q,Finset.sum_union dis]
  simpa only [price,wt,qt] using mergePay (W R A) (W R B) (Q R A) (Q R B)
inductive Tree (α : Type)
  | leaf (a : α)
  | both (a b : Tree α)
  | either (a b : Tree α)
def Tree.value {α} : Tree α → (α→Bool) → Bool
  | .leaf i,x=>x i
  | .both a b,x=>a.value x && b.value x
  | .either a b,x=>a.value x || b.value x
def Tree.leaves {α} : Tree α→ℕ
  | .leaf _=>1
  | .both a b | .either a b=>a.leaves+b.leaves

theorem boundTree {α : Type} (P : Pos→α→Bool) (N : Neg→α→Bool)
    (raw : ∀ i R C,(∀ a∈R,P a i=true) → (∀ b∈C,N b i=false) → price R C≤16)
    (F : Tree α) (R : Finset Pos) (C : Finset Neg)
    (yes : ∀ a∈R,F.value (P a)=true) (no : ∀ b∈C,F.value (N b)=false) :
    price R C≤16*(F.leaves:ℤ) := by
  classical
  induction F generalizing R C with
  | leaf i => simpa [Tree.leaves] using raw i R C yes no
  | either u v ih jh =>
    let A:=R.filter (fun a=>u.value (P a)=true)
    let B:=R\A
    have d : Disjoint A B := Finset.disjoint_sdiff
    have all : A∪B=R := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have h1:=ih A C (fun a ha=>(Finset.mem_filter.mp ha).2) (fun b hb=>(Bool.or_eq_false_iff.mp (no b hb)).1)
    have h2:=jh B C (fun a ha=>by
      have hb:=Finset.mem_sdiff.mp ha
      have l:=Bool.or_eq_true_iff.mp (yes a hb.1)
      exact l.resolve_left (fun q=>hb.2 (Finset.mem_filter.mpr ⟨hb.1,q⟩)))
      (fun b hb=>(Bool.or_eq_false_iff.mp (no b hb)).2)
    have hp:=rowsPay A B C d
    rw [all] at hp
    simp only [Tree.leaves,Nat.cast_add] at ⊢
    omega
  | both u v ih jh =>
    let A:=C.filter (fun b=>u.value (N b)=false)
    let B:=C\A
    have d : Disjoint A B := Finset.disjoint_sdiff
    have all : A∪B=C := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    have h1:=ih R A (fun a ha=>(Bool.and_eq_true_iff.mp (yes a ha)).1) (fun b hb=>(Finset.mem_filter.mp hb).2)
    have h2:=jh R B (fun a ha=>(Bool.and_eq_true_iff.mp (yes a ha)).2) (fun b hb=>by
      obtain ⟨inC,notA⟩:=Finset.mem_sdiff.mp hb
      have left : u.value (N b)=true := by
        cases e:u.value (N b) with
        | true =>rfl
        | false=>exact False.elim (notA (Finset.mem_filter.mpr ⟨inC,e⟩))
      have nx:=no b inC
      simpa only [Tree.value,left,Bool.true_and] using nx)
    have hp:=colsPay R A B d
    rw [all] at hp
    simp only [Tree.leaves,Nat.cast_add] at ⊢
    omega

def graph (x : Pin→Bool) := (x 0 && x 4) || (x 0 && x 5) || (x 1 && x 2) ||
  (x 1 && x 6) || (x 2 && x 3) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) ||
  (x 4 && x 9) || (x 5 && x 7) || (x 5 && x 8) || (x 6 && x 8) || (x 6 && x 9) || (x 7 && x 9)
theorem tests : (∀ a,graph (evalMask (pos a))=true) ∧ (∀ b,graph (evalMask (neg b))=false) := by decide +kernel
theorem formula20 (F : Tree Pin) (spec : ∀ x,F.value x=graph x) : 20≤F.leaves := by
  have b:=boundTree (fun a=>evalMask (pos a)) (fun b=>evalMask (neg b))
    (fun i R C rp cn=>literal i R C
      (fun a ha=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,rp a ha⟩)
      (fun b hb=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,cn b hb⟩))
    F Finset.univ Finset.univ (fun a _=>by rw [spec];exact tests.1 a) (fun b _=>by rw [spec];exact tests.2 b)
  rw [whole] at b
  omega
end PEqualNP.Outside.L_meta_9755.FormulaPrice
