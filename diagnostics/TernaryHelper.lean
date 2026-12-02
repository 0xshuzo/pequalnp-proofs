import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9755.FormulaPrice
abbrev Pos := Fin 14
abbrev Neg := Fin 15
abbrev Pin := Fin 10
def pos : Pos → ℕ := ![17, 33, 6, 66, 12, 132, 24, 264, 528, 160, 288, 320, 576, 640]
def neg : Neg → ℕ := ![50, 69, 104, 116, 139, 201, 208, 276, 387, 402, 523, 548, 554, 771, 773]
def weight : Pos → Neg → ℤ := ![![11880, 3960, 0, 7920, 5952, 24528, 3960, 7920, 35916, 79200, 0, 0, -55440, 18756, 21768], ![11880, 3960, 3960, 7920, 5952, 24528, 0, 0, 0, -55440, 35916, 7920, 79200, 18756, 21768], ![0, 7920, -4820, 15840, 0, -45800, -4820, 7920, 6336, 21384, 6336, 7920, 21384, 55440, 71280], ![21252, 7920, 16700, 7920, 22020, 61640, 16700, 0, 6534, 27270, 6534, 0, 27270, 0, -55440], ![0, 0, 18680, 27720, 1080, 44920, -11220, 0, -5742, -30204, 5742, 0, 32184, -27720, 27720], ![0, 0, -11220, 27720, 1080, 44920, 18680, 0, 5742, 32184, -5742, 0, -30204, -27720, 27720], ![0, 0, 13740, 27720, 12726, 28974, 38392, 0, -14916, 44768, 0, 0, 55440, -27720, -27720], ![0, 0, -5850, -36786, 21096, 31878, -12804, 0, 35570, 19870, 23970, 0, 33936, 27720, 27720], ![14586, -3960, -13740, 38898, -15366, -41898, 5850, 19470, -21000, 32076, 0, 0, 55440, 27720, 27720], ![0, 0, 38392, 27720, 12726, 28974, 13740, 0, 0, 55440, -14916, 0, 44768, -27720, -27720], ![14586, -3960, 5850, 38898, -15366, -41898, -13740, 0, 0, 55440, -21000, 19470, 32076, 27720, 27720], ![-10626, 3960, 5850, 37578, -11010, 34968, 28524, 15510, 6534, 33396, -10494, -15510, -35520, 0, 55440], ![-10626, 3960, 28524, 37578, -11010, 34968, 5850, -15510, -10494, -35520, 6534, 15510, 33396, 0, 55440], ![0, 0, -12804, -36786, 21096, 31878, -5850, 0, 23970, 33936, 35570, 0, 19870, 27720, 27720]]
def mark : Pos → Neg → ℕ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def W (R : Finset Pos) (C : Finset Neg) : ℤ := ∑ b∈C, ∑ a∈R, weight a b
def Q (R : Finset Pos) (C : Finset Neg) : ℕ := ∑ b∈C, ∑ a∈R, mark a b
def price (R : Finset Pos) (C : Finset Neg) : ℤ := W R C + ((Q R C % 3 : ℕ) : ℤ)

def evalMask (m : ℕ) (i : Pin) := m.testBit i.val
def bank (x : Pin → Bool) : Option Pin → Bool
  | none => x 3 || x 7
  | some i => x i
def goodR (i : Option Pin) := Finset.univ.filter (fun a : Pos=>bank (evalMask (pos a)) i=true)
def goodC (i : Option Pin) := Finset.univ.filter (fun b : Neg=>bank (evalMask (neg b)) i=false)
def cols (i : Option Pin) : List Neg := (List.finRange 15).filter (fun b=>!(bank (evalMask (neg b)) i))
def shift (k : Fin 3) (q : ℕ) : Fin 3 := ⟨(k.val+q)%3,Nat.mod_lt _ (by decide)⟩
def high (w : Neg → ℤ) (q : Neg → ℕ) : List Neg → Fin 3 → ℤ
  | [],k => (k.val:ℤ)
  | b::t,k => max (high w q t k) (w b+high w q t (shift k (q b)))
theorem upper (w : Neg→ℤ) (q : Neg→ℕ) (L : List Neg) (C : Finset Neg) (k : Fin 3)
    (sub : C⊆L.toFinset) (nod : L.Nodup) :
    (∑ j∈C,w j) + (((k.val+∑ j∈C,q j)%3 : ℕ):ℤ) ≤ high w q L k := by
  induction L generalizing k C with
  | nil =>
    have : C=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx=>by simpa using sub hx)
    subst C
    simp [high,Nat.mod_eq_of_lt k.isLt]
  | cons b L ih =>
    have nd := List.nodup_cons.mp nod
    rw [high]
    by_cases hb:b∈C
    · have sub2 : C.erase b⊆L.toFinset := by
        intro j hj
        have sj:=sub (Finset.mem_of_mem_erase hj)
        simpa [List.toFinset_cons,Finset.mem_insert,Finset.ne_of_mem_erase hj] using sj
      have prev:=ih (C.erase b) (shift k (q b)) sub2 nd.2
      have sw := Finset.sum_erase_add C w hb
      have sq := Finset.sum_erase_add C q hb
      have modEq : (k.val + ∑ j∈C,q j)%3 = ((shift k (q b)).val+∑ j∈C.erase b,q j)%3 := by
        simp only [shift]; omega
      rw [modEq,←sw]
      apply le_trans _ (le_max_right _ _)
      omega
    · have sub2 : C⊆L.toFinset := by
        intro j hj
        have sj:=sub hj
        have ne : j≠b := fun eq=>hb (eq ▸ hj)
        simpa [List.toFinset_cons,Finset.mem_insert,ne] using sj
      exact le_trans (ih C k sub2 nd.2) (le_max_left _ _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finite : ∀ i : Option Pin, ∀ R∈(goodR i).powerset,
    high (fun b=>∑ a∈R,weight a b) (fun b=>∑ a∈R,mark a b) (cols i) 0≤110880 := by decide +kernel
theorem columnsCorrect : ∀ i : Option Pin, goodC i⊆(cols i).toFinset := by decide +kernel
theorem columnsUnique : ∀ i : Option Pin, (cols i).Nodup := by decide +kernel
theorem literal (i : Option Pin) (R : Finset Pos) (C : Finset Neg) (hr : R⊆goodR i) (hc : C⊆goodC i) :
    price R C≤110880 := by
  have prev := upper (fun b=>∑ a∈R,weight a b) (fun b=>∑ a∈R,mark a b) (cols i) C 0
    (Finset.Subset.trans hc (columnsCorrect i)) (columnsUnique i)
  exact le_trans (by simpa [price,W,Q] using prev) (finite i R (Finset.mem_powerset.mpr hr))
set_option maxHeartbeats 0 in
theorem whole : price Finset.univ Finset.univ=1995841 := by decide +kernel
theorem mergePay (w v : ℤ) (x y : ℕ) :
    w+v+(((x+y)%3:ℕ):ℤ) ≤ (w+((x%3:ℕ):ℤ))+(v+((y%3:ℕ):ℤ)) := by omega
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
    (raw : ∀ i R C,(∀ a∈R,P a i=true) → (∀ b∈C,N b i=false) → price R C≤110880)
    (F : Tree α) (R : Finset Pos) (C : Finset Neg)
    (yes : ∀ a∈R,F.value (P a)=true) (no : ∀ b∈C,F.value (N b)=false) :
    price R C≤110880*(F.leaves:ℤ) := by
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
theorem helper19 (F : Tree (Option Pin)) (spec : ∀ x,F.value (bank x)=graph x) : 19≤F.leaves := by
  have b:=boundTree (fun a=>bank (evalMask (pos a))) (fun b=>bank (evalMask (neg b)))
    (fun i R C rp cn=>literal i R C
      (fun a ha=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,rp a ha⟩)
      (fun b hb=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,cn b hb⟩))
    F Finset.univ Finset.univ (fun a _=>(spec _).trans (tests.1 a)) (fun b _=>(spec _).trans (tests.2 b))
  rw [whole] at b
  omega
end PEqualNP.Outside.L_meta_9755.FormulaPrice
