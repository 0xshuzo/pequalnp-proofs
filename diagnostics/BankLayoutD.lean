import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605.Reverse
abbrev V (k : ℕ) := Fin (k+k)
def L {k} (j : Fin k) : V k := finSumFinEquiv (Sum.inl j)
def R {k} (i : Fin k) : V k := finSumFinEquiv (Sum.inr i)
theorem left_right {k} (j i : Fin k) : L j < R i := by
  change j.val < k+i.val
  omega
@[simp] theorem left_ne_right {k} (j i : Fin k) : L j ≠ R i := (left_right j i).ne
@[simp] theorem right_ne_left {k} (i j : Fin k) : R i ≠ L j := (left_ne_right j i).symm
@[simp] theorem left_eq {k} (j j' : Fin k) : L j = L j' ↔ j=j' := by
  simp [L]
@[simp] theorem right_eq {k} (i i' : Fin k) : R i = R i' ↔ i=i' := by
  simp [R]
theorem vertex {k} (u : V k) : (∃ j, u=L j) ∨ ∃ i, u=R i := by
  obtain ⟨x,h⟩ := (finSumFinEquiv : (Fin k ⊕ Fin k) ≃ V k).surjective u
  cases x with
  | inl j => exact Or.inl ⟨j,h.symm⟩
  | inr i => exact Or.inr ⟨i,h.symm⟩

def rows {k : ℕ} : Finset (V k) := Finset.univ.image L
def cols {k : ℕ} : Finset (V k) := Finset.univ.image R
def window {k} (j : Fin k) := insert (L j) cols
def ban {k} (A : Matrix (Fin k) (Fin k) Bool) (j : Fin k) :=
  insert (L j) ((Finset.univ.filter (fun i=>A i j=false)).image R)
def positives (k : ℕ) := (List.finRange k).map window
def negatives {k} (A : Matrix (Fin k) (Fin k) Bool) : List (Finset (V k) × Finset (V k)) :=
  (rows,∅)::(cols,∅)::(List.finRange k).map (fun j=>(ban A j,∅))
@[simp] theorem mem_Lrows {k} (j : Fin k) : L j∈rows := by simp [rows]
@[simp] theorem not_Rrows {k} (i : Fin k) : R i∉rows := by simp [rows]
@[simp] theorem mem_Rcols {k} (i : Fin k) : R i∈cols := by simp [cols]
@[simp] theorem not_Lcols {k} (j : Fin k) : L j∉cols := by simp [cols]
@[simp] theorem mem_Lwin {k} (j v : Fin k) : L v∈window j ↔ v=j := by simp [window]
@[simp] theorem mem_Rwin {k} (j i : Fin k) : R i∈window j := by simp [window]
@[simp] theorem mem_Lban {k} (A : Matrix (Fin k) (Fin k) Bool) (j v : Fin k) :
    L v∈ban A j ↔ v=j := by simp [ban]
@[simp] theorem mem_Rban {k} (A : Matrix (Fin k) (Fin k) Bool) (j i : Fin k) :
    R i∈ban A j ↔ A i j=false := by simp [ban]

@[simp] theorem pair_subset {k : ℕ} (u v : V k) (B : Finset (V k)) :
    ({u,v} : Finset (V k))⊆B ↔ u∈B ∧ v∈B := by
  simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
def admitted {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) : Prop :=
  u<v ∧ ∀ z∈negatives A, ¬({u,v}:Finset (V k))⊆z.1 ∧ ¬({u,v}:Finset (V k))⊆z.2
theorem admitted_iff {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) :
    admitted A u v ↔ ∃ j i, u=L j ∧ v=R i ∧ A i j=true := by
  constructor
  · rintro ⟨lt,ok⟩
    rcases vertex u with ⟨j,rfl⟩ | ⟨i,rfl⟩
    · rcases vertex v with ⟨j',rfl⟩ | ⟨i,rfl⟩
      · exact False.elim ((ok (rows,∅) (by simp [negatives])).1 (by simp))
      · refine ⟨j,i,rfl,rfl,?_⟩
        cases e:A i j with
        | true => rfl
        | false =>
          have hz : (ban A j,∅)∈negatives A := by simp [negatives,List.mem_map]
          exact False.elim ((ok _ hz).1 (by simp [e]))
    · rcases vertex v with ⟨j,rfl⟩ | ⟨i',rfl⟩
      · exact False.elim ((left_right j i).asymm lt)
      · exact False.elim ((ok (cols,∅) (by simp [negatives])).1 (by simp))
  · rintro ⟨j,i,rfl,rfl,edge⟩
    refine ⟨left_right j i,?_⟩
    intro z hz
    simp only [negatives,List.mem_cons,List.mem_map] at hz
    rcases hz with rfl | rfl | ⟨j',_,rfl⟩
    · simp
    · simp
    · by_cases eq : j=j'
      · subst j';simp [edge]
      · simp [eq]

theorem same_row {k} (A : Matrix (Fin k) (Fin k) Bool) (Q : Finset (V k)) (hQ : Q∈positives k)
    (u v w z : V k) (e : admitted A u v) (f : admitted A w z)
    (he : ({u,v}:Finset (V k))⊆Q) (hf : ({w,z}:Finset (V k))⊆Q) :
    ¬Disjoint ({u,v}:Finset (V k)) {w,z} := by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hQ
  obtain ⟨i,t,rfl,rfl,_⟩:=(admitted_iff A u v).mp e
  obtain ⟨i',t',rfl,rfl,_⟩:=(admitted_iff A w z).mp f
  have eq : i=j := (mem_Lwin j i).mp (he (by simp))
  have eq' : i'=j := (mem_Lwin j i').mp (hf (by simp))
  subst i;subst i'
  exact fun d=>Finset.disjoint_left.mp d (show L j∈({L j,R t}:Finset (V k)) by simp) (show L j∈({L j,R t'}:Finset (V k)) by simp)
theorem residual_color {k} (A : Matrix (Fin k) (Fin k) Bool) (u v : V k) (e : admitted A u v) :
    decide (u∈cols)≠decide (v∈cols) := by
  obtain ⟨i,j,rfl,rfl,_⟩:=(admitted_iff A u v).mp e
  simp
theorem number_banks {k} (A : Matrix (Fin k) (Fin k) Bool) :
    (positives k).length=k ∧ (negatives A).length=k+2 := by simp [positives,negatives]
end PEqualNP.Outside.L_meta_33605.Reverse
namespace PEqualNP.Outside.L_meta_33605.Reverse
abbrev FunctionOn (n : ℕ) := (Fin n → Bool) → (Fin n → Bool) → Bool
def observe {n} (f : FunctionOn n) (U V : Finset (Fin n)) :=
  f (fun i=> decide (i∈U)) (fun j=>decide (j∈V))
def fitsBoard {k} (A : Matrix (Fin k) (Fin k) Bool) (f : FunctionOn (k+k)) : Prop :=
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1≤2*(k+k) ∧
    PEqualNP.Represents.Represents (fun i j : V k=>decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
  (∀ U∈positives k,observe f U ∅=true) ∧ (∀ z∈negatives A,observe f z.1 z.2=false)
def valueSize {k} (f : FunctionOn (k+k)) : Nat := (Finset.univ.filter (fun z : V k×V k =>
  z.1<z.2 ∧ observe f {z.1,z.2} ∅=true)).card
noncomputable def hist {k} (A : Matrix (Fin k) (Fin k) Bool) (s : ℕ) :=
  Nat.card {f : FunctionOn (k+k) // fitsBoard A f ∧ valueSize f=s}
def hword (n : ℕ) := List.replicate n true ++ [false]
def bankword {k} (S : Finset (V k)) := (List.finRange (k+k)).map (fun i=>decide (i∈S))
def inputWord {k} (A : Matrix (Fin k) (Fin k) Bool) :=
  hword (k+k) ++ hword (positives k).length ++ (positives k).flatMap bankword ++
  hword (negatives A).length ++ (negatives A).flatMap (fun z=>bankword z.1++bankword z.2)
theorem length_flat {α β} (l : List α) (f : α→List β) (w : ℕ) (h : ∀ i,(f i).length=w) :
    (l.flatMap f).length = l.length*w := by
  induction l with
  | nil=>simp
  | cons i l ih => simp [h,ih,Nat.succ_mul,Nat.add_comm]
theorem inputWord_length {k} (A : Matrix (Fin k) (Fin k) Bool) :
    (inputWord A).length = 6*k^2 + 12*k+5 := by
  have B (s : Finset (V k)) : (bankword s).length=k+k := by simp [bankword]
  have C (z : Finset (V k) × Finset (V k)) : (bankword z.1++bankword z.2).length=(k+k)+(k+k) := by simp [B]
  rw [inputWord]
  simp only [List.length_append,length_flat _ _ _ B,length_flat _ _ _ C,(number_banks A).1,
    (number_banks A).2,hword,List.length_replicate,List.length_cons,List.length_nil]
  ring
end PEqualNP.Outside.L_meta_33605.Reverse
namespace PEqualNP.Outside.L_meta_33605.Reverse
private theorem range_vals (k : ℕ) : (List.finRange k).map Fin.val=List.range k := by
  apply List.ext_getElem <;> simp
private theorem tabulate {k} {α : Type*} (f:Fin k→α) : (List.finRange k).map f=List.ofFn f := by
  apply List.ext_getElem <;> simp
theorem splitBank {k} (S : Finset (V k)) :
    bankword S = List.ofFn (fun j : Fin k=>decide (L j∈S)) ++ List.ofFn (fun i : Fin k=>decide (R i∈S)) := by
  unfold bankword
  rw [tabulate,←List.ofFn_fin_append]
  congr 1
  funext u
  rcases vertex u with ⟨j,rfl⟩ | ⟨i,rfl⟩
  · have atLeft : L j = Fin.castAdd k j := Fin.ext (by simp [L])
    simp only [atLeft,Fin.append_left]
  · have atRight : R i = Fin.natAdd k i := Fin.ext (by simp [R,Fin.natAdd,Fin.addNat,Nat.add_comm])
    simp only [atRight,Fin.append_right]
def unitBits (k j : ℕ) := (List.range k).map (fun i=> decide (j=i))
theorem unitBits_eq {k} (j : Fin k) : unitBits k j.val = List.ofFn (fun i : Fin k=>decide (i=j)) := by
  apply List.ext_getElem
  · simp [unitBits]
  · intro l hl hr
    simp [unitBits,Fin.ext_iff,eq_comm]
@[simp] theorem bank_window {k} (j : Fin k) :
    bankword (window j)=unitBits k j.val++List.replicate k true := by
  rw [splitBank,unitBits_eq]
  simp
@[simp] theorem bank_rows (k : ℕ) :
    bankword (@rows k)=List.replicate k true++List.replicate k false := by simp [splitBank]
@[simp] theorem bank_cols (k : ℕ) :
    bankword (@cols k)=List.replicate k false++List.replicate k true := by simp [splitBank]
@[simp] theorem bank_none (k : ℕ) :
    bankword (∅ : Finset (V k))=List.replicate k false++List.replicate k false := by simp [splitBank]
@[simp] theorem bank_ban {k} (A : Matrix (Fin k) (Fin k) Bool) (j : Fin k) :
    bankword (ban A j)=unitBits k j.val++List.ofFn (fun i : Fin k=> !(A i j)) := by
  rw [splitBank,unitBits_eq]
  simp
def matrixBits {k} (A : Matrix (Fin k) (Fin k) Bool) := (List.finRange k).flatMap (fun j=>List.ofFn (fun i : Fin k=> !(A i j)))
private theorem bank_access {α β : Type*} (rows : List α) (bank : α → List β) (width : ℕ)
    (h : ∀ a ∈ rows, (bank a).length = width) (tail : List β) (z : β) :
    ∀ (i j : ℕ) (hi : i < rows.length), j < width →
      (rows.flatMap bank ++ tail).getD (i * width + j) z = (bank rows[i]).getD j z := by
  induction rows with
  | nil => intro i j hi hj; simp at hi
  | cons a as ih =>
    intro i j hi hj
    have ha : (bank a).length = width := h a (by simp)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, List.append_assoc, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by omega)
    | succ i =>
      have bound : i < as.length := by simpa using hi
      have cut : (i+1)*width + j - (bank a).length = i*width+j := by rw [Nat.succ_mul, ha]; omega
      simp only [List.flatMap_cons, List.append_assoc, List.getElem_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [Nat.succ_mul, ha]; omega), cut]
      exact ih (fun b hb => h b (by simp [hb])) i j bound hj


theorem matrixBit {k} (A : Matrix (Fin k) (Fin k) Bool) (i j : Fin k) :
    (matrixBits A).getD (j.val*k+i.val) false= !(A i j) := by
  have t:=bank_access (List.finRange k) (fun j=>List.ofFn (fun i : Fin k=> !(A i j))) k (by simp) [] false
    j.val i.val (by simpa using j.isLt) i.isLt
  simpa [matrixBits,i.isLt] using t
end PEqualNP.Outside.L_meta_33605.Reverse
namespace PEqualNP.Outside.L_meta_33605.Reverse
private def rawP (k : ℕ) (data : List Bool) :=
  let u:=List.replicate k true
  let z:=List.replicate k false
  let hot (j : ℕ):=(List.range k).map (fun i=>decide (j=i))
  let row (j : ℕ):=(List.range k).map (fun i=>data.getD (j*k+i) false)
  (u++u++[false])++(u++[false])++((List.range k).flatMap (fun j=>hot j++u))++
    (u++[true,true,false])++(u++z)++(z++z)++(z++u)++(z++z)++
      (List.range k).flatMap (fun j=>(hot j++row j)++(z++z))
theorem rawP_spec {k} (A : Matrix (Fin k) (Fin k) Bool) :
    rawP k (matrixBits A)=inputWord A := by
  have row (j : Fin k) : (List.range k).map (fun i=>(matrixBits A).getD (j.val*k+i) false) =
        List.ofFn (fun i : Fin k=> !(A i j)) := by
    rw [←range_vals,List.map_map,←tabulate]
    apply List.map_congr_left
    exact fun i _=>matrixBit A i j
  have travel (n : ℕ) (t : List Bool) : List.replicate n true ++ true::true::t =
      true::true::(List.replicate n true ++ t) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  simp only [rawP,inputWord,positives,negatives,hword,List.length_map,List.length_finRange,
    List.length_cons,List.flatMap_cons,List.flatMap_map,Function.comp_apply,
    bank_rows,bank_cols,bank_none,Prod.fst,Prod.snd,bank_window,bank_ban]
  rw [←range_vals k,List.flatMap_map,List.flatMap_map]
  simp only [Function.comp_apply,unitBits,List.replicate_succ,List.replicate_add,List.append_assoc,
    range_vals,row,List.cons_append,List.nil_append,travel]
end PEqualNP.Outside.L_meta_33605.Reverse
