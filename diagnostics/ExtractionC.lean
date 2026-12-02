import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_33605.Reverse
variable {I : Type*} [Fintype I]

def Valid (A : Matrix I I Bool) (p : Equiv.Perm I) := ∀ j, A (p j) j = true
def Paired (A : Matrix I I Bool) (g : Equiv.Perm (I ⊕ I)) := Function.Involutive g ∧
  ∀ j, ∃ i, g (.inl j) = .inr i ∧ A i j = true

def swing (p : Equiv.Perm I) : I ⊕ I → I ⊕ I
  | .inl j => .inr (p j)
  | .inr i => .inl (p.symm i)

theorem swing_swing (p : Equiv.Perm I) : Function.Involutive (swing p) := by
  intro u
  cases u <;> simp [swing]
def doubled (p : Equiv.Perm I) : Equiv.Perm (I ⊕ I) :=
  ⟨swing p,swing p,swing_swing p,swing_swing p⟩
theorem doubled_paired (A : Matrix I I Bool) (p : Equiv.Perm I) (h : Valid A p) :
    Paired A (doubled p) := ⟨swing_swing p,fun j=>⟨p j,rfl,h j⟩⟩

def indicator (A : Matrix I I Bool) : Matrix I I Nat := fun i j=>if A i j then 1 else 0
end PEqualNP.Outside.L_meta_33605.Reverse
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
def physical {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (V k) :=
  (Equiv.equivCongr finSumFinEquiv finSumFinEquiv) (doubled p)
@[simp] theorem physical_L {k} (p : Equiv.Perm (Fin k)) (j : Fin k) : physical p (L j) = R (p j) := by
  change finSumFinEquiv ((doubled p) (finSumFinEquiv.symm (finSumFinEquiv _)))=_
  rw [Equiv.symm_apply_apply]
  rfl
@[simp] theorem physical_R {k} (p : Equiv.Perm (Fin k)) (i : Fin k) : physical p (R i) = L (p.symm i) := by
  change finSumFinEquiv ((doubled p) (finSumFinEquiv.symm (finSumFinEquiv _)))=_
  rw [Equiv.symm_apply_apply]
  rfl
theorem physical_inv {k} (p : Equiv.Perm (Fin k)) : Function.Involutive (physical p) := by
  intro u
  rcases vertex u with ⟨j,rfl⟩ | ⟨i,rfl⟩ <;> simp
theorem physical_inj {k} : Function.Injective (@physical k) := by
  intro p q eq
  apply Equiv.ext
  intro j
  have h:=congrArg (fun z : Equiv.Perm (V k)=>z (L j)) eq
  simpa using h
noncomputable def arcs {k} (A : Matrix (Fin k) (Fin k) Bool) : Finset (V k × V k) := by
  classical
  exact Finset.univ.filter (fun e=>admitted A e.1 e.2)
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
def frameWord (v : ℕ) := v.bits.flatMap (fun b=>[true,b])++[false]
theorem frameZero : frameWord 0=[false] := by decide
theorem singleton_frames {α : Type*} (l : List α) :
    (l.flatMap (fun _=>[false]))=List.replicate l.length false := by
  induction l with
  | nil=>rfl
  | cons a t ih=>simp [ih,List.replicate_succ]

theorem keep_last {ℓ k : Nat} (time : ℓ=k+1) (z : Fin ℓ→Nat)
    (low : ∀ i : Fin ℓ,i.val<k → z i=0) :
    (List.finRange ℓ).flatMap (fun i=>frameWord (z i)) =
      List.replicate k false ++ frameWord (z ⟨k,by omega⟩) := by
  let top : Fin ℓ := ⟨k,by omega⟩
  let f (i : Nat) := if i=k then frameWord (z top) else [false]
  have rewriteEntry (v : Fin ℓ) : frameWord (z v)=f v.val := by
    by_cases h : v.val=k
    · have eq : v=top := Fin.ext h
      simp [f,h,eq,top]
    · have lt := v.isLt
      rw [low v (by omega),frameZero]
      simp [f,h]
  have numbers : (List.finRange ℓ).map Fin.val = List.range ℓ := by
    apply List.ext_getElem <;> simp
  have early : (List.range k).flatMap f=List.replicate k false := by
    have e : (List.range k).flatMap f=(List.range k).flatMap (fun _=>[false]) := by
      apply List.flatMap_congr
      intro i hi
      have h := List.mem_range.mp hi
      simp [f,Nat.ne_of_lt h]
    rw [e,singleton_frames,List.length_range]
  calc
    _ = ((List.finRange ℓ).map Fin.val).flatMap f := by
      rw [List.flatMap_map]
      apply List.flatMap_congr
      exact fun i _=>rewriteEntry i
    _ = _ := by
      have rangeEq : List.range ℓ = List.range k ++ [k] := by rw [time,List.range_succ]
      rw [numbers,rangeEq,List.flatMap_append,early]
      simp [f,top]

theorem drop_prefix (u v w tail : List Bool) :
    (u++v++(w++tail)).drop (u.length+v.length+w.length)=tail := by
  have eq : u++v++(w++tail)=(u++v++w)++tail := by simp [List.append_assoc]
  rw [eq,←List.length_append,←List.length_append]
  simp
end PEqualNP.Outside.L_meta_33605.Reverse

namespace PEqualNP.Outside.L_meta_33605.Reverse
def Original : Prop :=
let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)

let frame := fun j : Nat => j.bits.flatMap (fun b => [true,b]) ++ [false]
∃ (count : List Bool → List Bool) (d : Nat), fast count ∧
∀ (n : Nat), 2 ≤ n →
  ∀ (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))),
  let ends := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧
    ∀ z ∈ neg, ¬(ends e ⊆ z.1) ∧ ¬(ends e ⊆ z.2))
  let proper := fun (X : Finset (Fin n)) (side : Fin n → Bool) =>
    ∀ e ∈ E, e.1 ∉ X → e.2 ∉ X → side e.1 ≠ side e.2
  (∀ R ∈ pos, ∀ e ∈ E, ends e ⊆ R → ∀ f ∈ E, ends f ⊆ R →
    ¬Disjoint (ends e) (ends f)) →
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R S : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
  let fits := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false)

  let size := fun f : Fn => (Finset.univ.filter (fun z : Fin n × Fin n =>
    z.1 < z.2 ∧ obs f {z.1,z.2} ∅ = true)).card
  let hist := fun s : Nat => Nat.card {f : Fn // fits f ∧ size f = s}

  let bank := fun R : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ R))
  let input := header n ++ header pos.length ++ pos.flatMap bank ++
    header neg.length ++ neg.flatMap (fun z => bank z.1 ++ bank z.2)

  ∀ (q b a : Nat), 2 ≤ b → 1 ≤ a →
    let possible := ∃ (X : Finset (Fin n)) (side : Fin n → Bool), X.card ≤ q ∧ proper X side
    let prefixBits := header q ++ header b ++ header a ++ input
    let ell := 2^(d*(q+1)) * (prefixBits.length+2)^d
    let out := fun tape : Fin ell → Bool => count (prefixBits ++ List.ofFn tape)
    (∀ tape, out tape = [] ↔ ¬possible) ∧
    (possible → ∃ (X : Finset (Fin n)) (side : Fin n → Bool),
      X.card ≤ q ∧ proper X side ∧
      ∃ z : (Fin ell → Bool) → Fin (n/2+1) → Nat,
        (∀ tape, out tape = bank X ++ List.ofFn side ++
          (List.finRange (n/2+1)).flatMap (fun s => frame (z tape s))) ∧
        (∀ tape s, z tape s = 0 ↔ hist s.val = 0) ∧
        2^a * Nat.card {tape : Fin ell → Bool // ∀ s : Fin (n/2+1),
          (4*b-4)*hist s.val ≤ z tape s ∧ z tape s ≤ (4*b+4)*hist s.val} ≥ (2^a-1)*2^ell)
end PEqualNP.Outside.L_meta_33605.Reverse
namespace PEqualNP.Outside.L_meta_33605.Reverse
abbrev Bits := List Bool
def fast (f : Bits→Bits) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : Bits=>x) (fun x : Bits=>x) f,
    ∀ i,Finite (M.tm.Γ i)
def prefix {k} (A : Matrix (Fin k) (Fin k) Bool) (a b : ℕ) :=
  hword 0 ++ hword b ++ hword a ++ inputWord A
theorem prefix_length {k} (A : Matrix (Fin k) (Fin k) Bool) (a b : ℕ) :
    (prefix A a b).length=6*k^2+12*k+a+b+8 := by
  simp only [prefix,List.length_append,inputWord_length,hword,List.length_replicate,List.length_cons,List.length_nil]
  omega
theorem reverse_estimator (bins0 : ∀ {k}, 0<k → ∀ (A : Matrix (Fin k) (Fin k) Bool) (s : ℕ),hist A s=if s=k then (indicator A).permanent else 0) (posted : Original) : ∃ (count : Bits→Bits) (d : ℕ), fast count ∧
    ∀ {k : ℕ}, 0<k → ∀ (A : Matrix (Fin k) (Fin k) Bool) (a b : ℕ), 2≤b → 1≤a →
    let ℓ := 2^d*((prefix A a b).length+2)^d
    ∃ z : (Fin ℓ→Bool)→Nat,
      (∀ tape,(count (prefix A a b++List.ofFn tape)).drop (5*k)=frameWord (z tape)) ∧
      (∀ tape,z tape=0 ↔ (indicator A).permanent=0) ∧
      2^a*Nat.card {tape : Fin ℓ→Bool // (4*b-4)*(indicator A).permanent≤z tape ∧
        z tape≤(4*b+4)*(indicator A).permanent} ≥ (2^a-1)*2^ℓ := by
  classical
  obtain ⟨count,d,fc,law⟩:=posted
  refine ⟨count,d,fc,?_⟩
  intro k hk A a b hb ha ℓ
  let h:=law (k+k) (by omega) (positives k) (negatives A)
  have star : ∀ Q∈positives k, ∀ e∈arcs A, ({e.1,e.2}:Finset (V k))⊆Q →
      ∀ f∈arcs A, ({f.1,f.2}:Finset (V k))⊆Q → ¬Disjoint ({e.1,e.2}:Finset (V k)) {f.1,f.2} := by
    intro Q hQ e he sub f hf sub'
    exact same_row A Q hQ _ _ _ _ ((Finset.mem_filter.mp he).2) ((Finset.mem_filter.mp hf).2) sub sub'
  have existsColor : ∃ (X : Finset (V k)) (side : V k→Bool), X.card≤0 ∧
      ∀ e∈arcs A,e.1∉X → e.2∉X → side e.1≠side e.2 := by
    refine ⟨∅,fun i=>decide (i∈cols),by simp,?_⟩
    exact fun e he _ _=>residual_color A _ _ ((Finset.mem_filter.mp he).2)
  have special:=((h star) 0 b a hb ha).2 existsColor
  simp only [Nat.zero_add,Nat.mul_one] at special
  let num:=(k+k)/2+1
  have num_eq : num=k+1 := by dsimp [num];omega
  let top : Fin num := ⟨k,by omega⟩
  let out (t : Fin ℓ→Bool) := count (prefix A a b ++ List.ofFn t)
  change ∃ (X : Finset (V k)) (side : V k→Bool), X.card≤0 ∧ _ ∧ ∃ est : (Fin ℓ→Bool)→Fin num→Nat,
    (∀ t,out t=bankword X++List.ofFn side++(List.finRange num).flatMap (fun i=>frameWord (est t i))) ∧
    (∀ t i,est t i=0 ↔ hist A i.val=0) ∧
    2^a * Nat.card {t : Fin ℓ→Bool // ∀ i : Fin num, (4*b-4)*hist A i.val≤est t i ∧
      est t i≤(4*b+4)*hist A i.val} ≥ (2^a-1)*2^ℓ at special
  obtain ⟨X,side,_,_,est,enc,zero,prob⟩:=special
  have bins:=bins0 hk A
  have other (t : Fin ℓ→Bool) (i : Fin num) (lt : i.val<k) : est t i=0 :=
    (zero t i).mpr (by simp [bins,Nat.ne_of_lt lt])
  refine ⟨fun t=>est t top,?_,?_,?_⟩
  · intro t
    have e:=enc t
    rw [keep_last num_eq (est t) (other t)] at e
    change (out t).drop (5*k)=_
    rw [e]
    have len : (bankword X).length+(List.ofFn side).length+(List.replicate k false).length=5*k := by
      simp [bankword];omega
    rw [←len]
    exact drop_prefix _ _ _ _
  · intro t
    simpa [bins,top] using zero t top
  · have eq (t : Fin ℓ→Bool) :
        (∀ i : Fin num,(4*b-4)*hist A i.val≤est t i ∧ est t i≤(4*b+4)*hist A i.val) ↔
        (4*b-4)*(indicator A).permanent≤est t top ∧ est t top≤(4*b+4)*(indicator A).permanent := by
      constructor
      · intro all
        simpa [bins,top] using all top
      · intro good i
        by_cases hit : i.val=k
        · have e : i=top := Fin.ext hit
          subst i
          simpa [bins,top] using good
        · have bound:=i.isLt
          rw [other t i (by omega),bins,if_neg hit]
          simp
    have same := Nat.card_congr (Equiv.subtypeEquivRight eq)
    simpa only [same] using prob
end PEqualNP.Outside.L_meta_33605.Reverse
