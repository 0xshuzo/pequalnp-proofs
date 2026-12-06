import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_553_aux

def rounded {n : ℕ} (w : Fin n → ℕ) (m : ℕ) (i : Fin n) := ((n+1)*(w i-m))/m

private theorem divBounds (a m : ℕ) (hm : 0<m) : m*(a/m) ≤ a ∧ a ≤ m*(a/m+1) := by
  have h:=Nat.mod_add_div a m
  have z:=Nat.mod_lt a hm
  constructor
  · omega
  · rw [Nat.mul_add, Nat.mul_one]
    omega

theorem pairStrict {n : ℕ} (w : Fin n → ℕ) (m : ℕ) (hm : 0<m)
    (minimal : ∀i,m≤w i) (P N : Finset (Fin n)) (levels : P.card < N.card)
    (heavier : (∑i∈N,w i) < ∑i∈P,w i) :
    (∑i∈N,rounded w m i) < ∑i∈P,rounded w m i := by
  let b := (n+1)*m
  have one (i : Fin n) :
      m*rounded w m i + b ≤ (n+1)*w i ∧
      (n+1)*w i ≤ m*rounded w m i + m + b := by
    obtain ⟨h₁,h₂⟩:=divBounds ((n+1)*(w i-m)) m hm
    have hsum : (n+1)*(w i-m)+(n+1)*m=(n+1)*w i := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (minimal i)]
    change m*rounded w m i ≤ _ at h₁
    change _ ≤ m*(rounded w m i+1) at h₂
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one] at h₂
    omega
  have left:=Finset.sum_le_sum (s:=N) (fun i _=>(one i).1)
  have right:=Finset.sum_le_sum (s:=P) (fun i _=>(one i).2)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at left right
  have sep : (n+1)*(∑i∈N,w i)<(n+1)*(∑i∈P,w i) :=
    Nat.mul_lt_mul_of_pos_left heavier (by omega)
  have diff : (P.card+1)*b≤N.card*b := Nat.mul_le_mul_right _ levels
  have cover : P.card≤n := by simpa using Finset.card_le_univ P
  have room : P.card*m≤b := Nat.mul_le_mul_right _ (show P.card≤n+1 by omega)
  by_contra h
  have bad : (∑i∈P,rounded w m i) ≤ ∑i∈N,rounded w m i := Nat.le_of_not_gt h
  have reverse := Nat.mul_le_mul_left m bad
  rw [Nat.add_mul, Nat.one_mul] at diff
  have buffer : P.card*m + P.card*b ≤ N.card*b := calc
    P.card*m + P.card*b ≤ b + P.card*b := Nat.add_le_add_right room _
    _ = P.card*b + b := Nat.add_comm _ _
    _ ≤ N.card*b := diff
  have upper : (n+1)*(∑ i∈P,w i) ≤ (n+1)*(∑ i∈N,w i) := calc
    _ ≤ m*(∑ i∈P,rounded w m i) + P.card*m + P.card*b := right
    _ = m*(∑ i∈P,rounded w m i) + (P.card*m + P.card*b) := Nat.add_assoc _ _ _
    _ ≤ m*(∑ i∈N,rounded w m i) + N.card*b := Nat.add_le_add reverse buffer
    _ ≤ _ := left
  exact (Nat.not_lt_of_ge upper) sep

theorem bounded {n : ℕ} (w : Fin n → ℕ) {m K : ℕ} (hm : 0<m) (spread : ∀i,w i≤K*m) :
    ∀i, rounded w m i≤(n+1)*K := by
  intro i
  unfold rounded
  have a : w i-m ≤ K*m := (Nat.sub_le _ _).trans (spread i)
  have h := Nat.mul_le_mul_left (n+1) a
  rw [←Nat.mul_assoc] at h
  exact (Nat.div_le_div_right h).trans (by rw [Nat.mul_div_cancel _ hm])

theorem separateLevels {n : ℕ} (w : Fin n → ℕ) {m : ℕ} (hm : 0<m) (minimal : ∀i,m≤w i)
    (θ r s : ℕ) (gap : r<s) :
    ∃ q : ℕ, (∀P : Finset (Fin n),P.card=r → θ≤∑i∈P,w i → q≤∑i∈P,rounded w m i) ∧
      (∀N : Finset (Fin n),N.card=s → (∑i∈N,w i)<θ → (∑i∈N,rounded w m i)<q) := by
  classical
  let neg := (Finset.univ : Finset (Finset (Fin n))).filter fun T=>T.card=s ∧ (∑i∈T,w i)<θ
  by_cases non : neg.Nonempty
  · let f := fun T : Finset (Fin n) => ∑i∈T,rounded w m i
    refine ⟨neg.sup f+1,?_,?_⟩
    · intro P pc yes
      have point (T : Finset (Fin n)) (ht : T∈neg) : f T < f P := by
        have h:=(Finset.mem_filter.mp ht).2
        exact pairStrict w m hm minimal P T (by omega) (Nat.lt_of_lt_of_le h.2 yes)
      obtain ⟨T,ht⟩:=non
      have pos:=point T ht
      have cap : neg.sup f ≤ f P-1 := Finset.sup_le (fun t ht=>by have z:=point t ht; omega)
      change neg.sup f + 1 ≤ f P
      omega
    · intro N nc no
      have member : N∈neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nc,no⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f:=f) member)
  · refine ⟨0,fun _ _ _=>Nat.zero_le _,?_⟩
    intro N nc no
    exact False.elim (non ⟨N,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nc,no⟩⟩)
end PEqualNP.Outside.L_clb_553_aux

namespace PEqualNP.Outside.L_clb_553_aux
open PEqualNP.ReadOnceFormula

def foldOr {n : ℕ} (base : Formula n) : List (Formula n) → Formula n
  | [] => base
  | h::t => .node .or h (foldOr base t)

def foldAnd {n : ℕ} (base : Formula n) : List (Formula n) → Formula n
  | [] => base
  | h::t => .node .and h (foldAnd base t)

theorem orYes {n : ℕ} (base : Formula n) (ls : List (Formula n)) (x : Fin n → Bool)
    (h : ∃ f∈ls,f.eval x=true) : (foldOr base ls).eval x=true := by
  induction ls with
  | nil => simp at h
  | cons a s ih =>
    obtain ⟨f,hf,good⟩:=h
    rcases List.mem_cons.mp hf with eq|old
    · subst f; simp [foldOr,Formula.eval,good]
    · have g:=ih ⟨f,old,good⟩
      simp [foldOr,Formula.eval,g]

theorem orNo {n : ℕ} (base : Formula n) (ls : List (Formula n)) (x : Fin n → Bool)
    (hb : base.eval x=false) (h : ∀ f∈ls,f.eval x=false) : (foldOr base ls).eval x=false := by
  induction ls with
  | nil => exact hb
  | cons a s ih =>
    have ha:=h a List.mem_cons_self
    have hs:=ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))
    simp [foldOr,Formula.eval,ha,hs]

theorem andYes {n : ℕ} (base : Formula n) (ls : List (Formula n)) (x : Fin n → Bool)
    (hb : base.eval x=true) (h : ∀ f∈ls,f.eval x=true) : (foldAnd base ls).eval x=true := by
  induction ls with
  | nil => exact hb
  | cons a s ih =>
    have ha:=h a List.mem_cons_self
    have hs:=ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))
    simp [foldAnd,Formula.eval,ha,hs]

theorem andNo {n : ℕ} (base : Formula n) (ls : List (Formula n)) (x : Fin n → Bool)
    (h : ∃ f∈ls,f.eval x=false) : (foldAnd base ls).eval x=false := by
  induction ls with
  | nil => simp at h
  | cons a s ih =>
    obtain ⟨f,hf,good⟩:=h
    rcases List.mem_cons.mp hf with eq|old
    · subst f; simp [foldAnd,Formula.eval,good]
    · have g:=ih ⟨f,old,good⟩
      simp [foldAnd,Formula.eval,g]

theorem costs {n L : ℕ} (base : Formula n) (ls : List (Formula n))
    (hb : base.leaves.length≤L) (h : ∀ f∈ls,f.leaves.length≤L) :
    (foldOr base ls).leaves.length ≤ (ls.length+1)*L ∧
    (foldAnd base ls).leaves.length ≤ (ls.length+1)*L := by
  induction ls with
  | nil => simpa [foldOr,foldAnd] using And.intro hb hb
  | cons a s ih =>
    have ha:=h a List.mem_cons_self
    obtain ⟨h₁,h₂⟩:=ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))
    simp only [foldOr,foldAnd,Formula.leaves,List.length_append,List.length_cons,Nat.add_one_mul]
    simp only [Nat.add_one_mul] at h₁ h₂
    omega

theorem joinLevels {n r s L : ℕ}
    (P : Fin (r+1) → (Fin n → Bool) → Prop) (N : Fin (s+1) → (Fin n → Bool) → Prop)
    (pair : ∀i j, ∃ f : Formula n, f.leaves.length≤L ∧
      (∀ x,P i x→f.eval x=true) ∧ (∀ x,N j x→f.eval x=false)) :
    ∃ f : Formula n, f.leaves.length≤(r+2)*((s+2)*L) ∧
      (∀i x,P i x→f.eval x=true) ∧ (∀j x,N j x→f.eval x=false) := by
  classical
  choose form good using pair
  let row (i:Fin (r+1)) := foldAnd (form i 0) ((List.finRange (s+1)).map (form i))
  let f := foldOr (row 0) ((List.finRange (r+1)).map row)
  have cost (i:Fin (r+1)) : (row i).leaves.length≤(s+2)*L := by
    have b:=costs (form i 0) ((List.finRange (s+1)).map (form i)) (good i 0).1
      (by intro f hf; obtain ⟨j,_,rfl⟩:=List.mem_map.mp hf; exact (good i j).1)
    simpa [row] using b.2
  have yes (i:Fin (r+1)) (x) (pos:P i x) : (row i).eval x=true := by
    apply andYes _ _ _ ((good i 0).2.1 x pos)
    intro f hf
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hf
    exact (good i j).2.1 x pos
  have no (i:Fin (r+1)) (j:Fin (s+1)) (x) (neg:N j x) : (row i).eval x=false := by
    apply andNo
    exact ⟨form i j,List.mem_map.mpr ⟨j,by simp,rfl⟩,(good i j).2.2 x neg⟩
  refine ⟨f,?_,?_,?_⟩
  · have b:=costs (row 0) ((List.finRange (r+1)).map row) (cost 0)
      (by intro g hg; obtain ⟨i,_,rfl⟩:=List.mem_map.mp hg; exact cost i)
    simpa [f] using b.1
  · intro i x hx
    apply orYes
    exact ⟨row i,List.mem_map.mpr ⟨i,by simp,rfl⟩,yes i x hx⟩
  · intro j x hx
    apply orNo _ _ _ (no 0 j x hx)
    intro g hg
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hg
    exact no i j x hx
end PEqualNP.Outside.L_clb_553_aux
namespace PEqualNP.Outside.L_clb_553_aux
open PEqualNP.ReadOnceFormula

def ones {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i=>x i=true

def interior {n : ℕ} (x : Fin n → Bool) := 0<(ones x).card ∧ (ones x).card<n
def weightTest {n : ℕ} (w : Fin n → ℕ) (θ : ℕ) (x : Fin n → Bool) :=
  decide (θ≤∑i∈ones x,w i)

def SmallBank (n M L : ℕ) := ∀(u : Fin n → ℕ), (∀i,u i≤M) → ∀q,
  ∃f : Formula n, f.leaves.length≤L ∧ ∀x,interior x → f.eval x=weightTest u q x

inductive Signed (n : ℕ)
| pos : Fin n → Signed n
| neg : Fin n → Signed n
| gate : Op → Signed n → Signed n → Signed n

def Signed.val {n : ℕ} : Signed n → (Fin n → Bool) → Bool
  | .pos i,x=>x i
  | .neg i,x=>!(x i)
  | .gate .and a b,x=>a.val x && b.val x
  | .gate .or a b,x=>a.val x || b.val x

def Signed.cost {n : ℕ} : Signed n → ℕ
  | .pos _ | .neg _ => 1
  | .gate _ a b => a.cost + b.cost

theorem single {n M L t : ℕ} (hM : 1≤M) (hL : 1≤L) (bank : SmallBank n M L)
    (s : Signed n) :
    ∃ f : Formula n, f.leaves.length≤s.cost*L ∧
      ∀ x, interior x → (ones x).card=t → f.eval x=s.val x := by
  induction s with
  | pos i =>
    exact ⟨.leaf i,by simpa [Signed.cost,Formula.leaves] using hL,fun _ _ _=>rfl⟩
  | neg i =>
    let u := fun j : Fin n=> if j=i then 0 else 1
    have h : ∀ j,u j≤M := by intro j; dsimp [u]; split <;> omega
    obtain ⟨f,cost,ok⟩:=bank u h t
    refine ⟨f,by simpa [Signed.cost] using cost,?_⟩
    intro x ix wt
    rw [ok x ix]
    have eq : (∑ j∈ones x,u j) = ((ones x).erase i).card := by
      have rem : ((ones x).erase i) = (ones x).filter (fun j=>j≠i) := by
        ext j
        simp [and_comm]
      rw [rem,Finset.card_eq_sum_ones,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji:j=i <;> simp [u,hji]
    simp only [weightTest,eq,Signed.val]
    cases e:x i with
    | false =>
      have out : i∉ones x := by simp [ones,e]
      simp [Finset.erase_eq_of_notMem out,wt]
    | true =>
      have mem : i∈ones x := by simp [ones,e]
      have positive:=ix.1
      rw [Finset.card_erase_of_mem mem,wt]
      simp only [Bool.not_true, decide_eq_false_iff_not]
      omega
  | gate op a b iha ihb =>
    obtain ⟨f,cf,hf⟩:=iha
    obtain ⟨g,cg,hg⟩:=ihb
    refine ⟨.node op f g,?_,?_⟩
    · simp only [Signed.cost,Formula.leaves,List.length_append,Nat.add_mul]
      exact Nat.add_le_add cf cg
    · intro x ix wt
      cases op <;> simp [Formula.eval,Signed.val,hf x ix wt,hg x ix wt]

theorem spreadInterior {n K m B : ℕ} (w : Fin n → ℕ) (hm : 0<m)
    (minimum : ∀i,m≤w i) (spread : ∀i,w i≤K*m) (hK : 1≤K) (hB : 1≤B)
    (θ : ℕ) (s : Signed n) (signed : ∀x:Fin n→Bool,s.val x=weightTest w θ x)
    (bank : SmallBank n ((n+1)*K) B) :
    ∃ f : Formula n, f.leaves.length≤(n+2)*((n+2)*((s.cost+1)*B)) ∧
      ∀ x,interior x → f.eval x=weightTest w θ x := by
  classical
  let P := fun (i:Fin (n+1)) (x:Fin n→Bool)=>interior x ∧ (ones x).card=i.val ∧ θ≤∑a∈ones x,w a
  let N := fun (j:Fin (n+1)) (x:Fin n→Bool)=>interior x ∧ (ones x).card=j.val ∧ (∑a∈ones x,w a)<θ
  have maxpos : 1≤(n+1)*K := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have wide : B≤(s.cost+1)*B := by rw [Nat.add_one_mul];omega
  have pair (i j : Fin (n+1)) : ∃f:Formula n, f.leaves.length≤(s.cost+1)*B ∧
      (∀x,P i x→f.eval x=true) ∧ (∀x,N j x→f.eval x=false) := by
    rcases lt_trichotomy i.val j.val with gap|same|rev
    · obtain ⟨q,hp,hn⟩:=separateLevels w hm minimum θ i.val j.val gap
      obtain ⟨f,len,ok⟩:=bank (rounded w m) (bounded w hm spread) q
      refine ⟨f,len.trans wide,?_,?_⟩
      · intro x h
        rw [ok x h.1]
        exact decide_eq_true (hp (ones x) h.2.1 h.2.2)
      · intro x h
        rw [ok x h.1]
        exact decide_eq_false (Nat.not_le_of_lt (hn (ones x) h.2.1 h.2.2))
    · obtain ⟨f,len,ok⟩:=single (t:=i.val) maxpos hB bank s
      refine ⟨f,len.trans (by rw [Nat.add_one_mul];omega),?_,?_⟩
      · intro x h
        rw [ok x h.1 h.2.1,signed]
        exact decide_eq_true h.2.2
      · intro x h
        rw [ok x h.1 (h.2.1.trans same.symm),signed]
        exact decide_eq_false (Nat.not_le_of_lt h.2.2)
    · obtain ⟨f,len,ok⟩:=bank (fun _=>1) (fun _=>maxpos) i.val
      refine ⟨f,len.trans wide,?_,?_⟩
      · intro x h
        rw [ok x h.1]
        simp [weightTest,h.2.1]
      · intro x h
        rw [ok x h.1]
        simp [weightTest,h.2.1,Nat.not_le_of_lt rev]
  obtain ⟨f,len,yes,no⟩:=joinLevels P N pair
  refine ⟨f,len,?_⟩
  intro x inner
  let i : Fin (n+1) := ⟨(ones x).card,by have:=inner.2;omega⟩
  by_cases h : θ≤∑a∈ones x,w a
  · simpa [weightTest,h] using yes i x ⟨inner,rfl,h⟩
  · simpa [weightTest,h] using no i x ⟨inner,rfl,Nat.lt_of_not_ge h⟩
theorem atZero {n} (f : Formula n) : f.eval (fun _=>false)=false := by
  induction f with
  | leaf => rfl
  | node op a b ha hb => cases op <;> simp [Formula.eval,ha,hb]

theorem spreadBand {n K m B : ℕ} (w : Fin n → ℕ) (hn : 1≤n) (hm : 0<m)
    (minimum : ∀i,m≤w i) (spread : ∀i,w i≤K*m) (hK : 1≤K) (hB : 1≤B)
    (θ : ℕ) (ht : 1≤θ) (s : Signed n) (signed : ∀x:Fin n→Bool,s.val x=weightTest w θ x)
    (bank : SmallBank n ((n+1)*K) B) :
    ∃ f : Formula n, f.leaves.length≤(n+2)*((n+2)*((s.cost+1)*B)) ∧
      ∀ x, (ones x).card≤(n - Nat.log 2 n)/2+Nat.log 2 n → f.eval x=weightTest w θ x := by
  obtain ⟨f,cost,inside⟩:=spreadInterior w hm minimum spread hK hB θ s signed bank
  refine ⟨f,cost,?_⟩
  intro x hi
  have lg:=Nat.log_lt_self 2 (show n≠0 by omega)
  by_cases h0 : (ones x).card=0
  · have empty:=Finset.card_eq_zero.mp h0
    have zero : x = fun _=>false := by
      funext i
      cases e:x i with
      | false => rfl
      | true =>
        have bad : i∈ones x := by simp [ones,e]
        simp [empty] at bad
    rw [zero,atZero]
    simp [weightTest,ones,show ¬θ≤0 by omega]
  · exact inside x ⟨by omega,by omega⟩
end PEqualNP.Outside.L_clb_553_aux
