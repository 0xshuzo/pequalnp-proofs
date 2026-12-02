import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18539

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool



def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

abbrev BFun (n : Nat) := (Fin n → Bool) → Bool
end PEqualNP.Outside.L_meta_18539
namespace PEqualNP.Outside.L_meta_18539.CleanSuffix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Finset
def tap (gs : List Gate) (x : Fin n → Bool) (w : Nat) := (wiresFrom gs (List.ofFn x)).getD w false
def roll (n : Nat) (gs : List Gate) (w : Nat) : List Nat → Circuit
  | [] => ⟨gs,w⟩
  | p::ps => roll n (gs ++ [⟨.or,[w,p]⟩]) (n+gs.length) ps

theorem rollCost (n : Nat) (ps : List Nat) (gs : List Gate) (w : Nat) :
    (roll n gs w ps).size=gs.length+ps.length := by
  induction ps generalizing gs w with
  | nil => simp [roll,Circuit.size]
  | cons p ps ih => simp [roll,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem rollOk (n : Nat) (ps : List Nat) (gs : List Gate) (w : Nat) (h : ∀ g∈gs,Ok g) :
    FanInTwo (roll n gs w ps) := by
  induction ps generalizing gs w with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact h _ hg
    · obtain rfl := List.mem_singleton.mp hg
      simp [Ok]

theorem rollSem (ps : List Nat) (gs : List Gate) (w : Nat) (hw : w<n+gs.length)
    (hp : ∀ p∈ps,p<n+gs.length) (x : Fin n → Bool) :
    (roll n gs w ps).eval (List.ofFn x) = (tap gs x w || ps.any (tap gs x)) := by
  induction ps generalizing gs w with
  | nil => simp [roll,tap,Circuit.eval,Circuit.wires,wiresFrom]
  | cons p ps ih =>
    let gs' : List Gate := gs++[⟨.or,[w,p]⟩]
    let m := n+gs.length
    have length : (wiresFrom gs (List.ofFn x)).length=m := by simp [m,length_wiresFrom]
    have full : wiresFrom gs' (List.ofFn x)=wiresFrom gs (List.ofFn x) ++ [tap gs x w || tap gs x p] := by
      rw [show gs'=gs++[⟨.or,[w,p]⟩] from rfl,wiresFrom_append]
      simp [wiresFrom,GateOp.eval,tap]
    have new : tap gs' x m=(tap gs x w || tap gs x p) := by
      unfold tap
      rw [full,←length,getD_snoc_eq]
      rfl
    have old (a : Nat) (ha : a<m) : tap gs' x a=tap gs x a := by
      unfold tap
      rw [full,List.getD_append]
      simpa only [length] using ha
    have tails : ps.any (tap gs' x)=ps.any (tap gs x) := List.any_congr rfl fun a ha => old a (hp a (List.mem_cons_of_mem _ ha))
    have top : m<n+gs'.length := by simp [gs',m]
    have rest (a : Nat) (ha : a∈ps) : a<n+gs'.length := lt_trans (hp a (List.mem_cons_of_mem _ ha)) top
    change (roll n gs' m ps).eval _ = _
    rw [ih gs' m top rest,new,tails]
    simp [Bool.or_assoc]

theorem readBank {k : Nat} (S : Finset (Fin k)) (gs : List Gate) (w : Fin k → Nat)
    (ok : ∀ g∈gs,Ok g) (valid : ∀ i∈S,w i<n+gs.length) (nonempty : S.Nonempty)
    (f : BFun n) (spec : ∀ x, f x=true ↔ ∃ i∈S,tap gs x (w i)=true) :
    HasCircuitSize n f (gs.length+S.card-1) := by
  classical
  let l := S.toList.map w
  have length : l.length=S.card := by simp [l]
  have truth (x : Fin n → Bool) : l.any (tap gs x)=f x := by
    apply Bool.eq_iff_iff.mpr
    simp [l,spec,List.any_eq_true]
  have active (a : Nat) (ha : a∈l) : a<n+gs.length := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact valid i (by simpa using hi)
  cases eq:l with
  | nil =>
    have := card_pos.mpr nonempty
    rw [eq] at length
    simp at length
    omega
  | cons u us =>
    have hu := active u (eq ▸ List.mem_cons_self)
    have hs (a : Nat) (ha : a∈us) := active a (eq ▸ List.mem_cons_of_mem u ha)
    refine ⟨roll n gs u us,rollOk n us gs u ok,?_,?_⟩
    · rw [rollCost]
      rw [eq,List.length_cons] at length
      omega
    · intro x
      rw [rollSem us gs u hu hs]
      simpa [eq] using truth x

end PEqualNP.Outside.L_meta_18539.CleanSuffix
namespace PEqualNP.Outside.L_meta_18539.CleanSuffix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open Finset
def boundary (k : Nat) (D : Circuit) := (suppsFrom D.gates (inputSupps k)).getD D.output ∅
theorem enough (D : Circuit) (x y : Fin k → Bool) (agree : ∀ i∈boundary k D,x i=y i) :
    D.eval (List.ofFn x)=D.eval (List.ofFn y) :=
  (agree_wiresFrom x y D.gates _ _ _ (agree_inputs x y)).2.2 D.output agree
theorem width (D : Circuit) (ok : FanInTwo D) : (boundary k D).card≤D.size+1 := by
  have b := cnt_suppsFrom D.gates 0 (inputSupps k) ok cnt_inputs {D.output}
  simpa [boundary,Circuit.size] using b
def select (P : Fin k → Bool) (z : Fin k → Bool) (i : Fin k) := P i && z i
theorem extracted (D : Circuit) (P : Fin k → Bool) (z : (Fin n → Bool) → Fin k → Bool)
    (f : BFun n) (blank : D.eval (List.ofFn fun _ : Fin k => false)=false)
    (correct : ∀ x, D.eval (List.ofFn (select P (z x)))=f x)
    (clean : ∀ x i, i∈boundary k D → P i=true → z x i=true → f x=true) (x) :
    f x=true ↔ ∃ i∈(boundary k D).filter (fun i => P i=true), z x i=true := by
  classical
  constructor
  · intro yes
    by_contra! no
    have same := enough D (select P (z x)) (fun _=>false) (fun i hi => by
      by_cases good : P i=true
      · have nh := no i (mem_filter.mpr ⟨hi,good⟩)
        simpa [select,good] using nh
      · simp [select,Bool.eq_false_iff.mpr good])
    rw [correct,blank,yes] at same
    contradiction
  · rintro ⟨i,hi,yes⟩
    exact clean x i (mem_filter.mp hi).1 (mem_filter.mp hi).2 yes

theorem priced {k n} (L R : List Gate) (l r : Fin k → Nat) (P : Fin k → Bool) (D : Circuit)
    (okL : ∀ t∈L,Ok t) (okR : ∀ t∈R,Ok t) (okD : FanInTwo D)
    (f g : BFun n) (onF : ∃ x,f x=true) (onG : ∃ x,g x=true)
    (blank : D.eval (List.ofFn fun _ : Fin k => false)=false)
    (cL : ∀ x,D.eval (List.ofFn (select P (fun i => tap L x (l i))))=f x)
    (cR : ∀ x,D.eval (List.ofFn (select (fun i => !P i) (fun i => tap R x (r i))))=g x)
    (safeL : ∀ x i, i∈boundary k D → P i=true → tap L x (l i)=true → f x=true)
    (safeR : ∀ x i, i∈boundary k D → (!P i)=true → tap R x (r i)=true → g x=true)
    (validL : ∀ i∈boundary k D,P i=true → l i<n+L.length)
    (validR : ∀ i∈boundary k D,(!P i)=true → r i<n+R.length) :
    ∃ a b, a+b+1≤L.length+R.length+D.size ∧ HasCircuitSize n f a ∧ HasCircuitSize n g b := by
  classical
  let S := boundary k D
  let X := S.filter fun i => P i=true
  let Y := S.filter fun i => (!P i)=true
  have sx := extracted D P (fun x i => tap L x (l i)) f blank cL safeL
  have sy := extracted D (fun i => !P i) (fun x i => tap R x (r i)) g blank cR safeR
  obtain ⟨x,hx⟩ := onF
  obtain ⟨i,hi,_⟩ := (sx x).mp hx
  obtain ⟨y,hy⟩ := onG
  obtain ⟨j,hj,_⟩ := (sy y).mp hy
  have liveL : X.Nonempty := ⟨i,hi⟩
  have liveR : Y.Nonempty := ⟨j,hj⟩
  have a := readBank X L l okL (fun i h => validL i (mem_filter.mp h).1 (mem_filter.mp h).2) liveL f sx
  have b := readBank Y R r okR (fun j h => validR j (mem_filter.mp h).1 (mem_filter.mp h).2) liveR g sy
  refine ⟨_,_,?_,a,b⟩
  have dx : Disjoint X Y := disjoint_left.mpr fun i hi hj => by
    have p := (mem_filter.mp hi).2
    have q := (mem_filter.mp hj).2
    rw [p] at q
    contradiction
  have all : X ∪ Y=S := by
    ext i
    cases e:P i <;> simp [X,Y,e]
  have count := card_union_of_disjoint dx
  rw [all] at count
  have bound : S.card ≤ D.size+1 := width D okD
  have := card_pos.mpr liveL
  have := card_pos.mpr liveR
  omega
end PEqualNP.Outside.L_meta_18539.CleanSuffix
namespace PEqualNP.Outside.L_meta_18539.CleanSuffix
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def rollAnd (n : Nat) (gs : List Gate) (w : Nat) : List Nat → Circuit
  | [] => ⟨gs,w⟩
  | p::ps => rollAnd n (gs ++ [⟨.and,[w,p]⟩]) (n+gs.length) ps

theorem rollAndCost (n : Nat) (ps : List Nat) (gs : List Gate) (w : Nat) :
    (rollAnd n gs w ps).size=gs.length+ps.length := by
  induction ps generalizing gs w with
  | nil => simp [rollAnd,Circuit.size]
  | cons p ps ih => simp [rollAnd,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem rollAndOk (n : Nat) (ps : List Nat) (gs : List Gate) (w : Nat) (h : ∀ g∈gs,Ok g) :
    FanInTwo (rollAnd n gs w ps) := by
  induction ps generalizing gs w with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact h _ hg
    · obtain rfl := List.mem_singleton.mp hg
      simp [Ok]

theorem rollAndSem (ps : List Nat) (gs : List Gate) (w : Nat) (hw : w<n+gs.length)
    (hp : ∀ p∈ps,p<n+gs.length) (x : Fin n → Bool) :
    (rollAnd n gs w ps).eval (List.ofFn x) = (tap gs x w && ps.all (tap gs x)) := by
  induction ps generalizing gs w with
  | nil => simp [rollAnd,tap,Circuit.eval,Circuit.wires,wiresFrom]
  | cons p ps ih =>
    let gs' : List Gate := gs++[⟨.and,[w,p]⟩]
    let m := n+gs.length
    have length : (wiresFrom gs (List.ofFn x)).length=m := by simp [m,length_wiresFrom]
    have full : wiresFrom gs' (List.ofFn x)=wiresFrom gs (List.ofFn x) ++ [tap gs x w && tap gs x p] := by
      rw [show gs'=gs++[⟨.and,[w,p]⟩] from rfl,wiresFrom_append]
      simp [wiresFrom,GateOp.eval,tap]
    have new : tap gs' x m=(tap gs x w && tap gs x p) := by
      unfold tap
      rw [full,←length,getD_snoc_eq]
      rfl
    have old (a : Nat) (ha : a<m) : tap gs' x a=tap gs x a := by
      unfold tap
      rw [full,List.getD_append]
      simpa only [length] using ha
    have tails : ps.all (tap gs' x)=ps.all (tap gs x) := List.all_congr rfl fun a ha => old a (hp a (List.mem_cons_of_mem _ ha))
    have top : m<n+gs'.length := by simp [gs',m]
    have rest (a : Nat) (ha : a∈ps) : a<n+gs'.length := lt_trans (hp a (List.mem_cons_of_mem _ ha)) top
    change (rollAnd n gs' m ps).eval _ = _
    rw [ih gs' m top rest,new,tails]
    simp [Bool.and_assoc]


theorem terminalOk (n : Nat) (ps : List Nat) (gs : List Gate) (w : Nat) (hw : w<n+gs.length) :
    (rollAnd n gs w ps).output<n+(rollAnd n gs w ps).gates.length := by
  induction ps generalizing gs w with
  | nil => exact hw
  | cons p ps ih => exact ih _ _ (by simp)

theorem signedRead (gs : List Gate) (w : Nat) (ns ps : List Nat)
    (ok : ∀ g∈gs,Ok g) (valid : ∀ i∈(w::ns)++ps,i<n+gs.length) :
    HasCircuitSize n (fun x => !(tap gs x w && ns.all (tap gs x)) || ps.any (tap gs x))
      (gs.length+ns.length+1+ps.length) := by
  let c := rollAnd n gs w ns
  let p := n+c.gates.length
  let ds := c.gates++[⟨.not,[c.output]⟩]
  have hw : w<n+gs.length := valid _ (by simp)
  have hn (a) (ha : a∈ns) : a<n+gs.length := valid _ (by simp [ha])
  have hp (a) (ha : a∈ps) : a<n+gs.length := valid _ (by simp [ha])
  have cost : c.gates.length=gs.length+ns.length := by
    exact rollAndCost n ns gs w
  have inv (x : Fin n → Bool) : tap ds x p= !(tap gs x w && ns.all (tap gs x)) := by
    have sem := rollAndSem ns gs w hw hn x
    change (wiresFrom c.gates (List.ofFn x)).getD c.output false=_ at sem
    change (wiresFrom (c.gates++[⟨.not,[c.output]⟩]) (List.ofFn x)).getD p false=_
    rw [wiresFrom_append]
    change ((wiresFrom c.gates (List.ofFn x))++[!(wiresFrom c.gates (List.ofFn x)).getD c.output false]).getD p false=_
    rw [show p=(wiresFrom c.gates (List.ofFn x)).length by simp [p,length_wiresFrom],getD_snoc_eq,sem]
  have prefix (ps' : List Nat) (base : List Gate) (i : Nat) :
      ∃ s,(rollAnd n base i ps').gates=base++s := by
    induction ps' generalizing base i with
    | nil => exact ⟨[],by simp [rollAnd]⟩
    | cons h t ih =>
      obtain ⟨s,hs⟩ := ih (base++[⟨.and,[i,h]⟩]) (n+base.length)
      exact ⟨⟨.and,[i,h]⟩::s,by simpa [rollAnd,List.append_assoc] using hs⟩
  obtain ⟨s,hs⟩ := prefix ns gs w
  change c.gates=gs++s at hs
  have old (x : Fin n → Bool) (a) (ha : a∈ps) : tap ds x a=tap gs x a := by
    unfold tap
    rw [show ds=gs++(s++[⟨.not,[c.output]⟩]) by simp [ds,hs,List.append_assoc],wiresFrom_append]
    exact getD_wiresFrom _ _ _ (by simpa [length_wiresFrom] using hp a ha)
  have okc : ∀ g∈c.gates,Ok g := rollAndOk n ns gs w ok
  have okd : ∀ g∈ds,Ok g := by
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact okc g hg
    · obtain rfl := List.mem_singleton.mp hg
      simp [Ok]
  refine ⟨roll n ds p ps,rollOk n ps ds p okd,?_,?_⟩
  · rw [rollCost]
    simp [ds,cost]
  · intro x
    have v : p<n+ds.length := by simp [p,ds]
    have vp (a) (ha : a∈ps) : a<n+ds.length := by
      have := hp a ha
      simp [ds,cost]
      omega
    rw [rollSem ps ds p v vp,inv]
    rw [List.any_congr (rfl : ps=ps) (fun a ha => old x a ha)]

end PEqualNP.Outside.L_meta_18539.CleanSuffix
