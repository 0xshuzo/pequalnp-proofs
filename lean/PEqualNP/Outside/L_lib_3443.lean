import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3443_aux

open PEqualNP.CircuitLowerBounds

private def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)]

private def run (gs : List Gate) (x : List Bool) := gs.foldl step x

private def read {m : Nat} (gs : List Gate) (x : Fin m → Bool) (i : Nat) : Bool :=
  (run gs (List.ofFn x)).getD i false

private theorem run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (step x g)).length = _
    rw [ih]
    simp [step,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem run_extend (gs : List Gate) (x : List Bool) :
    ∃ y, run gs x = x ++ y := by
  induction gs generalizing x with
  | nil => exact ⟨[],by simp [run]⟩
  | cons g gs ih =>
    obtain ⟨y,hy⟩ := ih (step x g)
    change ∃ y, run gs (step x g) = x ++ y
    exact ⟨_ ,by simpa [step,List.append_assoc] using hy⟩

private theorem read_append {m : Nat} (g h : List Gate) (x : Fin m → Bool)
    (i : Nat) (hi : i < m+g.length) : read (g++h) x i = read g x i := by
  unfold read
  have he : run (g++h) (List.ofFn x) = run h (run g (List.ofFn x)) := List.foldl_append
  rw [he]
  obtain ⟨z,hz⟩ := run_extend h (run g (List.ofFn x))
  rw [hz,List.getD_append]
  simpa [run_length] using hi

private theorem read_input {m : Nat} (g : List Gate) (x : Fin m → Bool) (i : Fin m) :
    read g x i.val = x i := by
  rw [show g = [] ++ g by rfl,read_append [] g x i.val (by simpa using i.isLt)]
  simp [read,run,List.getD_eq_getElem,i.isLt]

private theorem read_last {m : Nat} (g : List Gate) (x : Fin m → Bool) (op : Gate) :
    read (g++[op]) x (m+g.length) = op.op.eval (op.inputs.map fun i => read g x i) := by
  unfold read run
  rw [List.foldl_append]
  have he : (List.foldl step (List.ofFn x) g).length = m+g.length := by
    simpa only [run,List.length_ofFn] using run_length g (List.ofFn x)
  simp [step,List.getD_append_right,he]

private def gates {n : Nat} (gs : List Gate) (f : Fin n → Gate) :=
  gs ++ List.ofFn f

private def wire {n : Nat} (m : Nat) (gs : List Gate) (i : Fin n) := m+gs.length+i.val

private theorem wire_lt {m n : Nat} (gs : List Gate) (f : Fin n → Gate) (i : Fin n) :
    wire m gs i < m+(gates gs f).length := by
  simp only [wire,gates,List.length_append,List.length_ofFn]
  have := i.isLt
  omega

private theorem read_batch {m n : Nat} (gs : List Gate) (f : Fin n → Gate)
    (i : Fin n) (x : Fin m → Bool) (hi : ∀ j ∈ (f i).inputs, j < m+gs.length) :
    read (gates gs f) x (wire m gs i) = (f i).op.eval ((f i).inputs.map fun j => read gs x j) := by
  let q := List.ofFn f
  let prev := q.take i.val
  let rest := q.drop (i.val+1)
  have hq : q = prev ++ f i :: rest := by
    have ht : i.val < q.length := by simpa [q] using i.isLt
    conv_lhs => rw [← List.take_append_drop i.val q]
    rw [← List.cons_getElem_drop_succ (h := ht)]
    simp [prev,rest,q]
  let base := gs ++ prev
  have hbase : base.length = gs.length+i.val := by
    simp [base,prev,q,Nat.min_eq_left i.isLt.le]
  have hgs : gates gs f = (base ++ [f i]) ++ rest := by
    change gs ++ q = _
    conv_lhs => rw [hq]
    simp [base,List.append_assoc]
  rw [hgs,read_append _ _ x _ (by simp [wire,hbase]; omega)]
  rw [show wire m gs i = m+base.length by simp [wire,hbase,Nat.add_assoc],read_last]
  congr 1
  refine List.map_congr_left fun j hj => read_append gs prev x j (hi j hj)

private def valid (gs : List Gate) := PEqualNP.MetaComplexity.FanInTwo ⟨gs,0⟩

private def negCount (gs : List Gate) :=
  (gs.filter fun g => g.op.eval [true] = false).length

private theorem neg_append (gs hs : List Gate) :
    negCount (gs++hs) = negCount gs + negCount hs := by simp [negCount,List.filter_append]

private def Ext (gs hs : List Gate) (g n : Nat) :=
  ∃ tail, hs = gs ++ tail ∧ valid tail ∧ tail.length ≤ g ∧ negCount tail ≤ n

private theorem ext_refl (gs : List Gate) : Ext gs gs 0 0 :=
  ⟨[],by simp,by simp [valid,PEqualNP.MetaComplexity.FanInTwo],by simp,by simp [negCount]⟩

private theorem valid_append {g h : List Gate} (hg : valid g) (hh : valid h) : valid (g++h) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (hg v) (hh v)

private theorem ext_trans {gs hs ks : List Gate} {a b c d : Nat}
    (h : Ext gs hs a b) (h' : Ext hs ks c d) : Ext gs ks (a+c) (b+d) := by
  obtain ⟨s,rfl,hsv,hsg,hsn⟩ := h
  obtain ⟨t,rfl,htv,htg,htn⟩ := h'
  refine ⟨s++t,List.append_assoc _ _ _,valid_append hsv htv,?_,?_⟩
  · simpa using Nat.add_le_add hsg htg
  · rw [neg_append]
    exact Nat.add_le_add hsn htn

private theorem ext_le {gs hs : List Gate} {a b c d : Nat}
    (h : Ext gs hs a b) (hg : a ≤ c) (hn : b ≤ d) : Ext gs hs c d := by
  obtain ⟨s,he,hv,ha,hb⟩ := h
  exact ⟨s,he,hv,ha.trans hg,hb.trans hn⟩

private theorem ext_bound {m i : Nat} {gs hs : List Gate} {a b : Nat}
    (h : Ext gs hs a b) (hi : i < m+gs.length) : i < m+hs.length := by
  obtain ⟨s,rfl,_,_,_⟩ := h
  simp only [List.length_append]
  omega

private theorem ext_read {m i : Nat} {gs hs : List Gate} {a b : Nat}
    (h : Ext gs hs a b) (x : Fin m → Bool) (hi : i < m+gs.length) :
    read hs x i = read gs x i := by
  obtain ⟨s,rfl,_,_,_⟩ := h
  exact read_append gs s x i hi

private def bin (o : Bool) (p q : Nat) : Gate :=
  ⟨if o then GateOp.and else GateOp.or,[p,q]⟩

private def batch {n : Nat} (gs : List Gate) (o : Bool) (p q : Fin n → Nat) :=
  gates gs fun i => bin o (p i) (q i)

private theorem ext_batch {n : Nat} (gs : List Gate) (o : Bool) (p q : Fin n → Nat) :
    Ext gs (batch gs o p q) n 0 := by
  refine ⟨List.ofFn (fun i => bin o (p i) (q i)),rfl,?_,by simp,?_⟩
  · intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    cases o <;> simp [bin]
  · have he : (List.ofFn (fun i => bin o (p i) (q i))).filter
        (fun g => g.op.eval [true] = false) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro g hg
      obtain ⟨hg,hgate⟩ := List.mem_filter.mp hg
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      cases o <;> simp [bin,GateOp.eval] at hgate
    unfold negCount
    rw [he]
    simp

private theorem batch_bound {m n : Nat} (gs : List Gate) (o : Bool) (p q : Fin n → Nat) (i : Fin n) :
    wire m gs i < m+(batch gs o p q).length := wire_lt _ _ _

private theorem batch_read {m n : Nat} (gs : List Gate) (o : Bool) (p q : Fin n → Nat)
    (i : Fin n) (x : Fin m → Bool) (hp : p i < m+gs.length) (hq : q i < m+gs.length) :
    read (batch gs o p q) x (wire m gs i) =
      if o then (read gs x (p i) && read gs x (q i)) else (read gs x (p i) || read gs x (q i)) := by
  unfold batch
  rw [read_batch gs (fun i => bin o (p i) (q i)) i x]
  · cases o <;> simp [bin,GateOp.eval]
  · intro j hj
    simp only [bin,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact hp
    · exact hq

private def pivot (gs : List Gate) (t : Nat) := gs ++ [⟨GateOp.not,[t]⟩]

private theorem ext_pivot (gs : List Gate) (t : Nat) : Ext gs (pivot gs t) 1 1 := by
  refine ⟨_,rfl,?_,by simp,by simp [negCount,GateOp.eval]⟩
  intro g hg
  have h := List.mem_singleton.mp hg
  subst g
  simp

private theorem pivot_read {m : Nat} (gs : List Gate) (t : Nat) (x : Fin m → Bool) :
    read (pivot gs t) x (m+gs.length) = !(read gs x t) := by
  rw [pivot,read_last]
  rfl

private def weight {m : Nat} (x : Fin m → Bool) (n : Nat) :=
  ∑ i ∈ Finset.range n, if (List.ofFn x).getD i false then (1:Nat) else 0

private theorem weight_zero {m : Nat} (x : Fin m → Bool) : weight x 0 = 0 := by simp [weight]

private theorem weight_succ {m n : Nat} (x : Fin m → Bool) (hn : n < m) :
    weight x (n+1) = weight x n + if x ⟨n,hn⟩ then 1 else 0 := by
  unfold weight
  rw [Finset.sum_range_succ]
  simp [List.getD_eq_getElem,hn]

private theorem weight_bound {m : Nat} (x : Fin m → Bool) (n : Nat) : weight x n ≤ n := by
  unfold weight
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (1 : Nat) := Finset.sum_le_sum (fun _ _ => by split <;> omega)
    _ = _ := by simp

private def Chain (m n : Nat) (gs : List Gate) (w : Fin n → Nat) (v : (Fin m → Bool) → Nat) :=
  (∀ i, w i < m+gs.length) ∧ ∀ x i, read gs x (w i) = decide (i.val < v x)

private theorem sort_step (m n : Nat) (hn : n < m) (gs : List Gate) (w : Fin n → Nat)
    (hw : Chain m n gs w (fun x => weight x n)) :
    ∃ hs t, Ext gs hs (2*n) 0 ∧ Chain m (n+1) hs t (fun x => weight x (n+1)) := by
  let gs₁ := batch gs true w (fun _ => n)
  let carry : Fin n → Nat := wire m gs
  let prev (i : Fin n) := if i.val = 0 then n else carry ⟨i.val-1, by have := i.isLt; omega⟩
  let gs₂ := batch gs₁ false w prev
  let next (i : Fin (n+1)) := if hi : i.val < n then wire m gs₁ (⟨i.val,hi⟩ : Fin n)
    else if hn' : 0 < n then carry ⟨n-1,by omega⟩ else n
  have h₁ : Ext gs gs₁ n 0 := ext_batch _ _ _ _
  have h₂ : Ext gs₁ gs₂ n 0 := ext_batch _ _ _ _
  have cBound (i : Fin n) : carry i < m+gs₁.length := batch_bound _ _ _ _ _
  have pBound (i : Fin n) : prev i < m+gs₁.length := by
    unfold prev
    split
    · omega
    · exact cBound _
  have hread (x : Fin m → Bool) (i : Fin n) :
      read gs₁ x (carry i) = (decide (i.val < weight x n) && x ⟨n,hn⟩) := by
    dsimp [carry,gs₁]
    rw [batch_read _ _ _ _ _ _ (hw.1 i) (by omega)]
    rw [hw.2 x i,read_input gs x ⟨n,hn⟩]
    rfl
  refine ⟨gs₂,next,ext_le (ext_trans h₁ h₂) (by omega) (by simp),⟨?_,?_⟩⟩
  · intro i
    unfold next
    split
    · exact batch_bound _ _ _ _ _
    · split
      · exact ext_bound h₂ (cBound _)
      · omega
  · intro x i
    have hweight := weight_bound x n
    change read gs₂ x (next i) = decide (i.val < weight x (n+1))
    rw [weight_succ x hn]
    unfold next
    by_cases hi : i.val < n
    · rw [dite_eq_left hi]
      let j : Fin n := ⟨i.val,hi⟩
      change read (batch gs₁ false w prev) x (wire m gs₁ j) = _
      rw [batch_read _ _ _ _ _ _ (ext_bound h₁ (hw.1 j)) (pBound j),ext_read h₁ x (hw.1 j),hw.2 x j]
      simp only [Bool.false_eq_true,ite_false]
      by_cases hj : i.val = 0
      · have hp : prev j = n := by simp [prev,j,hj]
        rw [hp,read_input gs₁ x ⟨n,hn⟩]
        cases hx : x ⟨n,hn⟩ <;> simp [hx,hj,j]
      · have hp : prev j = carry ⟨i.val-1,by omega⟩ := by simp [prev,j,hj]
        rw [hp,hread]
        cases hx : x ⟨n,hn⟩
        · simp [hx,j]
        · simp only [hx,Bool.and_true,ite_true,j]
          have he : i.val < weight x n + 1 ↔
              i.val < weight x n ∨ i.val-1 < weight x n := by omega
          by_cases ha : i.val < weight x n <;>
            by_cases hb : i.val-1 < weight x n <;> simp [he,ha,hb]
    · rw [dite_eq_right hi]
      have hEq : i.val = n := by have := i.isLt; omega
      by_cases hn' : 0 < n
      · rw [dite_eq_left hn',ext_read h₂ x (cBound _),hread]
        simp only [hEq]
        cases hx : x ⟨n,hn⟩
        · simp [hx,not_lt_of_ge hweight]
        · simp only [hx,Bool.and_true,ite_true]
          simpa using (show n-1 < weight x n ↔ n < weight x n+1 by omega)
      · have h0 : n = 0 := by omega
        have hh : weight x n = 0 := by rw [h0]; exact weight_zero x
        rw [dite_eq_right hn',read_input gs₂ x ⟨n,hn⟩,hEq,hh,zero_add]
        cases x ⟨n,hn⟩ <;> simp [h0]

private theorem sort (m n : Nat) (hn : n ≤ m) :
    ∃ gs w, Ext [] gs (n*(n-1)) 0 ∧ Chain m n gs w (fun x => weight x n) := by
  induction n with
  | zero => exact ⟨[],Fin.elim0,ext_refl _,⟨fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨gs,w,he,hw⟩ := ih (by omega)
    obtain ⟨hs,t,he',hv⟩ := sort_step m n (by omega) gs w hw
    have hg : n*(n-1)+2*n ≤ (n+1)*((n+1)-1) := by
      cases n with
      | zero => simp
      | succ n => simp only [Nat.succ_sub_one]; ring_nf; omega
    exact ⟨hs,t,ext_le (ext_trans he he') hg (by simp),hv⟩

private def Dual (m n : Nat) (gs : List Gate) (w : Fin n → Nat) (v : (Fin m → Bool) → Nat) :=
  (∀ i, w i < m+gs.length) ∧ ∀ x i, read gs x (w i) = !decide (i.val < v x)

private theorem invert (r m : Nat) :
    ∀ (n : Nat) (hn : n < 2^r) (gs : List Gate) (w : Fin n → Nat) (v : (Fin m → Bool) → Nat),
      (∀ x, v x ≤ n) → Chain m n gs w v →
      ∃ hs t, Ext gs hs (4*n) r ∧ Dual m n hs t v := by
  induction r with
  | zero =>
    intro n hn gs w v hv hw
    have h0 : n = 0 := by simpa using hn
    subst n
    exact ⟨gs,Fin.elim0,ext_refl _,fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ r ih =>
    intro n hn gs w v hv hw
    by_cases hz : n = 0
    · subst n
      exact ⟨gs,Fin.elim0,ext_le (ext_refl _) (by simp) (Nat.zero_le _),
        fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
    let h := n/2
    let u := n-h-1
    have hh : h < n := by dsimp [h]; omega
    have hu : u ≤ h := by dsimp [u,h]; omega
    have hs : h+u+1 = n := by dsimp [u]; omega
    have hsub : h < 2^r := by rw [pow_succ] at hn; dsimp [h]; omega
    let mid : Fin n := ⟨h,hh⟩
    let low : Fin h → Fin n := fun i => ⟨i.val,i.isLt.trans hh⟩
    let high : Fin u → Fin n := fun i => ⟨h+1+i.val,by have := i.isLt; omega⟩
    let gp := pivot gs (w mid)
    let p := m+gs.length
    let ga := batch gp true (w ∘ low) (fun _ => p)
    let wa : Fin h → Nat := wire m gp
    let go := batch ga false (fun i : Fin u => wa (i.castLE hu)) (w ∘ high)
    let wq (i : Fin h) := if hi : i.val < u then wire m ga (⟨i.val,hi⟩ : Fin u) else wa i
    let vq (x : Fin m → Bool) := if v x ≤ h then v x else v x-(h+1)
    have ep : Ext gs gp 1 1 := ext_pivot _ _
    have ea : Ext gp ga h 0 := ext_batch _ _ _ _
    have eo : Ext ga go u 0 := ext_batch _ _ _ _
    have bp : p < m+gp.length := by simp [p,gp,pivot]
    have ba (i : Fin h) : wa i < m+ga.length := batch_bound _ _ _ _ _
    have rwP (x : Fin m → Bool) : read gp x p = !decide (h < v x) := by
      rw [show read gp x p = !(read gs x (w mid)) from pivot_read _ _ _,hw.2 x mid]
    have rwA (x : Fin m → Bool) (i : Fin h) :
        read ga x (wa i) = (decide (i.val < v x) && !decide (h < v x)) := by
      change read (batch gp true (w ∘ low) (fun _ => p)) x (wire m gp i) = _
      rw [batch_read gp true (w ∘ low) (fun _ => p) i x (ext_bound ep (hw.1 (low i))) bp]
      simp only [Function.comp_apply,ite_true]
      rw [ext_read ep x (hw.1 (low i)),hw.2 x (low i),rwP] <;> rfl
    have rwO (x : Fin m → Bool) (i : Fin u) :
        read go x (wire m ga i) =
          ((decide (i.val < v x) && !decide (h < v x)) || decide (h+1+i.val < v x)) := by
      change read (batch ga false (fun i : Fin u => wa (i.castLE hu)) (w ∘ high)) x _ = _
      rw [batch_read ga false (fun i : Fin u => wa (i.castLE hu)) (w ∘ high) i x
        (ba (i.castLE hu)) (ext_bound (ext_trans ep ea) (hw.1 (high i)))]
      simp only [Function.comp_apply,Bool.false_eq_true,ite_false]
      rw [rwA,ext_read (ext_trans ep ea) x (hw.1 (high i)),hw.2 x (high i)] <;> rfl
    have hvq (x : Fin m → Bool) : vq x ≤ h := by
      have := hv x
      unfold vq
      split <;> omega
    have hq : Chain m h go wq vq := by
      constructor
      · intro i
        unfold wq
        split
        · exact batch_bound _ _ _ _ _
        · exact ext_bound eo (ba _)
      · intro x i
        by_cases hi : i.val < u
        · rw [show wq i = wire m ga (⟨i.val,hi⟩ : Fin u) by simp [wq,hi],rwO]
          by_cases hm : v x ≤ h
          · have he : ¬ h+1+i.val < v x := by omega
            simp [vq,hm,he,not_lt_of_ge hm]
          · have he : h+1+i.val < v x ↔ i.val < v x-(h+1) := by omega
            simp [vq,hm,he,Nat.lt_of_not_ge hm]
        · rw [show wq i = wa i by simp [wq,hi],ext_read eo x (ba i),rwA]
          by_cases hm : v x ≤ h
          · simp [vq,hm,not_lt_of_ge hm]
          · have hv' := hv x
            have he : ¬ i.val < v x-(h+1) := by omega
            simp [vq,hm,he,Nat.lt_of_not_ge hm]
    obtain ⟨gq,z,eq,hz⟩ := ih h hsub go wq vq hvq hq
    let gl := batch gq true (fun _ : Fin h => p) z
    let gr := batch gl false (fun _ : Fin u => p) (fun i => z (i.castLE hu))
    let t (i : Fin n) :=
      if hi : i.val < h then wire m gq (⟨i.val,hi⟩ : Fin h)
      else if he : i.val = h then p else wire m gl (⟨i.val-(h+1),by have := i.isLt; omega⟩ : Fin u)
    have el : Ext gq gl h 0 := ext_batch _ _ _ _
    have er : Ext gl gr u 0 := ext_batch _ _ _ _
    have epq := ext_trans (ext_trans ea eo) eq
    have bpq := ext_bound epq bp
    have bpl := ext_bound el bpq
    have bpgr := ext_bound er bpl
    have hPq (x : Fin m → Bool) : read gq x p = !decide (h < v x) := by
      rw [ext_read epq x bp,rwP]
    have hPl (x : Fin m → Bool) : read gl x p = !decide (h < v x) := by
      rw [ext_read el x bpq,hPq]
    have eall := ext_trans (ext_trans (ext_trans ep epq) el) er
    have hh₂ : 2*h ≤ n := by dsimp [h]; omega
    refine ⟨gr,t,ext_le eall (by omega) (by omega),⟨?_,?_⟩⟩
    · intro i
      unfold t
      split
      · exact ext_bound er (batch_bound _ _ _ _ _)
      · split
        · exact bpgr
        · exact batch_bound _ _ _ _ _
    · intro x i
      by_cases hi : i.val < h
      · let j : Fin h := ⟨i.val,hi⟩
        have ht : t i = wire m gq j := by simp [t,j,hi]
        rw [ht,ext_read er x (batch_bound gq true (fun _ : Fin h => p) z j)]
        change read (batch gq true (fun _ : Fin h => p) z) x _ = _
        rw [batch_read _ _ _ _ _ _ bpq (hz.1 j)]
        simp only [ite_true]
        rw [hPq,hz.2 x j]
        by_cases hm : v x ≤ h
        · simp [j,vq,hm,not_lt_of_ge hm]
        · have he : i.val < v x := by omega
          simp [j,he,Nat.lt_of_not_ge hm]
      · by_cases hei : i.val = h
        · rw [show t i = p by simp [t,hi,hei],ext_read er x bpl,hPl,hei]
        · let j : Fin u := ⟨i.val-(h+1),by have := i.isLt; omega⟩
          have ht : t i = wire m gl j := by simp [t,hi,hei,j]
          rw [ht]
          change read (batch gl false (fun _ : Fin u => p) (fun i => z (i.castLE hu))) x _ = _
          rw [batch_read gl false (fun _ : Fin u => p) (fun i => z (i.castLE hu)) j x
            bpl (ext_bound el (hz.1 (j.castLE hu)))]
          simp only [Bool.false_eq_true,ite_false]
          rw [hPl,ext_read el x (hz.1 (j.castLE hu)),hz.2 x (j.castLE hu)]
          by_cases hm : v x ≤ h
          · have he : ¬ i.val < v x := by omega
            simp [he,not_lt_of_ge hm]
          · have he : i.val-(h+1) < v x-(h+1) ↔ i.val < v x := by omega
            simp [vq,hm,Nat.lt_of_not_ge hm,j,he]

private theorem weight_as_sum {m : Nat} (x : Fin m → Bool) :
    (∑ i : Fin m, if x i then (1:Nat) else 0) = weight x m := by
  unfold weight
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [List.getD_eq_getElem,i.isLt]

private theorem complement_count (n a : Nat) (ha : a ≤ n) :
    (∑ i : Fin n, if i.val < a then (0:Nat) else 1) = n-a := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => i.val < a)
  rw [Fin.card_filter_val_lt,min_eq_right ha,Finset.card_univ,Fintype.card_fin] at h
  have he : ((Finset.univ : Finset (Fin n)).filter (fun i => ¬ i.val < a)).card = n-a := by omega
  rw [← he,Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < a <;> simp [hi]

private theorem solve (m k r : Nat) (hk : 1 ≤ k) (hr : m/k < 2^r) :
    ∃ (g : List Gate) (N : Nat) (o : Fin N → Nat),
      valid g ∧ negCount g ≤ r ∧ g.length ≤ m*(m-1)+4*(m/k) ∧
      (∃ e : Fin m → Fin N, Function.Injective e ∧
          ∀ (x : Fin m → Bool) (i : Fin m), read g x (o (e i)) = x i) ∧
      ∃ a, ∀ x : Fin m → Bool,
        let c := ((Finset.univ : Finset (Fin N)).filter (fun i => read g x (o i) = true)).card
        a ≤ c ∧ c < a+k := by
  let M := m/k
  obtain ⟨g,w,eg,hg⟩ := sort m m le_rfl
  have hk' : 0 < k := hk
  have tap_mul (i : Fin M) : (i.val+1)*k ≤ m :=
    (Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)).trans (Nat.div_mul_le_self m k)
  have tap_pos (i : Fin M) : 0 < (i.val+1)*k := Nat.mul_pos (Nat.succ_pos _) hk'
  let ix (i : Fin M) : Fin m := ⟨(i.val+1)*k-1,by have := tap_mul i; have := tap_pos i; omega⟩
  let t (i : Fin M) := w (ix i)
  let val (x : Fin m → Bool) := weight x m / k
  have hval (x : Fin m → Bool) : val x ≤ M := Nat.div_le_div_right (weight_bound x m)
  have hchain : Chain m M g t val := by
    refine ⟨fun i => hg.1 (ix i),fun x i => ?_⟩
    have hd : i.val+1 ≤ val x ↔ (i.val+1)*k ≤ weight x m := Nat.le_div_iff_mul_le hk'
    have hpre : (ix i).val < weight x m ↔ i.val < val x := by
      have := tap_pos i
      change (i.val+1)*k-1 < weight x m ↔ i.val < val x
      omega
    exact (hg.2 x (ix i)).trans (by simp only [hpre])
  obtain ⟨h,z,eh,hDual⟩ := invert r m M hr g t val hval hchain
  obtain ⟨s,es,hv,hl,hn⟩ := ext_trans eg eh
  have es' : h = s := by simpa using es
  let O := Fin m ⊕ (Fin M × Fin k)
  let N := Fintype.card O
  let label : O ≃ Fin N := Fintype.equivFin O
  let out (i : Fin N) := (label.symm i).elim Fin.val (fun p => z p.1)
  refine ⟨h,N,out,es'.symm ▸ hv,es'.symm ▸ (Nat.zero_add r ▸ hn),es'.symm ▸ hl,
    ⟨fun i => label (Sum.inl i),fun i j hij => Sum.inl.inj (label.injective hij),?_⟩,
    k*M, fun x => ?_⟩
  · intro x i
    simpa [out] using read_input h x i
  · let cnt := ((Finset.univ : Finset (Fin N)).filter (fun i => read h x (out i) = true)).card
    have hc : cnt = weight x m + k*(M-val x) := by
      unfold cnt
      rw [Finset.card_filter]
      let b (i : Fin N) : Nat := if read h x (out i) = true then 1 else 0
      change (∑ i : Fin N, b i) = _
      rw [← Equiv.sum_comp label b]
      change (∑ i : Fin m ⊕ (Fin M × Fin k), b (label i)) = _
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      have hL : (∑ i : Fin m, b (label (Sum.inl i))) = weight x m := by
        rw [← weight_as_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [b,out,read_input]
      have hR : (∑ i : Fin M, ∑ j : Fin k, b (label (Sum.inr (i,j)))) =
          k*(M-val x) := by
        have hil (i : Fin M) (j : Fin k) :
            b (label (Sum.inr (i,j))) = if i.val < val x then 0 else 1 := by
          have hd : read h x (out (label (Sum.inr (i,j)))) = !decide (i.val < val x) := by
            simpa [out] using hDual.2 x i
          by_cases hi : i.val < val x <;> simp [b,hd,hi]
        simp_rw [hil,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [← Finset.mul_sum,complement_count M (val x) (hval x)]
        simp
      rw [hL,hR]
    have hdiv : weight x m % k + k*val x = weight x m := Nat.mod_add_div _ _
    have he : k*(M-val x)+k*val x = k*M := by rw [← Nat.mul_add,Nat.sub_add_cancel (hval x)]
    have hm := Nat.mod_lt (weight x m) hk'
    change k*M ≤ cnt ∧ cnt < k*M+k
    omega

end PEqualNP.Outside.L_lib_3443_aux

theorem PEqualNP.Outside.L_lib_3443 :
    ∀ (m k r : ℕ), 1 ≤ k → m / k < 2 ^ r →
  ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (N : ℕ) (out : Fin N → ℕ),
    PEqualNP.MetaComplexity.FanInTwo ⟨gates, 0⟩ ∧
    (gates.filter (fun g => g.op.eval [true] = false)).length ≤ r ∧
    gates.length ≤ m * (m - 1) + 4 * (m / k) ∧
    (∃ e : Fin m → Fin N, Function.Injective e ∧
      ∀ (x : Fin m → Bool) (i : Fin m), (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out (e i)) false = x i) ∧
    (∃ a : ℕ, ∀ x : Fin m → Bool,
      a ≤ (Finset.univ.filter (fun j : Fin N => (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out j) false = true)).card ∧
      (Finset.univ.filter (fun j : Fin N => (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out j) false = true)).card < a + k) := by
  exact L_lib_3443_aux.solve
