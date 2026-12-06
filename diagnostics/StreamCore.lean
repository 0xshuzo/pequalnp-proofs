import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_709_aux.GroundAnchor

abbrev Ground := Fin 11
abbrev Wire := Finset Ground

def label (a b : Wire) (z : Ground) : Fin 3 :=
  if z ∈ a then 0 else if z ∈ b then 1 else 2

theorem zero_iff (a b : Wire) (z : Ground) : label a b z = 0 ↔ z ∈ a := by
  by_cases ha : z ∈ a <;> by_cases hb : z ∈ b <;> simp [label,ha,hb]

theorem one_iff (a b : Wire) (hd : Disjoint a b) (z : Ground) :
    label a b z = 1 ↔ z ∈ b := by
  by_cases ha : z ∈ a
  · have hb : z ∉ b := fun h => (Finset.disjoint_left.mp hd) ha h
    simp [label,ha,hb]
  · by_cases hb : z ∈ b <;> simp [label,ha,hb]

theorem two_iff (a b : Wire) (z : Ground) :
    label a b z = 2 ↔ z ∈ (a ∪ b)ᶜ := by
  by_cases ha : z ∈ a <;> by_cases hb : z ∈ b <;> simp [label,ha,hb]

theorem fiber_size (a b : Wire) (ha : a.card = 4) (hb : b.card = 4)
    (hd : Disjoint a b) (k : Fin 3) :
    Fintype.card {z : Ground // label a b z = k} = if k = 2 then 3 else 4 := by
  have transfer (s : Wire) (i : Fin 3) (equiv : ∀z, label a b z = i ↔ z ∈ s) :
      Fintype.card {z : Ground // label a b z = i} = s.card := by
    let e : {z : Ground // label a b z = i} ≃ {z : Ground // z ∈ s} :=
      Equiv.subtypeEquivRight equiv
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  fin_cases k
  · exact (transfer a 0 (zero_iff a b)).trans ha
  · exact (transfer b 1 (one_iff a b hd)).trans hb
  · have hcomp : (a ∪ b)ᶜ.card = 3 := by
      rw [Finset.card_compl,Finset.card_union_of_disjoint hd,ha,hb]
      decide
    exact (transfer _ 2 (two_iff a b)).trans hcomp

theorem transport (a b c d : Wire) (ha : a.card = 4) (hb : b.card = 4)
    (hc : c.card = 4) (hd : d.card = 4) (hab : Disjoint a b) (hcd : Disjoint c d) :
    ∃ e : Equiv.Perm Ground, a.map e.toEmbedding = c ∧ b.map e.toEmbedding = d := by
  classical
  let eF (i : Fin 3) : {z : Ground // label a b z = i} ≃ {z : Ground // label c d z = i} :=
    Fintype.equivOfCardEq ((fiber_size a b ha hb hab i).trans (fiber_size c d hc hd hcd i).symm)
  let e : Equiv.Perm Ground :=
    ((Equiv.sigmaFiberEquiv (label a b)).symm.trans (Equiv.sigmaCongrRight eF)).trans
      (Equiv.sigmaFiberEquiv (label c d))
  have keep (z : Ground) : label c d (e z) = label a b z := by
    exact (eF (label a b z) ⟨z,rfl⟩).property
  have mapped (x y : Wire) (mem : ∀z, z ∈ x ↔ e z ∈ y) : x.map e.toEmbedding = y := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    constructor
    · intro h
      obtain ⟨t,ht,et⟩ := Finset.mem_map.mp h
      have te : t = v := e.injective et
      subst t
      exact (mem v).mp ht
    · intro h
      exact Finset.mem_map.mpr ⟨v,(mem v).mpr h,rfl⟩
  refine ⟨e,mapped a c (fun z => ?_),mapped b d (fun z => ?_)⟩
  · rw [← zero_iff a b z, ← zero_iff c d (e z),keep]
  · rw [← one_iff a b hab z, ← one_iff c d hcd (e z),keep]

end PEqualNP.Outside.L_clb_709_aux.GroundAnchor

namespace PEqualNP.Outside.L_clb_709_aux.Replay
def fromWords (xs : List Nat) : Nat := xs.foldr (fun lo hi => 18446744073709551616 * hi + lo) 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
abbrev I := Fin 330
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
abbrev Pt := I × I
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def num (p : Pt) : Nat := 512*p.1.val+p.2.val
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def row (n : Nat) := n / 512
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def col (n : Nat) := n % 512
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem row_num (p : Pt) : row (num p) = p.1.val := by
 have := p.2.isLt
 dsimp [row,num]; omega
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem col_num (p : Pt) : col (num p) = p.2.val := by
 have := p.2.isLt
 dsimp [col,num]; omega
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem num_inj : Function.Injective num := by
 intro p q h
 apply Prod.ext
 · exact Fin.ext (by simpa only [row_num] using congrArg row h)
 · exact Fin.ext (by simpa only [col_num] using congrArg col h)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def bit (z k : Nat) : Prop := z.testBit k = true
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def inside (X Y : Nat) (p : Pt) : Prop := bit X p.1.val ∧ bit Y p.2.val
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def has (a : Array Nat) (i j : Nat) : Bool := (a[i]?.getD 0).testBit j
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Valid (dis forb : Array Nat) (s : Finset Pt) : Prop :=
 (∀ p ∈ s, has dis p.1 p.2 = true) ∧
 (∀ p ∈ s, ∀ q ∈ s, has forb p.1 q.2 = false)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Cap (dis forb : Array Nat) (X Y : Nat) : Prop :=
 ∀ s : Finset Pt, Valid dis forb s → (∀ p ∈ s, inside X Y p) → s.card ≤ 150
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def conflict (forb : Array Nat) (u v : Nat) : Bool :=
 has forb (row u) (col v) || has forb (row v) (col u)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def clique (forb : Array Nat) : List Nat → Bool
 | [] => true
 | u::us => (us.all (conflict forb u)) && clique forb us
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem clique_only (forb dis : Array Nat) {s : Finset Pt} (hs : Valid dis forb s)
 {us : List Nat} (hc : clique forb us = true) {p q : Pt}
 (hp : p∈s) (hq : q∈s) (hpu : num p∈us) (hqu : num q∈us) : p=q := by
 have clash {a b : Pt} (ha : a∈s) (hb : b∈s) : conflict forb (num a) (num b) = false := by
   simp [conflict,row_num,col_num,hs.2 _ ha _ hb,hs.2 _ hb _ ha]
 induction us with
 | nil => simp at hpu
 | cons x xs ih =>
   have hh := Bool.and_eq_true_iff.mp hc
   rcases List.mem_cons.mp hpu with h|h
   · rcases List.mem_cons.mp hqu with k|k
     · exact num_inj (h.trans k.symm)
     · have z := List.all_eq_true.mp hh.1 _ k
       rw [← h,clash hp hq] at z
       contradiction
   · rcases List.mem_cons.mp hqu with k|k
     · have z := List.all_eq_true.mp hh.1 _ h
       rw [← k,clash hq hp] at z
       contradiction
     · exact ih hh.2 h k
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def pack (ls : List Nat) : Nat := ls.foldl (fun acc k => acc ||| (1 <<< k)) 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem in_pack (ls : List Nat) (k : Nat) : bit (pack ls) k → k ∈ ls := by
 have aux (ts : List Nat) (a : Nat) : bit (ts.foldl (fun acc j => acc ||| (1 <<< j)) a) k →
     bit a k ∨ k ∈ ts := by
   induction ts generalizing a with
   | nil => exact Or.inl
   | cons t ts ih =>
     intro h
     rcases ih _ h with h'|h'
     · unfold bit at h'
       rw [Nat.testBit_or] at h'
       rcases Bool.or_eq_true_iff.mp h' with ha|ht
       · exact Or.inl ha
       · right
         rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at ht
         have eq : t = k := by simpa [eq_comm] using ht
         simp [eq]
     · exact Or.inr (List.mem_cons_of_mem _ h')
 intro h
 rcases aux ls 0 h with h0|ht
 · simp [bit] at h0
 · exact ht
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def covered (dis : Array Nat) (X Y bank : Nat) : Bool :=
 (List.range 330).all fun i => !(X.testBit i) ||
   let r := (dis[i]?.getD 0) &&& Y
   ((bank >>> (512*i)) &&& r == r)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem covered_mem (dis : Array Nat) (X Y : Nat) (ls : List Nat)
 (h : covered dis X Y (pack ls) = true) {p : Pt} (hb : inside X Y p)
 (hd : has dis p.1 p.2 = true) : num p ∈ ls := by
 apply in_pack
 obtain ⟨hx,hy⟩ := hb
 have a := List.all_eq_true.mp h p.1.val (List.mem_range.mpr p.1.isLt)
 dsimp only at a
 unfold bit at hx hy
 simp only [hx,Bool.not_true,Bool.false_or,beq_iff_eq] at a
 have eq := congrArg (fun t : Nat => t.testBit p.2.val) a
 change ((dis[p.1.val]?.getD 0).testBit p.2.val) = true at hd
 simpa [bit,num,Nat.testBit_and,Nat.testBit_shiftRight,hd,hy,Nat.add_comm] using eq
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem classes_size {s : Finset Pt} {dis forb : Array Nat} (hs : Valid dis forb s)
 (cs : List (List Nat)) (hc : cs.all (clique forb) = true)
 (inc : ∀p∈s,num p ∈ cs.flatten) : s.card ≤ cs.length := by
 classical
 induction cs generalizing s with
 | nil =>
   have h : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => List.not_mem_nil (inc p hp))
   simp [h]
 | cons c cs ih =>
   have hh := Bool.and_eq_true_iff.mp (show clique forb c && cs.all (clique forb) = true from hc)
   let a := s.filter (fun p => num p ∈ c)
   let b := s.filter (fun p => num p ∉ c)
   have ha : a.card ≤ 1 := Finset.card_le_one.mpr (by
     intro p hp q hq
     have hp' := Finset.mem_filter.mp hp
     have hq' := Finset.mem_filter.mp hq
     exact clique_only forb dis hs hh.1 hp'.1 hq'.1 hp'.2 hq'.2)
   have hb : b.card ≤ cs.length := by
     apply ih (s:=b)
     · exact ⟨fun p hp => hs.1 p (Finset.mem_filter.mp hp).1,
         fun p hp q hq => hs.2 p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1⟩
     · exact hh.2
     · intro p hp
       have h := Finset.mem_filter.mp hp
       exact (List.mem_append.mp (inc p h.1)).resolve_left h.2
   have hu : s ⊆ a ∪ b := by
     intro p hp
     by_cases t : num p ∈ c
     · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,t⟩)
     · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,t⟩)
   have h1 := Finset.card_le_card hu
   have h2 := Finset.card_union_le a b
   simp only [List.length_cons]; omega
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def leaf (dis forb : Array Nat) (X Y : Nat) (cs : List (List Nat)) : Bool :=
 decide (cs.length ≤ 150) && cs.all (clique forb) && covered dis X Y (pack cs.flatten)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf_valid {dis forb : Array Nat} {X Y : Nat} {cs : List (List Nat)}
 (h : leaf dis forb X Y cs = true) : Cap dis forb X Y := by
 intro s hs hi
 have z := Bool.and_eq_true_iff.mp h
 have z' := Bool.and_eq_true_iff.mp z.1
 exact (classes_size hs cs z'.2 (fun p hp => covered_mem dis X Y cs.flatten z.2 (hi p hp) (hs.1 p hp))).trans
   (of_decide_eq_true z'.1)

def readRow (r : Nat) : List Nat → Nat × List Nat
 | [] => (0,[])
 | u::us =>
   if row u = r then
     let t := readRow r us
     ((1 <<< col u) ||| t.1,t.2)
   else (0,u::us)

theorem readRow_tail (r k : Nat) (us : List Nat) (h : k ∈ (readRow r us).2) : k ∈ us := by
  induction us with
  | nil => exact h
  | cons u us ih =>
    by_cases hr : row u = r
    · simp only [readRow,if_pos hr] at h
      exact List.mem_cons_of_mem _ (ih h)
    · simpa only [readRow,if_neg hr] using h

theorem readRow_hit (r k : Nat) (us : List Nat)
    (h : (readRow r us).1.testBit k = true) : 512*r+k ∈ us := by
  induction us with
  | nil => simp [readRow] at h
  | cons u us ih =>
    by_cases hr : row u = r
    · simp only [readRow,if_pos hr,Nat.testBit_or] at h
      rcases Bool.or_eq_true_iff.mp h with hu | ht
      · rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at hu
        have hc : col u = k := by simpa [eq_comm] using hu
        have e : 512*r+k=u := by dsimp [row,col] at hr hc; omega
        exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (ih ht)
    · simp [readRow,hr] at h

def scanRows (dis : Array Nat) (X Y : Nat) : List Nat → List Nat → Bool
 | [],_ => true
 | r::rs,us =>
   let t := readRow r us
   let mask := (dis[r]?.getD 0) &&& Y
   (!(X.testBit r) || (t.1 &&& mask == mask)) && scanRows dis X Y rs t.2

theorem scanRows_mem (dis : Array Nat) (X Y : Nat) (rs : List Nat) (us : List Nat)
    (h : scanRows dis X Y rs us = true) {p : Pt} (hr : p.1.val ∈ rs)
    (insideP : inside X Y p) (hd : has dis p.1 p.2 = true) : num p ∈ us := by
  induction rs generalizing us with
  | nil => exact False.elim (List.not_mem_nil hr)
  | cons r rs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hr with he | ht
    · subst r
      have hx : X.testBit p.1.val = true := insideP.1
      have hy : Y.testBit p.2.val = true := insideP.2
      have a := hh.1
      simp only [hx,Bool.not_true,Bool.false_or,beq_iff_eq] at a
      have z := congrArg (fun u : Nat => u.testBit p.2.val) a
      change (dis[p.1.val]?.getD 0).testBit p.2.val = true at hd
      apply readRow_hit
      simpa only [Nat.testBit_and,hd,hy,Bool.and_true] using z
    · exact readRow_tail r (num p) us (ih _ hh.2 ht)

def streamLeaf (dis forb : Array Nat) (X Y : Nat) (cs : List (List Nat)) :=
  decide (cs.length ≤ 150) && cs.all (clique forb) &&
    scanRows dis X Y (List.range 330) (cs.flatten.mergeSort (fun u v => decide (u ≤ v)))

theorem stream_valid {dis forb : Array Nat} {X Y : Nat} {cs : List (List Nat)}
    (h : streamLeaf dis forb X Y cs = true) : Cap dis forb X Y := by
  intro s hs insideS
  have both := Bool.and_eq_true_iff.mp h
  have first := Bool.and_eq_true_iff.mp both.1
  apply (classes_size hs cs first.2 ?_).trans (of_decide_eq_true first.1)
  intro p hp
  have a := scanRows_mem dis X Y _ _ both.2 (List.mem_range.mpr p.1.isLt) (insideS p hp) (hs.1 p hp)
  exact (List.mergeSort_perm cs.flatten _).mem_iff.mp a
end PEqualNP.Outside.L_clb_709_aux.Replay
