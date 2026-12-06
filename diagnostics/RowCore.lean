import PEqualNP.Defs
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
def addPoint (a : Array Nat) (u : Nat) := a.setIfInBounds (row u)
  ((a[row u]?.getD 0) ||| (1 <<< col u))
def rowPack (ls : List Nat) : Array Nat := ls.foldl addPoint (Array.replicate 330 0)

theorem addPoint_mem (a : Array Nat) (u : Nat) (p : Pt)
    (h : has (addPoint a u) p.1 p.2 = true) :
    has a p.1 p.2 = true ∨ num p = u := by
  by_cases ok : row u < a.size
  · by_cases hr : row u = p.1.val
    · have read : ((addPoint a u)[p.1.val]?.getD 0) =
          ((a[p.1.val]?.getD 0) ||| (1 <<< col u)) := by
        rw [← hr]
        simp [addPoint,Array.setIfInBounds,ok]
      unfold has at h
      rw [read,Nat.testBit_or] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact Or.inl h
      · right
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at h
        have hc : col u = p.2.val := by simpa [eq_comm] using h
        unfold num
        rw [← hr,← hc]
        exact Nat.div_add_mod u 512
    · left
      simpa [has,addPoint,Array.setIfInBounds,ok,hr,Ne.symm hr] using h
  · left
    simpa [addPoint,Array.setIfInBounds,ok] using h

theorem rowPack_mem (ls : List Nat) (p : Pt) (h : has (rowPack ls) p.1 p.2 = true) :
    num p ∈ ls := by
  have aux (ts : List Nat) (a : Array Nat)
      (hh : has (ts.foldl addPoint a) p.1 p.2 = true) :
      has a p.1 p.2 = true ∨ num p ∈ ts := by
    induction ts generalizing a with
    | nil => exact Or.inl hh
    | cons u us ih =>
      rcases ih (addPoint a u) hh with ht | hm
      · rcases addPoint_mem a u p ht with h' | he
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons.mpr (Or.inl he))
      · exact Or.inr (List.mem_cons_of_mem _ hm)
  rcases aux ls (Array.replicate 330 0) h with h0 | hm
  · simp [has,p.1.isLt] at h0
  · exact hm

def covered (dis : Array Nat) (X Y : Nat) (bank : Array Nat) : Bool :=
 (List.range 330).all fun i => !(X.testBit i) ||
   let r := (dis[i]?.getD 0) &&& Y
   ((bank[i]?.getD 0) &&& r == r)

theorem covered_mem (dis : Array Nat) (X Y : Nat) (ls : List Nat)
 (h : covered dis X Y (rowPack ls) = true) {p : Pt} (hb : inside X Y p)
 (hd : has dis p.1 p.2 = true) : num p ∈ ls := by
 apply rowPack_mem
 obtain ⟨hx,hy⟩ := hb
 have a := List.all_eq_true.mp h p.1.val (List.mem_range.mpr p.1.isLt)
 dsimp only at a
 unfold bit at hx hy
 simp only [hx,Bool.not_true,Bool.false_or,beq_iff_eq] at a
 have eq := congrArg (fun t : Nat => t.testBit p.2.val) a
 change ((dis[p.1.val]?.getD 0).testBit p.2.val) = true at hd
 simpa [has,Nat.testBit_and,hd,hy] using eq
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
 decide (cs.length ≤ 150) && cs.all (clique forb) && covered dis X Y (rowPack cs.flatten)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf_valid {dis forb : Array Nat} {X Y : Nat} {cs : List (List Nat)}
 (h : leaf dis forb X Y cs = true) : Cap dis forb X Y := by
 intro s hs hi
 have z := Bool.and_eq_true_iff.mp h
 have z' := Bool.and_eq_true_iff.mp z.1
 exact (classes_size hs cs z'.2 (fun p hp => covered_mem dis X Y cs.flatten z.2 (hi p hp) (hs.1 p hp))).trans
   (of_decide_eq_true z'.1)

end PEqualNP.Outside.L_clb_709_aux.Replay
