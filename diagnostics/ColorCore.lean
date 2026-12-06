import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_709_aux.Replay
abbrev I := Fin 330
abbrev Pt := I × I
def num (p : Pt) : Nat := 512*p.1.val+p.2.val
def row (n : Nat) := n / 512
def col (n : Nat) := n % 512
theorem row_num (p : Pt) : row (num p) = p.1.val := by
 have := p.2.isLt
 dsimp [row,num]; omega
theorem col_num (p : Pt) : col (num p) = p.2.val := by
 have := p.2.isLt
 dsimp [col,num]; omega
theorem num_inj : Function.Injective num := by
 intro p q h
 apply Prod.ext
 · exact Fin.ext (by simpa only [row_num] using congrArg row h)
 · exact Fin.ext (by simpa only [col_num] using congrArg col h)
def bit (z k : Nat) : Prop := z.testBit k = true
def inside (X Y : Nat) (p : Pt) : Prop := bit X p.1.val ∧ bit Y p.2.val
def has (a : Array Nat) (i j : Nat) : Bool := (a[i]?.getD 0).testBit j
def Valid (dis forb : Array Nat) (s : Finset Pt) : Prop :=
 (∀ p ∈ s, has dis p.1 p.2 = true) ∧
 (∀ p ∈ s, ∀ q ∈ s, has forb p.1 q.2 = false)
def Cap (dis forb : Array Nat) (X Y : Nat) : Prop :=
 ∀ s : Finset Pt, Valid dis forb s → (∀ p ∈ s, inside X Y p) → s.card ≤ 150
def conflict (forb : Array Nat) (u v : Nat) : Bool :=
 has forb (row u) (col v) || has forb (row v) (col u)
def clique (forb : Array Nat) : List Nat → Bool
 | [] => true
 | u::us => (us.all (conflict forb u)) && clique forb us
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
def pack (ls : List Nat) : Nat := ls.foldl (fun acc k => acc ||| (2^k)) 0
theorem in_pack (ls : List Nat) (k : Nat) : bit (pack ls) k → k ∈ ls := by
 have aux (ts : List Nat) (a : Nat) : bit (ts.foldl (fun acc j => acc ||| (2^j)) a) k →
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
         rw [Nat.testBit_two_pow] at ht
         have eq : t = k := by simpa [eq_comm] using ht
         simp [eq]
     · exact Or.inr (List.mem_cons_of_mem _ h')
 intro h
 rcases aux ls 0 h with h0|ht
 · simp [bit] at h0
 · exact ht
def covered (dis : Array Nat) (X Y bank : Nat) : Bool :=
 (List.range 330).all fun i => !(X.testBit i) ||
   let r := (dis[i]?.getD 0) &&& Y
   ((bank >>> (512*i)) &&& r == r)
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
def leaf (dis forb : Array Nat) (X Y : Nat) (cs : List (List Nat)) : Bool :=
 decide (cs.length ≤ 150) && cs.all (clique forb) && covered dis X Y (pack cs.flatten)
theorem leaf_valid {dis forb : Array Nat} {X Y : Nat} {cs : List (List Nat)}
 (h : leaf dis forb X Y cs = true) : Cap dis forb X Y := by
 intro s hs hi
 have z := Bool.and_eq_true_iff.mp h
 have z' := Bool.and_eq_true_iff.mp z.1
 exact (classes_size hs cs z'.2 (fun p hp => covered_mem dis X Y cs.flatten z.2 (hi p hp) (hs.1 p hp))).trans
   (of_decide_eq_true z'.1)
end PEqualNP.Outside.L_clb_709_aux.Replay
