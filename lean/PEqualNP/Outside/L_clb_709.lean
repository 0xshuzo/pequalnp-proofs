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
abbrev MaskTable := Nat → Nat
def has (a : MaskTable) (i j : Nat) : Bool := (a i).testBit j
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Valid (dis forb : MaskTable) (s : Finset Pt) : Prop :=
 (∀ p ∈ s, has dis p.1 p.2 = true) ∧
 (∀ p ∈ s, ∀ q ∈ s, has forb p.1 q.2 = false)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Cap (dis forb : MaskTable) (X Y : Nat) : Prop :=
 ∀ s : Finset Pt, Valid dis forb s → (∀ p ∈ s, inside X Y p) → s.card ≤ 150
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def conflict (forb : MaskTable) (u v : Nat) : Bool :=
 has forb (row u) (col v) || has forb (row v) (col u)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def clique (forb : MaskTable) : List Nat → Bool
 | [] => true
 | u::us => (us.all (conflict forb u)) && clique forb us
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem clique_only (forb dis : MaskTable) {s : Finset Pt} (hs : Valid dis forb s)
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
def covered (dis : MaskTable) (X Y bank : Nat) : Bool :=
 (List.range 330).all fun i => !(X.testBit i) ||
   let r := (dis i) &&& Y
   ((bank >>> (512*i)) &&& r == r)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem covered_mem (dis : MaskTable) (X Y : Nat) (ls : List Nat)
 (h : covered dis X Y (pack ls) = true) {p : Pt} (hb : inside X Y p)
 (hd : has dis p.1 p.2 = true) : num p ∈ ls := by
 apply in_pack
 obtain ⟨hx,hy⟩ := hb
 have a := List.all_eq_true.mp h p.1.val (List.mem_range.mpr p.1.isLt)
 dsimp only at a
 unfold bit at hx hy
 simp only [hx,Bool.not_true,Bool.false_or,beq_iff_eq] at a
 have eq := congrArg (fun t : Nat => t.testBit p.2.val) a
 change ((dis p.1.val).testBit p.2.val) = true at hd
 simpa [bit,num,Nat.testBit_and,Nat.testBit_shiftRight,hd,hy,Nat.add_comm] using eq
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem classes_size {s : Finset Pt} {dis forb : MaskTable} (hs : Valid dis forb s)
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
def leaf (dis forb : MaskTable) (X Y : Nat) (cs : List (List Nat)) : Bool :=
 decide (cs.length ≤ 150) && cs.all (clique forb) && covered dis X Y (pack cs.flatten)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf_valid {dis forb : MaskTable} {X Y : Nat} {cs : List (List Nat)}
 (h : leaf dis forb X Y cs = true) : Cap dis forb X Y := by
 intro s hs hi
 have z := Bool.and_eq_true_iff.mp h
 have z' := Bool.and_eq_true_iff.mp z.1
 exact (classes_size hs cs z'.2 (fun p hp => covered_mem dis X Y cs.flatten z.2 (hi p hp) (hs.1 p hp))).trans
   (of_decide_eq_true z'.1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def tableMap (m : Array (Array Nat)) (s : Nat) (i : I) : I :=
 ⟨(((m[s]?.getD #[])[i.val]?.getD i.val) % 330), Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def runMap (m : Array (Array Nat)) (ls : List Nat) (i : I) : I :=
 ls.foldl (fun j k => tableMap m k j) i
def Law (dis forb : MaskTable) (f : I→I) : Prop :=
 Function.Injective f ∧ (∀ i j, has dis (f i) (f j) = has dis i j) ∧ (∀ i j, has forb (f i) (f j) = has forb i j)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem runLaw {dis forb : MaskTable} {m : Array (Array Nat)}
 (h : ∀ k, k < m.size → Law dis forb (tableMap m k))
 (l : List Nat) (hl : ∀ k ∈ l, k < m.size) : Law dis forb (runMap m l) := by
 induction l with
 | nil => exact ⟨fun _ _ e => e,fun _ _ => rfl,fun _ _ => rfl⟩
 | cons a l ih =>
   have ha := h a (hl a (by simp))
   have hb := ih (fun k hk => hl k (by simp [hk]))
   exact ⟨fun _ _ e => ha.1 (hb.1 e),
     fun i j => (hb.2.1 _ _).trans (ha.2.1 i j),
     fun i j => (hb.2.2 _ _).trans (ha.2.2 i j)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def ren (f : I→I) (p : Pt) : Pt := (f p.1,f p.2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem ren_inj {f : I→I} (h : Function.Injective f) : Function.Injective (ren f) := by
 intro p q e
 exact Prod.ext (h (congrArg Prod.fst e)) (h (congrArg Prod.snd e))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem image_valid {dis forb : MaskTable} {s : Finset Pt} {f : I → I}
 (law : Law dis forb f) (hs : Valid dis forb s) : Valid dis forb (s.image (ren f)) := by
 constructor
 · intro p hp
   obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
   exact (law.2.1 _ _).trans (hs.1 q hq)
 · intro p hp q hq
   obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
   obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
   exact (law.2.2 _ _).trans (hs.2 a ha b hb)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def side (s : Bool) (p : Pt) : I := if s then p.2 else p.1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def WBox (X Y : Nat) (f : I → I) := ∀ i : I,
 (bit X i → bit X (f i)) ∧ (bit Y i → bit Y (f i))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def perms (paths : Array (List Nat)) (i : I) : List Nat := paths[i.val]?.getD []
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def routes (m : Array (Array Nat)) (paths : Array (List Nat)) (X Y G : Nat) (r : I) :=
 ∀ i : I, bit G i →
 (∀k∈perms paths i, k < m.size) ∧
 runMap m (perms paths i) i = r ∧ WBox X Y (runMap m (perms paths i))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem WBox.run {m : Array (Array Nat)} {X Y : Nat}
 (p : List Nat) (ok : ∀k∈p,WBox X Y (tableMap m k)) : WBox X Y (runMap m p) := by
 induction p with
 | nil => exact fun _ => ⟨id,id⟩
 | cons a as ih =>
   have ha := ok a (by simp)
   have hs := ih (fun k hk => ok k (by simp [hk]))
   exact fun i => ⟨fun h => (hs _).1 ((ha i).1 h),fun h => (hs _).2 ((ha i).2 h)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem routes_compiled {m : Array (Array Nat)} {ps : Array (List Nat)}
 {X Y G : Nat} {r : I} (gens : List Nat)
 (hs : ∀k∈gens,k<m.size ∧ WBox X Y (tableMap m k))
 (hr : ∀i:I, bit G i → (∀k∈perms ps i,k ∈ gens) ∧ runMap m (perms ps i) i = r) :
 routes m ps X Y G r := by
 intro i hi
 obtain ⟨hg,eq⟩ := hr i hi
 exact ⟨fun k hk => (hs k (hg k hk)).1,eq,WBox.run _ (fun k hk => (hs k (hg k hk)).2)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def incOK (right : Bool) (forb : MaskTable) (r : I) (X Y A B : Nat) :=
 if right then ∀ j:I, (bit X j → has forb j r = false → bit A j) ∧ (bit Y j → bit B j)
 else ∀ j:I, (bit X j → bit A j) ∧ (bit Y j → has forb r j = false → bit B j)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def excOK (right : Bool) (G X Y A B : Nat) :=
 if right then ∀ j:I, (bit X j → bit A j) ∧ (bit Y j → ¬ bit G j → bit B j)
 else ∀ j:I, (bit X j → ¬ bit G j → bit A j) ∧ (bit Y j → bit B j)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem splitCap {dis forb : MaskTable} {m : Array (Array Nat)}
 (h : ∀ k, k < m.size → Law dis forb (tableMap m k))
 (right : Bool) (r : I) (paths : Array (List Nat)) (G X Y A B C D : Nat)
 (pathsOK : routes m paths X Y G r)
 (inc : incOK right forb r X Y A B) (exc : excOK right G X Y C D)
 (yes : Cap dis forb A B) (no : Cap dis forb C D) : Cap dis forb X Y := by
 classical
 intro s hs inS
 by_cases hit : ∃ p ∈ s, bit G (side right p)
 · obtain ⟨p,hp,hpG⟩ := hit
   obtain ⟨hl,hr,stable⟩ := pathsOK _ hpG
   let f := runMap m (perms paths (side right p))
   have law : Law dis forb f := runLaw h _ hl
   have ht := image_valid law hs
   have bd := yes (s.image (ren f)) ht (by
     intro a ha
     obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
     have hq' := inS q hq
     have h1 := (stable q.1).1 hq'.1
     have h2 := (stable q.2).2 hq'.2
     have hp' := Finset.mem_image_of_mem (ren f) hp
     have hq'' := Finset.mem_image_of_mem (ren f) hq
     cases right with
     | false =>
       have eq : f p.1 = r := hr
       have z : has forb (f p.1) (f q.2) = false := ht.2 _ hp' _ hq''
       rw [eq] at z
       exact ⟨(inc _).1 h1,(inc _).2 h2 z⟩
     | true =>
       have eq : f p.2 = r := hr
       have z : has forb (f q.1) (f p.2) = false := ht.2 _ hq'' _ hp'
       rw [eq] at z
       exact ⟨(inc _).1 h1 z,(inc _).2 h2⟩)
   rwa [Finset.card_image_of_injective _ (ren_inj law.1)] at bd
 · apply no s hs
   intro p hp
   obtain ⟨h1,h2⟩ := inS p hp
   have ng : ¬ bit G (side right p) := fun t => hit ⟨p,hp,t⟩
   cases right with
   | false => exact ⟨(exc _).1 h1 ng,(exc _).2 h2⟩
   | true => exact ⟨(exc _).1 h1,(exc _).2 h2 ng⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem direct_root (wr : I → Finset (Fin 11)) (tag : Finset (Fin 11) → I)
    (hcard : ∀ i, (wr i).card = 4) (inj : Function.Injective wr)
    (htag : ∀ w, w.card = 4 → wr (tag w) = w)
    (dis forb : MaskTable)
    (hd : ∀i j : I, has dis i j = decide ((wr i ∩ wr j).card = 0))
    (hf : ∀i j : I, has forb i j = decide ((wr i ∩ wr j).card = 1))
    (r c : I) (anchor : has dis r c = true) (x y : Nat)
    (hrow : ∀ i : I, has forb i c = false → bit x i)
    (hcol : ∀ j : I, has forb r j = false → bit y j)
    (root : Cap dis forb x y) (s : Finset Pt) (hs : Valid dis forb s) : s.card ≤ 150 := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨p,hp⟩ := hne
    have disjoint (i j : I) (h : has dis i j = true) : Disjoint (wr i) (wr j) := by
      rw [hd] at h
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (of_decide_eq_true h))
    obtain ⟨e,hr,hc⟩ := PEqualNP.Outside.L_clb_709_aux.GroundAnchor.transport
      (wr p.1) (wr p.2) (wr r) (wr c) (hcard _) (hcard _) (hcard _) (hcard _)
      (disjoint _ _ (hs.1 p hp)) (disjoint _ _ anchor)
    let f := fun i : I => tag ((wr i).map e.toEmbedding)
    have wf (i : I) : wr (f i) = (wr i).map e.toEmbedding := by
      apply htag
      rw [Finset.card_map,hcard]
    have ce (i j : I) : (wr (f i) ∩ wr (f j)).card = (wr i ∩ wr j).card := by
      rw [wf,wf,← Finset.map_inter,Finset.card_map]
    have law : Law dis forb f := by
      refine ⟨?_,?_,?_⟩
      · intro i j h
        apply inj
        have e' := congrArg wr h
        rw [wf,wf] at e'
        exact Finset.map_injective _ e'
      · intro i j
        rw [hd,hd,ce]
      · intro i j
        rw [hf,hf,ce]
    let t := s.image (ren f)
    have good : Valid dis forb t := image_valid law hs
    have insideAnchor : (r,c) ∈ t := by
      have h := Finset.mem_image_of_mem (ren f) hp
      change (f p.1,f p.2) ∈ t at h
      rwa [inj ((wf _).trans hr),inj ((wf _).trans hc)] at h
    have hsize := root t good (fun q hq => ⟨hrow _ (good.2 q hq _ insideAnchor),
      hcol _ (good.2 _ insideAnchor q hq)⟩)
    simpa only [t,Finset.card_image_of_injective _ (ren_inj law.1)] using hsize
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def disPage0 : Array Nat := #[(fromWords [0,3494794410351132704,13651540665434112,4503599627601424,9660221442855273224,963]),(fromWords [0,2900318709782413328,11329369960087552,2251799813899528,4974226013119578756,931]),(fromWords [0,2603080859498053640,10168284607414272,1125899907048580,2631228298251731522,915]),(fromWords [0,2454461934355873796,9587741931077632,562949953623106,1459729440817807905,907]),(fromWords [0,2380152471784783874,9297470592909312,9223653511831686177,873980012100846096,903]),(fromWords [0,1730508191176851457,9230131834476560384,4611826755915924224,14051371764668694912,866]),(fromWords [9223372036854775808,1441714847891849216,4617317717051965440,2305913377958044288,11709429580967444800,850]),(fromWords [4611686018427387904,1297318176249348096,2310910658339667968,1152956688979104320,10538458489116819744,842])]
def disPage1 : Array Nat := #[(fromWords [2305843009213693952,1225119840428097536,1157707128983519232,576478344489634336,9952972943191507216,838]),(fromWords [1152921504606846976,864761499346796544,579838726910246912,288239172244889984,7025624378402439360,818]),(fromWords [576460752303423488,720611125825110016,291045263361966080,144119586122518848,5854684072877506720,810]),(fromWords [288230376151711744,648535939064266752,146648531587825664,72059793061333280,5269213920115040400,806]),(fromWords [144115188075855872,432354360589025280,73746478258978816,36029896530735296,3512808959385800800,794]),(fromWords [72057594037927936,360292368370368512,37436189082910720,18014948265437344,2927340455890782288,790]),(fromWords [36028797018963968,216174981204148224,18858832029810688,9007474132785248,1756404273534469168,782]),(fromWords [18014398509481984,55169095468843008,9223587541133950976,4611686155866456088,13841954312496349196,737])]
def disPage2 : Array Nat := #[(fromWords [9007199254740992,45598946243903488,4611864139311153152,2305843077933277204,11534915026037243914,721]),(fromWords [4503599627370496,40813871631433728,2306002438399754240,1152921538966687762,10381395382807691273,713]),(fromWords [2251799813685248,38421334325198848,1153071587944054784,9799832806338168849,9804635561192914952,709]),(fromWords [1125899906842624,27091966510497792,576566580297605120,288230384741736460,6920915617956528134,689]),(fromWords [562949953421312,22553182509989888,288318474520891392,144115192370909194,5767426761052667909,681]),(fromWords [281474976710656,20283790509735936,144194421632534528,9295429633040271369,5190682332600737796,677]),(fromWords [140737488355328,13519594975395840,72110404955800576,36028798092783622,3460454544803106819,665]),(fromWords [70368744177664,11263397115068416,36072794663944704,9241386435901204485,2883711765618624514,661])]
def disPage3 : Array Nat := #[(fromWords [35184372088832,6757598464376832,18040795378483456,9232379236378023939,1730227031883383809,653]),(fromWords [17592186044416,1759218604474368,14411525679533260928,7205759403927068672,16141121026951774208,624]),(fromWords [8796093022208,1442559255658496,11817451057217273920,5908722711177252864,14988159935631212544,616]),(fromWords [4398046511104,1284229581250560,10520413746059280416,5260204364802344960,14411679389970931712,612]),(fromWords [2199023255552,853221023158272,6989589954573631504,3494793310856327168,12682243250548248576,600]),(fromWords [1099511627776,708085488289792,5800639086012137480,2900318160035031040,12105764354155415552,596]),(fromWords [549755813888,424411488322560,3476780570187399172,1738389456169244672,10952807386003473408,588]),(fromWords [274877906944,114349209289216,936749169169661954,468374361248657408,8070464855963914240,568])]
def disPage4 : Array Nat := #[(fromWords [137438953472,92358976733440,756605098175496193,378302368700196864,7494001352733927424,564]),(fromWords [68719476736,9223427012436164736,450360177485414400,225179981369071616,6341075170907677696,556]),(fromWords [34359738368,4611701411590176832,126100849695916032,63050394783463424,4035227205301705728,540]),(fromWords [17179869184,1683660734464,9223372043431575552,6896274368366360,511299297099644928,480]),(fromWords [8589934592,1391586181120,4611686023863271424,5699936997869204,474074231290986496,464]),(fromWords [4294967296,1245548904448,2305843014079119360,5101768312620626,455461698386657280,456]),(fromWords [2147483648,1172530266112,1152921509187043328,4802683969996337,446155431934492672,452]),(fromWords [1073741824,826783301632,576460755533045760,3386504403486092,399703264511164416,432])]
def disPage5 : Array Nat := #[(fromWords [536870912,688269557760,288230378840264704,2819152108586314,381121517932527616,424]),(fromWords [268435456,619012685824,144115190493874176,2535475961136425,371830644643209216,420]),(fromWords [134217728,412585558016,72057595649590272,1689950445634758,343963522333413376,408]),(fromWords [67108864,343731732480,36028798361666048,1407925176239269,334674298311542784,404]),(fromWords [33554432,206225604608,18014399315050752,844700076475491,316096674901525504,396]),(fromWords [16777216,53687123968,14411518807795302528,219902459773824,252421482398646272,368]),(fromWords [8388608,44023431168,11817445422392148032,180319974064960,234367501403308032,360]),(fromWords [4194304,39191584768,10520408729690570784,160528731210528,225340510905638912,356])]
def disPage6 : Array Nat := #[(fromWords [2097152,26038243328,6989586621780721680,106652644672192,198265036970790912,344]),(fromWords [1048576,21609056256,5800636320137609224,88510694425248,189239695740569600,340]),(fromWords [524288,12952011776,3476778912380616708,53051440235104,171189837913850880,332]),(fromWords [262144,3489661440,936748722506694658,14293653258688,126115083687350272,312]),(fromWords [131072,2818572544,756604737409253377,11544873140640,117105135619975168,308]),(fromWords [65536,9223372038532497536,450359962743603200,6871948198240,99086064118948864,300]),(fromWords [32768,4611686018897150016,126100789568208896,1924145610976,63052319163423744,284]),(fromWords [16384,52461568,14411518807585792128,214882582556,8101201703632896,240])]
def disPage7 : Array Nat := #[(fromWords [8192,43008000,11817445422220349504,176160768026,7498669329367040,232]),(fromWords [4096,38281216,10520408729537628192,156799860761,7197403142234112,228]),(fromWords [2048,25432064,6989586621679109136,104169734166,6299102138994688,216]),(fromWords [1024,21104640,5800636320053281288,86444605461,5999485219309568,212]),(fromWords [512,12649472,3476778912330072324,51812237331,5401076013663232,204]),(fromWords [256,3408384,936748722493076482,13960740878,3954943339843584,184]),(fromWords [128,2752768,756604737398254081,11275337741,3670719583004672,180]),(fromWords [64,9223372036856414336,450359962737056000,6711410699,3103096703050752,172])]
def disPage8 : Array Nat := #[(fromWords [32,4611686018427846720,126100789566375680,1879310343,1972248989670400,156]),(fromWords [16,53760,17077649786988921042,220200960,260584256753664,120]),(fromWords [8,43264,15744584297287254185,177209344,240243291564032,116]),(fromWords [4,9223372036854801536,13132496513412366436,105381888,200385994908672,108]),(fromWords [2,4611686018427395136,8196551321814302748,29622272,125069448125440,92]),(fromWords [1,13835058055282164672,1134907106097364995,3932160,17317308201984,60]),(fromWords [18014415689351168,49,15978109551640576,4618582292795752448,14346357350477071244,3]),(fromWords [9232379244699451392,40,14814825108537344,2311542946211561472,12003289275593392970,3])]
def disPage9 : Array Nat := #[(fromWords [4616189622349725696,36,14233182886985728,1158023272919465984,10831755238151553833,3]),(fromWords [2308094811174862848,34,13942361776209920,9804635473128194048,10245988219430634264,3]),(fromWords [1154047405587431424,24,12490730199064576,291616880555196416,7317232290663236294,3]),(fromWords [577023702793715712,20,11910050079576064,146934340184440832,6145729039546974885,3]),(fromWords [288511851396857856,18,11619710019831808,9297965106853838848,5559977413988844180,3]),(fromWords [144255925698428928,12,10748861644538880,37718747464597504,3802728034872590947,3]),(fromWords [72127962849214464,10,10458573125976576,9242794360540495872,3216978058581901906,3]),(fromWords [36063981424607232,6,9878021859442944,9233223936185991168,2045478930634244657,3])]
def disPage10 : Array Nat := #[(fromWords [10376311133664444416,1,7888171505287296,7205979306252566528,16393322545954161088,2]),(fromWords [5188155566832222208,1,7323984563535936,5908903031084154880,15222347060419232160,2]),(fromWords [2594077783416111104,1,7041891092660256,5260364893499949056,14636859317651767696,2]),(fromWords [13979175442383372288,0,6195782483968016,3494899963484176384,12880401586907513184,2]),(fromWords [11601273739619074048,0,5913740554272776,2900406670721024000,12294915493407490384,2]),(fromWords [6953558374416384000,0,5349682465472516,1738442507605245952,11123944131041165616,2]),(fromWords [1873497719864295424,0,3941096364179458,468388654899789824,8196565615465464032,2]),(fromWords [1513209612235571200,0,3659535485501441,378313913572261888,7611094915128230096,2])]
def disPage11 : Array Nat := #[(fromWords [900719994193641472,9223372036854775808,3096439498735616,225186853316722688,6440154339087483056,2]),(fromWords [252201613492518912,4611686018427387904,1970384968351744,63052318928797696,4098277585052500080,2]),(fromWords [28165089857126400,0,253162552500352,7205759618675376128,16149002266169311246,1]),(fromWords [23089744183304192,0,234333415837760,5908722887270858752,14995478229190443021,1]),(fromWords [20552071346393088,0,224918847506464,14483576558423375872,14418716210701008908,1]),(fromWords [13653735393724416,0,196846941209616,3494793415009239040,12688435652790845451,1]),(fromWords [11330467324232704,0,187483912487432,12123690283325980672,12111675283568853002,1]),(fromWords [6791133568958976,0,168783624847620,10961761544832024576,10958155369758588937,1])]
def disPage12 : Array Nat := #[(fromWords [1829862226526464,0,123591978923010,468374375207272448,8074405475573039111,1]),(fromWords [1477881066684544,0,114709986552321,9601674416829235200,7497660499513835526,1]),(fromWords [879678021697600,9223372036854775808,96971771615488,9448552024934711296,6344171372029149189,1]),(fromWords [246324964360224,4611686018427387904,61632780699392,9286422433517273088,4037197515106287619,1]),(fromWords [28862180229136,0,8143257993426,8538824893714661376,17294083153358487552]),(fromWords [23227183136776,0,7507602833577,7872292148820836352,16717602060089950208]),(fromWords [13812614823940,9223372036854775808,6262062317668,6566248256811565056,15564640698186596352]),(fromWords [3882650435586,4611686018427387904,3908420239388,4098275660936773632,13258722372426399744])]
def disPage13 : Array Nat := #[(fromWords [515396075521,13835058055282163712,541165879299,567453553052614656,8646928601859489792]),(fromWords [26860339200,0,7726112896,8101416556036096,548533156957913088]),(fromWords [22020104192,0,7151456320,7498845462200320,529916226076409856]),(fromWords [19599986688,0,6864128032,7197559915282432,520607760635658240]),(fromWords [13021218816,0,6007391248,6299206285262848,492687861871542272]),(fromWords [10805576704,0,5721637384,5999571641565184,483381045698232320]),(fromWords [6476530176,0,5150916868,5401127805779968,464768237985333248]),(fromWords [1745092864,0,3771741186,3954957285851136,418286109043195904])]
def disPage14 : Array Nat := #[(fromWords [1409417344,0,3500681729,3670730844667904,408994686032674816]),(fromWords [838926400,9223372036854775808,2959350016,3103103402901504,390412664645353472]),(fromWords [234913824,4611686018427387904,1880884992,1972250861633536,353253019917221888]),(fromWords [27525136,0,248512722,260584475983872,270476561898012672]),(fromWords [22151176,0,229114025,240243467878400,261449021678157824]),(fromWords [13172740,9223372036854775808,191103076,200386099544064,243394765872168960]),(fromWords [3702786,4611686018427387904,119275548,125069477281792,207290652306702336]),(fromWords [491521,13835058055282163712,16515075,17317312069632,135125306129252352])]
def disPage15 : Array Nat := #[(fromWords [26896,0,242898,254697013248,8704833557102592]),(fromWords [21640,0,223913,234789797888,8403017615278080]),(fromWords [12868,9223372036854775808,186724,195794829312,7800210365349888]),(fromWords [3618,4611686018427387904,116508,122167754752,6598993912004608]),(fromWords [481,13835058055282163712,16131,16915365888,4239441958797312]),(fromWords [31,13835058055282163712,255,268173312,281200098803712]),(fromWords [18014415689351168,4090396045219987505,0,4618582292795752448,259602776972]),(fromWords [9232379244699451392,3792595227785560104,0,2311542946211561472,250874168138])]
def disPage16 : Array Nat := #[(fromWords [4616189622349725696,3643694819068346404,0,1158023272919465984,246509863721]),(fromWords [2308094811174862848,3569244614709739554,0,9804635473128194048,244327711512]),(fromWords [1154047405587431424,3197626930960531480,0,291616880555196416,233417245382]),(fromWords [577023702793715712,3048972820371472404,0,146934340184440832,229053055653]),(fromWords [288511851396857856,2974645765076942866,0,9297965106853838848,226870960788]),(fromWords [144255925698428928,2751708581001953292,0,37718747464597504,220324696675]),(fromWords [72127962849214464,2677394720250003466,0,9242794360540495872,218142607954]),(fromWords [36063981424607232,2528773596017393670,0,9233223936185991168,213778433585])]
def disPage17 : Array Nat := #[(fromWords [10376311133664444416,2019371905353547777,0,7205979306252566528,198508839360]),(fromWords [5188155566832222208,1874940048265199617,0,5908903031084154880,194146615712]),(fromWords [2594077783416111104,1802724119721025537,0,5260364893499949056,191965503888]),(fromWords [13979175442383372288,1586120315895812096,0,3494899963484176384,185422188896]),(fromWords [11601273739619074048,1513917581893830656,0,2900406670721024000,183241083216]),(fromWords [6953558374416384000,1369518711160964096,0,1738442507605245952,178878874928]),(fromWords [1873497719864295424,1008920669229941248,0,468388654899789824,167973540064]),(fromWords [1513209612235571200,936841084288368896,0,378313913572261888,165792491728])]
def disPage18 : Array Nat := #[(fromWords [900719994193641472,792688511676317824,0,225186853316722688,161430398128]),(fromWords [252201613492518912,504418551898046528,0,63052318928797696,152706227312]),(fromWords [28165089857126400,64809613440090112,0,7205759618675376128,128879198222]),(fromWords [23089744183304192,59989354454466560,0,5908722887270858752,124581986317]),(fromWords [20552071346393088,57579224961654784,0,14483576558423375872,122433380364]),(fromWords [13653735393724416,50392816949661696,0,3494793415009239040,115987582987]),(fromWords [11330467324232704,47995881596782592,0,12123690283325980672,113838983178]),(fromWords [6791133568958976,43208607960990720,0,10961761544832024576,109541786633])]
def disPage19 : Array Nat := #[(fromWords [1829862226526464,31639546604290560,0,468374375207272448,98798981127]),(fromWords [1477881066684544,29365756557394176,0,9601674416829235200,96650438662]),(fromWords [879678021697600,24824773533565056,0,9448552024934711296,92353356805]),(fromWords [246324964360224,15777991859044416,0,9286422433517273088,83759209475]),(fromWords [28862180229136,2084674046317056,0,8538824893714661376,64425480192]),(fromWords [23227183136776,1921946325395712,0,7872292148820836352,62277920768]),(fromWords [13812614823940,1603087953323136,0,6566248256811565056,57982804992]),(fromWords [3882650435586,1000555581283392,0,4098275660936773632,49392589824])]
def disPage20 : Array Nat := #[(fromWords [515396075521,138538465100736,0,567453553052614656,32212319232]),(fromWords [26860339200,1977884901376,0,8101416556036096,2043445248]),(fromWords [22020104192,1830772817920,0,7498845462200320,1974091776]),(fromWords [19599986688,1757216776192,0,7197559915282432,1939415040]),(fromWords [13021218816,1537892159488,0,6299206285262848,1835405312]),(fromWords [10805576704,1464739170304,0,5999571641565184,1800734720]),(fromWords [6476530176,1318634718208,0,5401127805779968,1731396608]),(fromWords [1745092864,965565743616,0,3954957285851136,1558237184])]
def disPage21 : Array Nat := #[(fromWords [1409417344,896174522624,0,3670730844667904,1523623936]),(fromWords [838926400,757593604224,0,3103103402901504,1454400512]),(fromWords [234913824,481506558016,0,1972250861633536,1315970048]),(fromWords [27525136,63619256832,0,260584475983872,1007603712]),(fromWords [22151176,58653190400,0,240243467878400,973973504]),(fromWords [13172740,48922387584,0,200386099544064,906716160]),(fromWords [3702786,30534540352,0,125069477281792,772217856]),(fromWords [491521,4227859392,0,17317312069632,503380992])]
def disPage22 : Array Nat := #[(fromWords [26896,62181888,0,254697013248,32428032]),(fromWords [21640,57321728,0,234789797888,31303680]),(fromWords [12868,47801472,0,195794829312,29058048]),(fromWords [3618,29826112,0,122167754752,24583168]),(fromWords [481,4129728,0,16915365888,15793152]),(fromWords [31,65472,0,268173312,1047552]),(fromWords [10404458658179072000,57,0,7213860820348829696,974]),(fromWords [5211236536934211584,53,0,5916221556572291072,941])]
def disPage23 : Array Nat := #[(fromWords [2614625476311781376,51,0,14490773961538797568,924]),(fromWords [13992826991772960768,44,0,3501092517124767744,875]),(fromWords [11612603118236206080,42,0,12129689768522940416,858]),(fromWords [6960348964705534464,38,0,10967162620825567232,825]),(fromWords [1875327308957745408,28,0,472329318532382720,743]),(fromWords [1514687357272588416,26,0,9605345136398565376,726]),(fromWords [901599604334723136,22,0,9451655121626202112,693]),(fromWords [252447904332021792,14,0,9288394682499596288,627])]
def disPage24 : Array Nat := #[(fromWords [15708584362476044304,1,0,8539085477970444288,480]),(fromWords [13042447748070244360,1,0,7872532392111505408,464]),(fromWords [7818262765743177732,1,0,6566448642805727232,432]),(fromWords [16393106526282743810,0,0,4098400730384433152,368]),(fromWords [2269814727591297025,0,0,567470870360752128,240]),(fromWords [33383646920468752,0,0,8538825148191473664,15]),(fromWords [30774368388797576,0,0,17095664420288200704,14]),(fromWords [25663219867595332,0,0,15789620489355788288,13])]
def disPage25 : Array Nat := #[(fromWords [16012771950857762,0,0,13321647819929681920,11]),(fromWords [2217130837672417,0,0,9790825606818824192,7]),(fromWords [35150012350495,0,0,9214364837868208128]),(fromWords [31837153552,0,0,8705088254115840]),(fromWords [29348746376,0,0,8403252405075968]),(fromWords [24474366532,0,0,7800406160179200]),(fromWords [15270972962,0,0,6599116079759360]),(fromWords [2114421217,0,0,4239458874163200])]
def disPage26 : Array Nat := #[(fromWords [33521695,0,0,281200366977024]),(fromWords [32767,0,0,274877644800]),(fromWords [18014415689351168,4090396045219987505,9239350146406416384,247576]),(fromWords [9232379244699451392,3792595227785560104,4626500843535925248,239252]),(fromWords [4616189622349725696,3643694819068346404,2320076192100679680,235090]),(fromWords [2308094811174862848,3569244614709739554,1166863866383056896,233009]),(fromWords [1154047405587431424,3197626930960531480,588951482502488064,222604]),(fromWords [577023702793715712,3048972820371472404,300140426231287808,218442])]
def disPage27 : Array Nat := #[(fromWords [288511851396857856,2974645765076942866,155734898095687680,216361]),(fromWords [144255925698428928,2751708581001953292,82806455682466816,210118]),(fromWords [72127962849214464,2677394720250003466,46487370144940544,208037]),(fromWords [36063981424607232,2528773596017393670,27892420368924928,203875]),(fromWords [10376311133664444416,2019371905353547777,14419406979090874496,189312]),(fromWords [5188155566832222208,1874940048265199617,11824769406783717440,185152]),(fromWords [2594077783416111104,1802724119721025537,10527450620630138912,183072]),(fromWords [13979175442383372288,1586120315895812096,6995782404162977808,176832])]
def disPage28 : Array Nat := #[(fromWords [11601273739619074048,1513917581893830656,5806550060607471624,174752]),(fromWords [6953558374416384000,1369518711160964096,3482128594795495428,170592]),(fromWords [1873497719864295424,1008920669229941248,940689818857242626,160192]),(fromWords [1513209612235571200,936841084288368896,760264272883744769,158112]),(fromWords [900719994193641472,10016060548531093632,453456402235785216,153952]),(fromWords [252201613492518912,5116104570325434432,128071174534725632,145632]),(fromWords [28165089857126400,64809613440090112,14411771970138087552,122908]),(fromWords [23089744183304192,59989354454466560,11817679755636019264,118810])]
def disPage29 : Array Nat := #[(fromWords [20552071346393088,57579224961654784,10520633648384985120,116761]),(fromWords [13653735393724416,50392816949661696,6989783468620219408,110614]),(fromWords [11330467324232704,47995881596782592,5800823803965686280,108565]),(fromWords [6791133568958976,43208607960990720,3476947695954870532,104467]),(fromWords [1829862226526464,31639546604290560,936872314471986178,94222]),(fromWords [1477881066684544,29365756557394176,756719447384795649,92173]),(fromWords [879678021697600,9248196810388340864,450456934508665088,88075]),(fromWords [246324964360224,4627464010286432320,126162422347073280,79879])]
def disPage30 : Array Nat := #[(fromWords [28862180229136,2084674046317056,17077657930246914258,61440]),(fromWords [23227183136776,1921946325395712,15744591804890087593,59392]),(fromWords [13812614823940,9224975124808098944,13132502775474684004,55296]),(fromWords [3882650435586,4612686574008671296,8196555230234542108,47104]),(fromWords [515396075521,13835196593747264448,1134907647263244291,30720]),(fromWords [26860339200,1977884901376,14411518815311700096,1948]),(fromWords [22020104192,1830772817920,11817445429371637824,1882]),(fromWords [19599986688,1757216776192,10520408736401606688,1849])]
def disPage31 : Array Nat := #[(fromWords [13021218816,1537892159488,6989586627686401040,1750]),(fromWords [10805576704,1464739170304,5800636325774836232,1717]),(fromWords [6476530176,1318634718208,3476778917480939780,1651]),(fromWords [1745092864,965565743616,936748726264804354,1486]),(fromWords [1409417344,896174522624,756604740898925057,1453]),(fromWords [838926400,9223372794448380032,450359965696399616,1387]),(fromWords [234913824,4611686499933945920,126100791447258880,1255]),(fromWords [27525136,63619256832,17077649787237433554,960])]
def disPage32 : Array Nat := #[(fromWords [22151176,58653190400,15744584297516368041,928]),(fromWords [13172740,9223372085777163392,13132496513603469412,864]),(fromWords [3702786,4611686048961928256,8196551321933578268,736]),(fromWords [491521,13835058059510023104,1134907106113880067,480]),(fromWords [26896,62181888,17077649786989163730,30]),(fromWords [21640,57321728,15744584297287477929,29]),(fromWords [12868,9223372036902577280,13132496513412553060,27]),(fromWords [3618,4611686018457214016,8196551321814419228,23])]
def disPage33 : Array Nat := #[(fromWords [481,13835058055286293440,1134907106097381123,15]),(fromWords [31,13835058055282229184,18428729675200069887]),(fromWords [10404458658179072000,57,17141668881047680]),(fromWords [5211236536934211584,53,16559889216344128]),(fromWords [2614625476311781376,51,16268999383992352]),(fromWords [13992826991772960768,44,15396501690876944]),(fromWords [11612603118236206080,42,15105663399707144]),(fromWords [6960348964705534464,38,14524012587958532])]
def disPage34 : Array Nat := #[(fromWords [1875327308957745408,28,13071444679341058]),(fromWords [1514687357272588416,26,12781087439202817]),(fromWords [901599604334723136,9223372036854775830,12200398729517312]),(fromWords [252447904332021792,4611686018427387918,11039158753298176]),(fromWords [15708584362476044304,1,8452392807825618]),(fromWords [13042447748070244360,1,8170282156556457]),(fromWords [7818262765743177732,9223372036854775809,7606086624608356]),(fromWords [16393106526282743810,4611686018427387904,6477833003859996])]
def disPage35 : Array Nat := #[(fromWords [2269814727591297025,13835058055282163712,4222665833054211]),(fromWords [33383646920468752,0,272026048902354]),(fromWords [30774368388797576,0,262594300701353]),(fromWords [25663219867595332,9223372036854775808,243756574103908]),(fromWords [16012771950857762,4611686018427387904,206218559866652]),(fromWords [2217130837672417,13835058055282163712,132482561228547]),(fromWords [35150012350495,13835058055282163712,8787503087871]),(fromWords [31837153552,0,8301819090])]
def disPage36 : Array Nat := #[(fromWords [29348746376,0,8013965993]),(fromWords [24474366532,9223372036854775808,7439047012]),(fromWords [15270972962,4611686018427387904,6293407516]),(fromWords [2114421217,13835058055282163712,4043063043]),(fromWords [33521695,13835058055282163712,268173567]),(fromWords [32767,13835058055282163712,262143]),(fromWords [10404458658179072000,4388267233548206137]),(fromWords [5211236536934211584,4239331639384096821])]
def disPage37 : Array Nat := #[(fromWords [2614625476311781376,4164863842302042163]),(fromWords [13992826991772960768,3941504432864497708]),(fromWords [11612603118236206080,3867049830325028906]),(fromWords [6960348964705534464,3718147222517384230]),(fromWords [1875327308957745408,3346289837911310876]),(fromWords [1514687357272588416,3271958384435921178]),(fromWords [901599604334723136,3123302074756432022]),(fromWords [252447904332021792,2826024640844333134])]
def disPage38 : Array Nat := #[(fromWords [15708584362476044304,2163812558803358209]),(fromWords [13042447748070244360,2091592232078452993]),(fromWords [7818262765743177732,1947158175899739265]),(fromWords [16393106526282743810,1658325248988159040]),(fromWords [2269814727591297025,1081002453261878208]),(fromWords [33383646920468752,69638668519002624]),(fromWords [30774368388797576,67224140979546368]),(fromWords [25663219867595332,62401682970600576])]
def disPage39 : Array Nat := #[(fromWords [16012771950857762,52791951325862976]),(fromWords [2217130837672417,33915535674508224]),(fromWords [35150012350495,2249600790495168]),(fromWords [31837153552,2125265687040]),(fromWords [29348746376,2051575294208]),(fromWords [24474366532,1904396035200]),(fromWords [15270972962,1611112324160]),(fromWords [2114421217,1035024139200])]
def disPage40 : Array Nat := #[(fromWords [33521695,68652433344]),(fromWords [32767,67108800]),(fromWords [15741939179025885456,61]),(fromWords [13073198918602478728,59]),(fromWords [7843912197457130052,55]),(fromWords [16409115430850432546,46]),(fromWords [2272031345146823137,30]),36857494500446011423]
def disPage41 : Array Nat := #[36028762659258367,34359738367]
def dis (i : Nat) : Nat := if i < 330 then
  (if i < 168 then
   (if i < 80 then
    (if i < 40 then
     (if i < 16 then
      (if i < 8 then
       (disPage0[i%8]?.getD 0) else
       (disPage1[i%8]?.getD 0)) else
      (if i < 24 then
       (disPage2[i%8]?.getD 0) else
       (if i < 32 then
        (disPage3[i%8]?.getD 0) else
        (disPage4[i%8]?.getD 0)))) else
     (if i < 56 then
      (if i < 48 then
       (disPage5[i%8]?.getD 0) else
       (disPage6[i%8]?.getD 0)) else
      (if i < 64 then
       (disPage7[i%8]?.getD 0) else
       (if i < 72 then
        (disPage8[i%8]?.getD 0) else
        (disPage9[i%8]?.getD 0))))) else
    (if i < 120 then
     (if i < 96 then
      (if i < 88 then
       (disPage10[i%8]?.getD 0) else
       (disPage11[i%8]?.getD 0)) else
      (if i < 104 then
       (disPage12[i%8]?.getD 0) else
       (if i < 112 then
        (disPage13[i%8]?.getD 0) else
        (disPage14[i%8]?.getD 0)))) else
     (if i < 144 then
      (if i < 128 then
       (disPage15[i%8]?.getD 0) else
       (if i < 136 then
        (disPage16[i%8]?.getD 0) else
        (disPage17[i%8]?.getD 0))) else
      (if i < 152 then
       (disPage18[i%8]?.getD 0) else
       (if i < 160 then
        (disPage19[i%8]?.getD 0) else
        (disPage20[i%8]?.getD 0)))))) else
   (if i < 248 then
    (if i < 208 then
     (if i < 184 then
      (if i < 176 then
       (disPage21[i%8]?.getD 0) else
       (disPage22[i%8]?.getD 0)) else
      (if i < 192 then
       (disPage23[i%8]?.getD 0) else
       (if i < 200 then
        (disPage24[i%8]?.getD 0) else
        (disPage25[i%8]?.getD 0)))) else
     (if i < 224 then
      (if i < 216 then
       (disPage26[i%8]?.getD 0) else
       (disPage27[i%8]?.getD 0)) else
      (if i < 232 then
       (disPage28[i%8]?.getD 0) else
       (if i < 240 then
        (disPage29[i%8]?.getD 0) else
        (disPage30[i%8]?.getD 0))))) else
    (if i < 288 then
     (if i < 264 then
      (if i < 256 then
       (disPage31[i%8]?.getD 0) else
       (disPage32[i%8]?.getD 0)) else
      (if i < 272 then
       (disPage33[i%8]?.getD 0) else
       (if i < 280 then
        (disPage34[i%8]?.getD 0) else
        (disPage35[i%8]?.getD 0)))) else
     (if i < 312 then
      (if i < 296 then
       (disPage36[i%8]?.getD 0) else
       (if i < 304 then
        (disPage37[i%8]?.getD 0) else
        (disPage38[i%8]?.getD 0))) else
      (if i < 320 then
       (disPage39[i%8]?.getD 0) else
       (if i < 328 then
        (disPage40[i%8]?.getD 0) else
        (disPage41[i%8]?.getD 0))))))) else 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def forbPage0 : Array Nat := #[(fromWords [16174678093913391104,1116753065379102751,17298184885764341760,17874769586545523183,8786505313546076407,60]),(fromWords [2037597375467356160,1710366722499280943,10238859473395529728,14346091421134535415,13472392991141847419,92]),(fromWords [10602810538834526208,2007002022005833782,5304073013436163584,11879169335144536955,15815315389462911421,108]),(fromWords [5373533232266477568,2155302079035670586,2692564526659048704,10573648496940870589,16986774389600179678,116]),(fromWords [2704798606845542400,2229448808914944060,1359788672620972800,684004829382636510,17572503477351951855,120]),(fromWords [18176558899602128896,2865399353852354608,9090449815004905696,4546522499969531128,4393400060051186300,157]),(fromWords [8295651412947238912,3145145639361353769,13378969419189387416,6689175374837931380,6734211396039056058,173]),(fromWords [12290334932272152576,3285001189392929829,15379113964484198484,7688442019177393586,7904614865009727193,181])]
def forbPage1 : Array Nat := #[(fromWords [14233632671771656192,3354925665773169699,16352164626482085932,17397936166996637137,8489816187178200808,185]),(fromWords [10305379852924354560,3703714592445203225,14389957645693362307,7191342066300984940,11415718619293449014,205]),(fromWords [6233553974470180864,13066449583097266837,12354875000660168770,6172934534995750570,12586060515612735317,213]),(fromWords [4143597736635334656,13136127761360363923,11310312067494053921,14873591594998150857,13171231051455516516,217]),(fromWords [15672669949135192064,8733436694097039948,7852363940201497618,3919940098655112998,14926737711181516691,229]),(fromWords [13150582552044666880,8803088483276163402,6591628121839239689,12512507470701516613,15511904948489402274,233]),(fromWords [7998428775451295744,18165757501218292934,4016113263815688452,11223875719506290563,16682238598471449537,241]),(fromWords [17763727038246912,4052097856200826929,9095085356029704416,13769896733700144903,4541737442049778563,286])]
def forbPage2 : Array Nat := #[(fromWords [9249499740255570944,3773397754796480552,13381423529015305880,15912413951489629835,6812742983553358661,302]),(fromWords [4641709836986231296,3634030111907730468,15380477358712771924,16911614964165406285,7948243555281884966,310]),(fromWords [2337761284159706624,3564342991928372258,16352982662912379692,8174332634357462574,8515993428829286167,314]),(fromWords [1181016639110398336,3215073981520315160,14388048893306936963,16414503752300666259,11354638617839172297,334]),(fromWords [600571187411558720,12298585801778610836,12351875532764392770,15396122858114166101,12490077616916313770,342]),(fromWords [310295581924790464,12228652394945388946,11306767241843995425,5650049574880589110,13057796704138022555,346]),(fromWords [159422898329618720,7407126574940754508,7847183041298543378,13143193778827742425,14760949018000805484,358]),(fromWords [84901161227781280,7337166780230338890,6585901865186716937,3289035750608655546,15328664806687618653,362])]
def forbPage3 : Array Nat := #[(fromWords [43840380491268704,16420612630795650246,4009296291665600004,2000442993958380668,16464095559427521086,370]),(fromWords [10404457944140759064,2081151264747453185,4007325966232920187,1999818351755598748,1989526371856251342,399]),(fromWords [5211252801438490644,11156218964551448193,6582805639272239286,3287808224172649306,3123909839766795693,407]),(fromWords [2614649302374420492,11082063497491172737,7843523865142773965,13141664398346761017,3691101161405205916,411]),(fromWords [13992853126514739218,6247871496807829056,11301419214970127566,5647620689719937750,5392670178518093163,423]),(fromWords [11612626918730368010,6173689641871521088,12345964555649237685,15393392123664880309,5959858201621607770,427]),(fromWords [6960365004227346950,15248691371985434816,14381012015709995384,16411170145509007987,7094233423194913081,435]),(fromWords [1875355860155498769,14877384086790656448,16343131034160739537,8169544031880055246,9930123785811143911,455])]
def forbPage4 : Array Nat := #[(fromWords [1514710686125654153,14802955945011489472,15370062779719887530,16906524557474501037,10497281022588966102,459]),(fromWords [901613725348331589,5430721027730138944,13369883049540720999,15906720762639655275,11631594671510886581,467]),(fromWords [252452199064436771,9744646102007095168,9081293075595921183,13763002387301908711,13900217571308200051,483]),(fromWords [18014415450304512,4090394876451545137,9095234953765058784,4613795017256059111,13900217571308200844,543]),(fromWords [9232379261026847744,3792594641957066792,13381498516855776920,2309143392703193451,11631594671510887242,559]),(fromWords [4616189646687709696,3643694524172424228,15380515110323180884,1156815379222466989,10497281022588966697,567]),(fromWords [2308094839467021824,3569244465179339810,16353001809292266284,9804022996611074510,9930123785811144472,571]),(fromWords [1154047431307313536,3197627463452492568,14387980742845734531,293797967628034675,7094233423194913478,591])]
def forbPage5 : Array Nat := #[(fromWords [577023725250355520,12272345658080182932,12351773032203070786,150214637901271733,5959858201621608101,599]),(fromWords [288511872171446464,12198018736865878418,11306647579117122337,9301794597172366038,5392670178518093460,603]),(fromWords [144255940162783520,7363395934051570252,7847012218482570002,43185360115020601,3691101161405206115,615]),(fromWords [72127975030686880,7289082206170712394,6585714034819296521,9248805213183617882,3123909839766795858,619]),(fromWords [36063988840759904,16363833384132019398,4009074497733320196,9240321617950612380,1989526371856251441,627]),(fromWords [10376311160507351064,2019373790762400513,4007084647975166075,7213701940913562748,16464095559427520960,654]),(fromWords [5188155588859469844,11098313852340713089,6582579447427666102,5916141567225812154,15328664806687618464,662]),(fromWords [2594077803034644492,11026097864601816449,7843305249389299917,5267360968057998553,14760949018000805264,666])]
def forbPage6 : Array Nat := #[(fromWords [13979175455427430418,6197807862216183360,11301223653897503950,3501158213144196406,13057796704138022240,678]),(fromWords [11601273750446310410,6125605067811894592,12345776725281817269,2906417512530226517,12490077616916313424,682]),(fromWords [6953558380907692550,15204578112726726848,14380839698291016056,1743956885227085203,11354638617839171888,690]),(fromWords [1873497721636356369,14843979743966319040,16343000548446581969,472564339360822830,8515993428829285600,710]),(fromWords [1513209613667106953,14771900087351814848,15369941467775904426,382196025704476237,7948243555281884368,714]),(fromWords [900719995045969989,5404375334136670016,13369780136675121511,228480172338601611,6812742983553358000,722]),(fromWords [252201613731495971,9727791103142731648,9081227235756607263,65159259997486855,4541737442049777776,738]),(fromWords [28165116717448600,64811591234648832,3999449639383260795,7213860665188018051,16682238598471448590,781])]
def forbPage7 : Array Nat := #[(fromWords [23089766203415380,9283363222020011648,6575489796527975862,5916221478581950277,15511904948489401357,789]),(fromWords [20552090946397900,9280953018985205120,7836488277336110029,14490773921723961126,14926737711181515788,793]),(fromWords [13653748414965554,4662080373259488832,11295224718393766862,3501092581480445641,13171231051455515659,805]),(fromWords [11330478129830570,4659683364766070080,12340050468629294517,12129689866146786986,12586060515612734474,809]),(fromWords [6791140045503590,13878267981904902336,14375658799342493304,10967162783351545452,11415718619293448201,817]),(fromWords [1829863971645681,13866698567504875968,16339183043851029457,472329548262634961,8489816187178200071,837]),(fromWords [1477882476123497,13864424708064520896,15366396642075563434,9605345354277809586,7904614865009726470,841]),(fromWords [879678860637093,4636511549599934272,13366780668766774887,9451655314202254708,6734211396039055365,849])]
def forbPage8 : Array Nat := #[(fromWords [246325199278019,9239150510252498816,9079318483440629791,9288394815944867064,4393400060051185667,865]),(fromWords [28862207781135,13837142793009769920,1351088031717897261,8539085732275090398,17572503477351951360,900]),(fromWords [23227205309591,13836980060317963968,2684152885744986710,7872532626637908925,16986774389600179200,904]),(fromWords [13812628009563,4613289155350862656,5296239424041310619,6566448838552640379,15815315389462910976,912]),(fromWords [3882654142013,9224372623000462208,10232182261925398499,4098400852731542263,13472392991141847040,928]),(fromWords [515396567550,138542697151488,17293823110285115388,567470887532526063,8786505313546076160,960]),(fromWords [18176277424357011456,4090396045219987470,9225408265681238240,13765109460072908568,4100384783812001907,992]),(fromWords [8312751034089884672,3792595227785560087,4614885377073407640,15910014267362092692,6443447902164746421,976])]
def forbPage9 : Array Nat := #[(fromWords [12315843626363529728,3643694819068346395,2309623864047916372,16910406875764463186,7614977262317863126,968]),(fromWords [14263293125728933376,3569244614709739549,1156993094649875244,8173719931502956081,8200741530077561063,964]),(fromWords [10332331107647111552,3197626930960531495,581982762705821315,16416684633614411148,11129458690149613881,944]),(fromWords [6257092341845532992,12272344857226248235,294331958538186050,15399402976177771850,12300926477651689818,936]),(fromWords [4165376883728519360,12198017801931718701,150506543569072929,5653878899002264873,12886659959085867371,932]),(fromWords [15687834427967441184,7363394599429341234,79318114227827474,13148660275763164358,14643855455586095516,920]),(fromWords [13163354491293172896,7289080738677391412,43578987233242377,3295046505799822501,15229585638485395885,916]),(fromWords [8006204529098457696,16363831651299557432,26143903001927172,2007540616393596003,16401045179650278862,908])]
def forbPage10 : Array Nat := #[(fromWords [8026557367732027416,2019371905353547832,14421618636915155067,2007540771673269120,2052576751578284606,881]),(fromWords [13173616964656766996,11098312085119975476,11828091837178351798,3295046584096183104,3222989007919661661,873]),(fromWords [15693102639876870156,11026096156575801394,10531328424424655053,13148660315956366112,3808194723773489772,869]),(fromWords [4156991553381632018,6197806334323200045,7001326001729668302,5653878835027292864,5563806923532669595,857]),(fromWords [6244336173731972106,6125603600321218603,5812648876950504117,15399402878855981728,6149009340851620522,853]),(fromWords [10311043133482304006,15204576766443127847,3489337797150032248,16416684471200160352,7319413350855804617,845]),(fromWords [14233233239432200465,14843978724512104989,950671936720745681,8173719702164369856,10245375684549595927,825]),(fromWords [12287320996227416201,14771899139570532635,770800166370552490,16910406658154195360,10830547315543026470,821])]
def forbPage11 : Array Nat := #[(fromWords [8287517115088273477,5404374530103705751,465099795428022631,15910014074842667360,12000889752896169797,813]),(fromWords [18158764317728505891,9727790588752822350,141929292251531039,13765109326458534112,14341570229555961731,797]),(fromWords [10384121403916959128,64809613440090169,14428435609158737531,11231071532802498588,2270719788899402689,754]),(fromWords [5201014171172363092,9283361391309242421,11833818093812018614,12518498532307095578,3406229148193670050,746]),(fromWords [2609406850528995020,9280951261816430643,10536509323253756877,3925329195912775705,3973983415523943315,742]),(fromWords [14001262204463114034,4662078835377049644,7004870827155026894,14877185240218316822,5677241269712458596,730]),(fromWords [11625398856603163306,4659681900024170538,5815648344576011701,6175931158762989589,6244992238507854677,726]),(fromWords [6981651555817110630,13878266663243154470,3491246549177409144,7193146295615068179,7380493351464929078,718])]
def forbPage12 : Array Nat := #[(fromWords [1905438500036307185,13866697601886454300,949853899845766097,17396856947920957454,10219198442540946152,698]),(fromWords [1543245213299004777,13864423811839557914,769436771739719082,7686811913017976845,10786918625010821849,694]),(fromWords [926840920974898085,4636510791960952982,462645685287052903,6686445142996768779,11922358165316855482,686]),(fromWords [269938832227471299,9239150028713820238,137293751098669087,4541600808696363015,14193232847882428028,670]),(fromWords [15741916572868176143,13837142729328480769,17086358563574756397,675800782886203392,855141659515474415,635]),(fromWords [13073187584921982103,13836980001607559425,15753003438439098966,10565685203805464576,1422334076405000670,631]),(fromWords [7843919697778651739,4613289106380711041,13140336357927213467,11871689199595083776,2556718085550335421,623]),(fromWords [16409142800294645309,9224372592436059200,8203232435620399075,14339586405372049408,4825481705794510203,607])]
def forbPage13 : Array Nat := #[(fromWords [2272065462253093374,138538465100736,1139269418497097724,17870300655889971200,9362966065329536247,575]),(fromWords [10404458638783954328,1977884901433,14428660469604081275,7206664911339915164,16168828112129000398,499]),(fromWords [5211236527185419092,9223373867627593781,11834005305723022774,5910230514599987034,15034523263456396205,491]),(fromWords [2614625471334934220,9223373794071552051,10536677723782099917,14485384940358207289,14467370426803233692,487]),(fromWords [13992826999817430834,4611687556319547436,7004983119942939598,3497499102602856150,12765906969041441643,475]),(fromWords [11612603130439195306,4611687483166558250,5815741980595367349,12126693422083081909,12198750833853401946,471]),(fromWords [6960348985021283430,13835059373916881958,3491302923197685368,10965358759648167539,11064437738843604793,463]),(fromWords [1875327337674041585,13835059020847907356,949820168202062801,473408993803109838,8228607310002442983,443])]
def forbPage14 : Array Nat := #[(fromWords [1514687384507503977,13835058951456686362,769385826392429994,9606975655143802285,7661420388488882902,439]),(fromWords [901599628406731685,4611686776020992150,462560364070626919,9454385676451841387,6527045720828044981,431]),(fromWords [252447921012674499,9223372518361333838,137139953013487647,9293316504868619495,4258291987459874419,415]),(fromWords [15708584394264144143,13835058118901420545,17086102187621200941,8547290013163586496,17599525010661102048,378]),(fromWords [13042447777386058903,13835058113935354113,15752754587038607958,7880496114479924128,17031810323567192528,374]),(fromWords [7818262790211547739,4611686067349775489,13140102607170886043,6573929091034252128,15896380124745655728,366]),(fromWords [16393106541576130109,9223372067389316160,8203029161021917155,4104905838399324896,13625515329056087408,350]),(fromWords [2269814729737765374,4227859392,1139129776192110588,571939577665683936,9083742856723627248,318])]
def forbPage15 : Array Nat := #[(fromWords [33383678757574383,13835058055344345600,17077921821339175725,8547529747232194590,17852571013748805647,249]),(fromWords [30774397737511799,13835058055339485440,15744846899601511766,17104067243201527837,17267404878131341326,245]),(fromWords [25663244341956027,4611686018475189376,13132740277425219227,15797420583009124379,16097071782262694925,237]),(fromWords [16012787221852637,9223372036884601920,8196757546667489507,13328246844383821847,13756401192478907403,221]),(fromWords [2217132952124958,4129728,1135039592701870332,9795065289824534543,9075017131958008839,189]),(fromWords [35150045904864,65472,18428738462971592448,9214646312308310016,18158232222582176768,124]),(fromWords [18176277424357011456,521274579574382606,9239350146406416384,13765109460072908568,14346357365752193139,995]),(fromWords [8312751034089884672,819035813381052439,4626500843535925248,15910014267362092692,12003289299597105333,979])]
def forbPage16 : Array Nat := #[(fromWords [12315843626363529728,967898837560939547,2320076192100679680,16910406875764463186,10831755266519553238,971]),(fromWords [14263293125728933376,1042327051015236637,1166863866383056896,8173719931502956081,10245988249980775655,967]),(fromWords [10332331107647111552,1413634663013843751,588951482502488064,16416684633614411148,7317232332123699513,947]),(fromWords [6257092341845532992,1562005090937422507,300140426231287808,15399402976177771850,6145729085371495770,939]),(fromWords [4165376883728519360,1636187006263566765,155734898095687680,5653878899002264873,5559977461995392363,935]),(fromWords [15687834427967441184,1858693168614281842,82806455682466816,13148660275763164358,3802728089425202588,923]),(fromWords [13163354491293172896,1932848694855272820,46487370144940544,3295046505799822501,3216978115316528557,919]),(fromWords [8006204529098457696,2081153150065968376,27892420368924928,2007540616393596003,2045478991732898254,911])]
def forbPage17 : Array Nat := #[(fromWords [8026557367732027416,2585556308369374008,14419406979090874496,2007540771673269120,16393322622320081470,882]),(fromWords [13173616964656766996,2725482229291595444,11824769406783717440,3295046584096183104,15222347141145278045,874]),(fromWords [15693102639876870156,2795441891117157810,10527450620630138912,13148660315956366112,14636859400557874796,870]),(fromWords [4156991553381632018,3005281292968578669,6995782404162977808,5653878835027292864,12880401676353785499,858]),(fromWords [6244336173731972106,3075214565710148971,5806550060607471624,15399402878855981728,12294915585033811626,854]),(fromWords [10311043133482304006,3215074513922390247,3482128594795495428,16416684471200160352,11123944227027581641,846]),(fromWords [14233233239432200465,3564342842286723549,940689818857242626,8173719702164369856,8196565722351939351,826]),(fromWords [12287320996227416201,3634029816911145691,760264272883744769,16910406658154195360,7611095024194639654,822])]
def forbPage18 : Array Nat := #[(fromWords [8287517115088273477,12996769205743871831,453456402235785216,15910014074842667360,6440154452513758021,814]),(fromWords [18158764317728505891,8663782705827618702,128071174534725632,13765109326458534112,4098277707198489475,798]),(fromWords [10384121403916959128,4330701202726484793,14411771970138087552,11231071532802498588,16149002412067355585,753]),(fromWords [5201014171172363092,4191403927510300341,11817679755636019264,12518498532307095578,14995478379318589346,745]),(fromWords [2609406850528995020,4121751991367224755,10520633648384985120,3925329195912775705,14418716362944204691,741]),(fromWords [14001262204463114034,3912756601860378220,6989783468620219408,14877185240218316822,12688435811379171172,729]),(fromWords [11625398856603163306,3843078277840090474,5800823803965686280,6175931158762989589,12111675444272215893,725]),(fromWords [6981651555817110630,3703715032930875622,3476947695954870532,7193146295615068179,10958155534692023094,717])]
def forbPage19 : Array Nat := #[(fromWords [1905438500036307185,3354925402291950044,936872314471986178,17396856947920957454,8074405651081473768,697]),(fromWords [1543245213299004777,3285000791417793242,756719447384795649,7686811913017976845,7497660677137192665,693]),(fromWords [926840920974898085,12368517009655621462,450456934508665088,6686445142996768779,6344171553882348218,685]),(fromWords [269938832227471299,7477084170694958990,126162422347073280,4541600808696363015,4037197705419154044,669]),(fromWords [15741916572868176143,2229446805973904833,17077657930246914258,675800782886203392,17294083362702568943,632]),(fromWords [13073187584921982103,2155300134872307393,15744591804890087593,10565685203805464576,16717602271546987998,628]),(fromWords [7843919697778651739,11230372232655641409,13132502775474684004,11871689199595083776,15564640913869543869,620]),(fromWords [16409142800294645309,6322051152788054912,8196555230234542108,14339586405372049408,13258722596561150331,604])]
def forbPage20 : Array Nat := #[(fromWords [2272065462253093374,14951810029613743104,1134907647263244291,17870300655889971200,8646928842897686775,572]),(fromWords [10404458638783954328,4388265476734483257,14411518815311700096,7206664911339915164,548533423349922766,496]),(fromWords [5211236527185419092,4239330176727365301,11817445429371637824,5910230514599987034,529916488242804653,488]),(fromWords [2614625471334934220,4164862526623042995,10520408736401606688,14485384940358207289,520608020689244060,484]),(fromWords [13992826999817430834,3941503555566030444,6989586627686401040,3497499102602856150,492688115586682731,472]),(fromWords [11612603130439195306,3867049098795136362,5800636325774836232,12126693422083081909,483381297300551514,468]),(fromWords [6960348985021283430,3718146782121588966,3476778917480939780,10965358759648167539,464768485362006841,460]),(fromWords [1875327337674041585,3346290101503906268,936748726264804354,473408993803109838,418286345855577831,440])]
def forbPage21 : Array Nat := #[(fromWords [1514687384507503977,3271958782511786714,756604740898925057,9606975655143802285,408994920732120790,436]),(fromWords [901599628406731685,12346674778250569558,450359965696399616,9454385676451841387,390412895118924469,428]),(fromWords [252447921012674499,7437711860888510350,126100791447258880,9293316504868619495,353253241939026547,412]),(fromWords [15708584394264144143,2163814561863708097,17077649787237433554,8547290013163586496,270476764900306400,376]),(fromWords [13042447777386058903,2091594176346609345,15744584297516368041,7880496114479924128,261449222565549520,372]),(fromWords [7818262790211547739,11170532039035820865,13132496513603469412,6573929091034252128,243394962529753520,364]),(fromWords [16393106541576130109,6270012855576683392,8196551321933578268,4104905838399324896,207290840504656240,348]),(fromWords [2269814729737765374,14916061599537036288,1134907106113880067,571939577665683936,135125477407785200,316])]
def forbPage22 : Array Nat := #[(fromWords [33383678757574383,69640793665252800,17077649786989163730,8547529747232194590,8704968782588943,248]),(fromWords [30774397737511799,67226192449984192,15744584297287477929,17104067243201527837,8403150660850702,244]),(fromWords [25663244341956027,9285775624145115968,13132496513412553060,15797420583009124379,7800339051091981,236]),(fromWords [16012787221852637,4664479580843205504,8196551321814419228,13328246844383821847,6599113878069259,220]),(fromWords [2217132952124958,13868974626035530752,1134907106097381123,9795065289824534543,4239544485347335,188]),(fromWords [35150045904864,13837307724792004608,18428729675200069887,9214646312308310016,281267743490048,124]),(fromWords [8006220781270220184,4388267233548206086,17141668881047680,11223875778954395648,16689434489785188401,3]),(fromWords [13163378302614592340,4239331639384096778,16559889216344128,12512507568325132288,15517896049932517458,3])]
def forbPage23 : Array Nat := #[(fromWords [15687860163436046028,4164863842302042124,16268999383992352,3919940214547021824,14932126830006181987,3]),(fromWords [4165400626330396466,3941504432864497683,15396501690876944,14873591761340727296,13174824667785334932,3]),(fromWords [6257108112980499114,3867049830325028885,15105663399707144,6172934714699284480,12589057097126447269,3]),(fromWords [10332329698896493670,3718147222517384217,14524012587958532,7191342271911690240,11417522780442395846,3]),(fromWords [14263315906257217777,3346289837911310883,13071444679341058,17397936393461432320,8488736879072563480,3]),(fromWords [12315855549204125033,3271958384435921189,12781087439202817,7688442213883969536,7902984701576522025,3]),(fromWords [8312744333934506917,12346674111611207849,12200398729517312,6689175505246355456,6731481171218163018,3]),(fromWords [18176250967333212099,7437710659271721072,11039158753298176,4546522497620115456,4388478508547972492,3])]
def forbPage24 : Array Nat := #[(fromWords [2735520880810256655,2163812558803358268,8452392807825618,684005063774699520,17564299333871784479,2]),(fromWords [5399053849198449815,2091592232078453050,8170282156556457,10573648691647479808,16978811039167392302,2]),(fromWords [10618137092707234395,11170530212754515126,7606086624608356,11879169452076695552,15807835274392331853,2]),(fromWords [2033652805021404733,6270011267415546991,6477833003859996,14346091391039832064,13465888142888738443,2]),(fromWords [16143152316700688894,14916060508544041951,4222665833054211,17874769346023129088,8782036760835194631,2]),(fromWords [15711200647844206319,69638668519002685,272026048902354,9907616834698084352,17302527535836222432,1]),(fromWords [13047678944484141943,67224140979546427,262594300701353,1350475746659532800,16725764965442366417,1]),(fromWords [7828614520381197755,9285773719825376439,243756574103908,2655916870342017024,15572240649288378290,1])]
def forbPage25 : Array Nat := #[(fromWords [16413118649607975389,4664477969753250926,206218559866652,5122688323314778112,13265196415026929524,1]),(fromWords [2303625846130736670,13868973590956671966,132482561228547,8651150984472428544,8651150827457675000,1]),(fromWords [18446708889371017184,13837307656072658881,8787503087871,9223653511563051008,17870564588077972991]),(fromWords [15741939149711316719,2125265687101,8301819090,8539127004494823424,567151189463847919]),(fromWords [13073198894264724343,2051575294267,8013965993,17096268132347805696,557842174232603614]),(fromWords [7843912182868135355,9223373941250811063,7439047012,15790827086655258624,539224968403838909]),(fromWords [16409115434668224989,4611687629539712110,6293407516,13324055780936646656,501994954792836987]),(fromWords [2272031375277719070,13835059090306302942,4043063043,9795593330283773952,427577808524476151])]
def forbPage26 : Array Nat := #[(fromWords [18410750461029154784,13835058123934597057,268173567,9223090836487536640,279504378037009904]),(fromWords [36028797018931200,13835058055349272512,262143,18446743798831644672,9006924410387471]),(fromWords [18176277424357011456,521274579574382606,9081293077605382368,4618582292795767015,14346357610079847308,995]),(fromWords [8312751034089884672,819035813381052439,13369883052681651864,2311542946211584363,12003289526467560266,979]),(fromWords [12315843626363529728,967898837560939547,15370062783422354772,1158023272919493037,10831755484661416745,971]),(fromWords [14263293125728933376,1042327051015236637,16343131038143187756,9804635473128223182,10245988463758344984,967]),(fromWords [10332331107647111552,1413634663013843751,14381012020969021059,291616880555235955,7317232524080480966,947]),(fromWords [6257092341845532992,10785377127792198315,12345964561381633346,146934340184484533,6145729268600029861,939])]
def forbPage27 : Array Nat := #[(fromWords [4165376883728519360,10859559043118342573,11301419220938421025,9297965106853884630,5559977640859804308,935]),(fromWords [15687834427967441184,6470379187041669746,7843523871814562578,37718747464649529,3802728255197287011,923]),(fromWords [13163354491293172896,6544534713282660724,6582805646175202569,9242794360540549978,3216978276724509266,919]),(fromWords [8006204529098457696,15916211205348132088,4007325973597445636,9233223936186049436,2045479144412677681,911]),(fromWords [8026557367732027416,2585556308369374008,4009296298434568315,7205979306252639356,16393322744463000000,882]),(fromWords [13173616964656766996,11948854266146371252,6585901870919094454,5908903031084231866,15222347254565847456,874]),(fromWords [15693102639876870156,12018813927971933618,7847183046511839437,5260364893500028121,14636859509617271184,870]),(fromWords [4156991553381632018,7616967311395966573,11306767245495862478,3494899963484261686,12880401772329701728,858])]
def forbPage28 : Array Nat := #[(fromWords [6244336173731972106,7686900584137536875,12351875535892464309,2900406670721111381,12294915676648573264,854]),(fromWords [10311043133482304006,17050132569204553959,14388048895386632568,1738442507605337491,11123944309920040240,846]),(fromWords [14233233239432200465,17399400897568887261,16352982662327842001,468388654899891758,8196565783439003872,826]),(fromWords [12287320996227416201,17469087872193309403,15380477357560441514,378313913572365901,7611095080920721616,822]),(fromWords [8287517115088273477,8385083187316483927,13381423526726605159,225186853316830859,6440154500517881008,814]),(fromWords [18158764317728505891,13275468724255006606,9095085351464077087,63052318928914183,4098277737758727280,798]),(fromWords [10384121403916959128,4330701202726484793,4016113270678150779,7205759618675515267,16149002395048509454,753]),(fromWords [5201014171172363092,13414775964365076149,6591628127552761270,5908722887271001925,14995478353772429325,745])]
def forbPage29 : Array Nat := #[(fromWords [2609406850528995020,13345124028222000563,7852363945340941261,14483576558423521062,14418716333134389260,741]),(fromWords [14001262204463114034,8524442620287766124,11310312070921221070,3494793415009390281,12688435768778428427,729]),(fromWords [11625398856603163306,8454764296267478378,12354875003517971893,12123690283326133930,12111675397407836170,725]),(fromWords [6981651555817110630,17538773088213039334,14389957647414009464,10961761544832181868,10958155479300375561,717]),(fromWords [1905438500036307185,17189983457574113756,16352164625452862417,468374375207439825,8074405574372020231,697]),(fromWords [1543245213299004777,17120058846699956954,15379113962929608106,9601674416829404594,7497660596164274182,693]),(fromWords [926840920974898085,7756830991228233558,13378969416585635431,9448552024934884724,6344171464382505989,685]),(fromWords [269938832227471299,12088770189122346894,9090449810311215135,9286422433517454584,4037197598865497091,669])]
def forbPage30 : Array Nat := #[(fromWords [15741916572868176143,16064504861256068545,1359788664796984365,8538824893714861022,17294083217783967744,632]),(fromWords [13073187584921982103,15990358190154471105,2692564519064660566,7872292148821038013,16717602122367870976,628]),(fromWords [7843919697778651739,6618686214228253505,5304073006302550427,6566248256811770747,15564640756169401344,620]),(fromWords [16409142800294645309,10933737171215442816,10238859467191863267,4098275660936987383,13258722421818989568,604]),(fromWords [2272065462253093374,1116751974331579392,17298184881502437372,567453553052844527,8646928634071809024,572]),(fromWords [10404458638783954328,4388265476734483257,4016338131123494523,8101416556290147,548533159001358336,496]),(fromWords [5211236527185419092,13462702213582141109,6591815339463765430,7498845462450341,529916228050501632,488]),(fromWords [2614625471334934220,13388234563477818803,7852532345869284301,7197559915530438,520607762575073280,484])]
def forbPage31 : Array Nat := #[(fromWords [13992826999817430834,8553189573993418348,11310424363709133774,6299206285504809,492687863706947584,472]),(fromWords [11612603130439195306,8478735117222524266,12354968639537327541,5999571641805130,483381047498967040,468]),(fromWords [6960348985021283430,17553204837403752678,14390014021434285688,5401127806015884,464768239716729856,460]),(fromWords [1875327337674041585,17181348156786069980,16352130893809159121,3954957286076977,418286110601433088,440]),(fromWords [1514687384507503977,17107016837793950426,15379063017582319018,3670730844891730,408994687556298752,436]),(fromWords [901599628406731685,7734988759823181654,13378884095369209447,3103103403121300,390412666099753984,428]),(fromWords [252447921012674499,12049397879315898254,9090296012226033695,1972250861845272,353253021233191936,412]),(fromWords [15708584394264144143,15998872617145871809,1359532288843428909,260584476177470,270476562905616384,376])]
def forbPage32 : Array Nat := #[(fromWords [13042447777386058903,15926652231628773057,2692315667664169558,240243468069981,261449022652131328,372]),(fromWords [7818262790211547739,6558846020608432961,5303839255546223003,200386099731611,243394766778885120,364]),(fromWords [16393106541576130109,10881698874004071296,10238656192593381347,125069477461271,207290653078920192,348]),(fromWords [2269814729737765374,1081003544254872576,17298045239197450236,17317312232975,135125306632633344,316]),(fromWords [33383678757574383,13904698848947416512,1351351922561403693,254697142209,8704833589530624,248]),(fromWords [30774397737511799,13902284247732147904,2684407980227073366,234789924770,8403017646581760,244]),(fromWords [25663244341956027,4674089605717728064,5296476925800556187,195794952036,7800210394407936,236]),(fromWords [16012787221852637,9276165599270593408,10232384578238953699,122167869160,6598993936587776,220])]
def forbPage33 : Array Nat := #[(fromWords [2217132952124958,33916570753367040,17293955055707209980,16915463664,4239441974590464,188]),(fromWords [35150045904864,2249669509840896,8787771522816,268237823,281200099851264,124]),(fromWords [8006220781270220184,4388267233548206086,14412391528623824507,7213860820349085596,16689434221453771726,3]),(fromWords [13163378302614592340,13462703676238872586,11818899914332925366,5916221556572542810,15517895785965421485,3]),(fromWords [15687860163436046028,13388235879156817932,10522154094302180301,14490773961539047225,14932126568221246364,3]),(fromWords [4165400626330396466,8553190451291885587,6992204449776038862,3501092517125011158,13174824412546859883,3]),(fromWords [6257108112980499114,8478735848752416789,5803544917719821749,12129689768523181749,12589056844070126426,3]),(fromWords [10332329698896493670,17553205277799547929,3480269023365242488,10967162620825804403,11417522531750380345,3])]
def forbPage34 : Array Nat := #[(fromWords [14263315906257217777,17181347893193474595,941691126550596561,472329318532609486,8488736641291125479,3]),(fromWords [12315855549204125033,17107016439718084901,761836948923307434,9605345136398790061,7902984465977180886,3]),(fromWords [8312744333934506917,7734988093183819945,456171763426584167,9451655121626422635,6731480939983012533,3]),(fromWords [18176250967333212099,12049396677699108976,133071631141697567,9288394682499808487,4388478286041186931,3]),(fromWords [2735520880810256655,15998870614085521980,17087202996329100333,8539085477970637760,17564299131000717792,2]),(fromWords [5399053849198449815,15926650287360616762,15754410820917226070,7872532392111696800,16978810838477439440,2]),(fromWords [10618137092707234395,6558844194327127222,13142869639851334043,6566448642805914464,15807835078064603568,2]),(fromWords [2033652805021404733,10881697285842934895,8208017516428117987,4098400730384612064,13465887955285442928,2])]
def forbPage35 : Array Nat := #[(fromWords [16143152316700688894,1081002453261878239,1148558096990224380,567470870360914400,8782036590680604912,2]),(fromWords [15711200647844206319,13904696723801166397,17095110684184693549,8538825148191600670,17302527402659807247,1]),(fromWords [13047678944484141943,13902282196261710139,15761773150966682966,17095664420288325661,16725764834414559246,1]),(fromWords [7828614520381197755,4674087701397988535,13149141254290089627,15789620489355909147,15572240522557784077,1]),(fromWords [16413118649607975389,9276163988180638830,8212107699653851363,13321647819929794583,13265196296890744843,1]),(fromWords [2303625846130736670,33915535674508254,1148285417871622396,9790825606818920463,8651150726510149639,1]),(fromWords [18446708889371017184,2249600790495169,18437728078630223616,9214364837868271616,17870564521504931840]),(fromWords [15741939149711316719,13835060180547850813,17095373261881756461,8705088254117854,567151187351044096])]
def forbPage36 : Array Nat := #[(fromWords [13073198894264724343,13835060106857457979,15762016865743050070,8403252405077949,557842172154478592]),(fromWords [7843912182868135355,4611687922823423159,13149347294763099803,7800406160181115,539224966395068416]),(fromWords [16409115434668224989,9223373647967100014,8212238666389666019,6599116079761143,501994952922759168]),(fromWords [2272031375277719070,1035024139230,1148268917110849788,4239458874164719,427577806931623936]),(fromWords [18410750461029154784,68652433345,18437464195302948608,281200366978016,279504376995774464]),(fromWords [36028797018931200,67108800,18429011150176518144,274877644831,9006924376834048]),(fromWords [8006220781270220184,223416585788750598,14428660476466634880,7213860820349085596,268331418574]),(fromWords [13163378302614592340,372349980862428810,11834005311436525632,5916221556572542810,263967097773])]
def forbPage37 : Array Nat := #[(fromWords [15687860163436046028,446813379763621260,10536677728921471008,14490773961539047225,261784937372]),(fromWords [4165400626330396466,670163992839442003,7004983123369886736,3501092517125011158,255238476651]),(fromWords [6257108112980499114,744601002655462741,5815741983452905992,12129689768523181749,253056322394]),(fromWords [10332329698896493670,893468425016211673,3491302924917981444,10967162620825804403,248692016953]),(fromWords [14263315906257217777,1265255438728548835,949820167172404226,472329318532609486,237781439207]),(fromWords [12315855549204125033,1339446150416411365,769385824837446145,9605345136398790061,235599342294]),(fromWords [8312744333934506917,10711193013375625065,462560361466566912,9451655121626422635,231235151541]),(fromWords [18176250967333212099,6396221461710249904,137139948319672064,9288394682499808487,222506786419])]
def forbPage38 : Array Nat := #[(fromWords [2735520880810256655,2445621591085952508,17086102179796746450,8539085477970637760,202871067104]),(fromWords [5399053849198449815,2515590049272846074,15752754579443810473,7872532392111696800,200689953232]),(fromWords [10618137092707234395,11878892405230508918,13140102600036974692,6566448642805914464,196327728560]),(fromWords [2033652805021404733,7547031839564096431,8203029154818162716,4098400730384612064,187603295600]),(fromWords [16143152316700688894,17329711723854167071,1139129771930419203,567470870360914400,170154589424]),(fromWords [15711200647844206319,4469989682117815805,17077921813037823186,8538825148191600670,133176414223]),(fromWords [13047678944484141943,4400346541933811451,15744846891587955369,17095664420288325661,131027806222]),(fromWords [7828614520381197755,13484425701551938423,13132740269986470244,15789620489355909147,126730593293])]
def forbPage39 : Array Nat := #[(fromWords [16413118649607975389,8594118745351840686,8196757540374169372,13321647819929794583,118136183819]),(fromWords [2303625846130736670,17259905869492059166,1135039588658593539,9790825606818920463,100947524615]),(fromWords [18446708889371017184,16138649333401583617,18428738462703157503,9214364837868271616,66573040640]),(fromWords [15741939149711316719,4537209572565921277,17077649795290739922,8705088254117854,2112802816]),(fromWords [13073198894264724343,4462737524683790075,15744584305301220009,8403252405077949,2078124032]),(fromWords [7843912182868135355,13537172062642543479,13132496520851413348,7800406160181115,2008769536]),(fromWords [16409115434668224989,8627646229720392622,8196551328107710236,6599116079761143,1870076928]),(fromWords [2272031375277719070,17255681674734271518,1134907110140428035,4239458874164719,1592851456])]
def forbPage40 : Array Nat := #[(fromWords [18410750461029154784,16071095201619181569,18428729675468243199,281200366978016,1041234944]),(fromWords [36028797018931200,13907115649252982784,18428729675200331775,274877644831,33553408]),(fromWords [2704804894683666159,4537211624074039810,17723482906539218,8547529981748576256,1007]),(fromWords [5373545155107072887,4462739428811122948,17432575893793449,17104067437903478784,990]),(fromWords [10602831876252421563,13537173672411358344,16850787638892900,15797420699721138176,957]),(fromWords [2037628642859119069,8627647252921785425,15687348572243740,13328246813841686528,891]),(fromWords [16174712728562728478,17255681545759294433,13361810509676291,9795065048777621504,759]),(fromWords [35993646973091808,16071093139900792830,8734512049291519,9214646037967011840,496])]
def forbPage41 : Array Nat := #[(fromWords [18410715311050293248,13907113450363944959,281466387038207,18437737149332455424,15]),(fromWords [18446744039349813248,13835060254305419263,8589934591,9007199254478848])]
def forb (i : Nat) : Nat := if i < 330 then
  (if i < 168 then
   (if i < 80 then
    (if i < 40 then
     (if i < 16 then
      (if i < 8 then
       (forbPage0[i%8]?.getD 0) else
       (forbPage1[i%8]?.getD 0)) else
      (if i < 24 then
       (forbPage2[i%8]?.getD 0) else
       (if i < 32 then
        (forbPage3[i%8]?.getD 0) else
        (forbPage4[i%8]?.getD 0)))) else
     (if i < 56 then
      (if i < 48 then
       (forbPage5[i%8]?.getD 0) else
       (forbPage6[i%8]?.getD 0)) else
      (if i < 64 then
       (forbPage7[i%8]?.getD 0) else
       (if i < 72 then
        (forbPage8[i%8]?.getD 0) else
        (forbPage9[i%8]?.getD 0))))) else
    (if i < 120 then
     (if i < 96 then
      (if i < 88 then
       (forbPage10[i%8]?.getD 0) else
       (forbPage11[i%8]?.getD 0)) else
      (if i < 104 then
       (forbPage12[i%8]?.getD 0) else
       (if i < 112 then
        (forbPage13[i%8]?.getD 0) else
        (forbPage14[i%8]?.getD 0)))) else
     (if i < 144 then
      (if i < 128 then
       (forbPage15[i%8]?.getD 0) else
       (if i < 136 then
        (forbPage16[i%8]?.getD 0) else
        (forbPage17[i%8]?.getD 0))) else
      (if i < 152 then
       (forbPage18[i%8]?.getD 0) else
       (if i < 160 then
        (forbPage19[i%8]?.getD 0) else
        (forbPage20[i%8]?.getD 0)))))) else
   (if i < 248 then
    (if i < 208 then
     (if i < 184 then
      (if i < 176 then
       (forbPage21[i%8]?.getD 0) else
       (forbPage22[i%8]?.getD 0)) else
      (if i < 192 then
       (forbPage23[i%8]?.getD 0) else
       (if i < 200 then
        (forbPage24[i%8]?.getD 0) else
        (forbPage25[i%8]?.getD 0)))) else
     (if i < 224 then
      (if i < 216 then
       (forbPage26[i%8]?.getD 0) else
       (forbPage27[i%8]?.getD 0)) else
      (if i < 232 then
       (forbPage28[i%8]?.getD 0) else
       (if i < 240 then
        (forbPage29[i%8]?.getD 0) else
        (forbPage30[i%8]?.getD 0))))) else
    (if i < 288 then
     (if i < 264 then
      (if i < 256 then
       (forbPage31[i%8]?.getD 0) else
       (forbPage32[i%8]?.getD 0)) else
      (if i < 272 then
       (forbPage33[i%8]?.getD 0) else
       (if i < 280 then
        (forbPage34[i%8]?.getD 0) else
        (forbPage35[i%8]?.getD 0)))) else
     (if i < 312 then
      (if i < 296 then
       (forbPage36[i%8]?.getD 0) else
       (if i < 304 then
        (forbPage37[i%8]?.getD 0) else
        (forbPage38[i%8]?.getD 0))) else
      (if i < 320 then
       (forbPage39[i%8]?.getD 0) else
       (if i < 328 then
        (forbPage40[i%8]?.getD 0) else
        (forbPage41[i%8]?.getD 0))))))) else 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def X1 : Nat := (fromWords [18446743558312984065,18446605531012400127,1152920963424436227,17879273186177025552,9660238760163475455,63])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Y1 : Nat := (fromWords [2272065979796160511,17329991008330448864,1148559187945209855,571974487164028432,9660238760163475208,963])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def X2 : Nat := (fromWords [18446743558312984065,18446605531012400127,1152920963424436227,17879273186177025552,9660238760163475455,63])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Y2 : Nat := (fromWords [1873890795646123758,3494818600349335008,198299572077857582,472892257526187536,4517997985147912,194])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def X3 : Nat := (fromWords [15837336913942419457,14324965690371473996,1008580925220552707,14413313365183432192,432360785608454252,26])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Y3 : Nat := (fromWords [1873890795646123758,3494818600349335008,198299572077857582,472892257526187536,4517997985147912,194])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def X4 : Nat := (fromWords [18446743558312984065,18446605531012400127,1152920963424436227,17879273186177025552,9660238760163475455,63])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Y4 : Nat := (fromWords [1873890795646123758,3494818600349335008,198299125387627310,4503602628494864,4517997985147912,194])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def X5 : Nat := (fromWords [18446743558312984065,17329852465633297407,1148558646762799107,4503599631533584,9660238760163475208,63])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Y5 : Nat := (fromWords [2272065979796160511,17329991008330448864,1148559187945209855,571974487164028432,9660238760163475208,963])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def X6 : Nat := (fromWords [8114412862983126529,15024009456419603416,567453553048682496,819728,288239482036059648,15])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Y6 : Nat := (fromWords [2272065979796160511,17329991008330448864,1148559187945209855,571974487164028432,9660238760163475208,963])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def X7 : Nat := (fromWords [18446743558312984065,17329852465633297407,1148558646762799107,4503599631533584,9660238760163475208,63])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def Y7 : Nat := (fromWords [2272065979796160511,17329852465633297376,1148558646762799107,4503599631533584,9660238760163475208,963])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b0 : List (List Nat) := [[69],[44180],[35909,137349,29380,28174,28685,21706,88861,128662,24777,104],[115860,13561,79951,117353,6376,13007,24265,73836,124],[6292,93244,10489,128714,93755,77862,21790,115730,125],[56980,58393,29492,86556,21194,165383,107680,151053,244],[26260,73485,153178,65309,79607,128597,73787,27739,79948,44089],[45716,92886,117354,58394,60435,86107,165396,165913,44050],[107589,93709,62772,28756,36084,10405,21278,165910,44182],[21652,24652,62260,88299,93428,130074,28245,36000,107624,44183],[65093,73276,95252,132171,79441,81448,115769,92751,80122,44264],[59028,60436,132297,61955,62466,64756,24902,133711,160],[64581,28750,9813,121427,151594,11021,13519,28356,175],[65605,26344,115771,151118,21586,128596,6201,88666,201],[37445,133642,64616,9936,32071,10800,24390,86302,202]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b0Checked : colors3b0.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b1 : List (List Nat) := [[24724,26130,10055,81655,82133,132279,77906,12879,13390,44195],[93253,93945,137785,24808,26263,115750,107644,321],[137797,6465,128594,10448,107645,26262,13477,160294,44091],[93765,65310,137888,78071,45800,56850,44092],[137876,21736,56982,65268,107721,115772,44353],[130196,128530,10567,64637,151635,37536,10891,150613,196],[117396,64636,151099,115862,16492,10960,24157,36161,207],[137285,37620,130073,30218,65128,49710,152602,21075,208],[58516,56983,65780,107722,21831,137376,308],[27796,132115,60630,6307,81484,92885,90194,58898,64797,326],[66117,13126,14093,14888,134340,121552,133707,107695,327],[165445,150632,59031,93940,93434,45625,165947,44070],[165957,15490,36015,79097,93955,134222,59030,81113,107639,44197],[61076,132698,117305,11913,14979,6391,165436,73466,81990,44198],[60564,58373,26346,16651,15542,27718,137891,115863,44279]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b1Checked : colors3b1.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b2 : List (List Nat) := [[94277,65640,45889,165907,92380,62678,57066,93198,44281],[95301,65148,57064,5953,150588,165404,143417,79466,44282],[33795,90845,91728,133717,31028,88578,91359,34630,29323,64803],[132244,27880,92887,121425,121936,45731,164357,16490,17001,44161],[109125,15434,137258,52354,165416,91213,12333,78956,259],[143508,79365,15399,32392,92674,82169,130138,107014,44328],[130708,59112,109216,15686,95763,60417,81482,73818,285],[128660,90123,58600,26347,130139,73288,31751,73799,286],[151109,94452,32262,78893,64798,143420,95769,165916,44266],[90125,153097,33869,80675,61962,107222,123946,86611,92230,92746],[151621,21261,152667,32336,15465,24197,95988,164354,107716,280],[152645,11984,28868,10835,12368,107727,78421,36099,291],[153157,14031,15574,30856,107728,80974,28952,90707,37635,292],[132756,60648,164428,149524,49801,50312,51845,34602,44245],[149140,49885,149507,9894,79910,115877,107221,81991,6440,44330]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b2Checked : colors3b2.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b3 : List (List Nat) := [[149652,81958,115878,62762,52389,92231,130638,45864,44331],[137903,10937,37697,102958,121481,121992,115841,130250,61160],[65660,91210,52263,160771,27914,82167,95447,13603,132172],[128663,123982,121862,5901,21131,65661,164365,86618,137238,30916],[90126,21800,65821,45815,78073,28459,160844,81675,137739],[143526,151580,13957,51752,86088,92743,80490,16569,73977,103135],[66292,32013,109258,164361,49712,60547,56961,37684,12508],[34306,28980,143510,17145,49803,21319,164358,149128,57045],[109160,90699,81514,132699,132227,91138,31825,34118,121452],[103671,30339,51715,34061,92673,60546,31965,62597,61966],[132701,103637,121961,29196,132226,160362,15115,164433,81674],[28998,151144,93930,137391,124069,165897,21085,61078,50182],[121429,61079,79581,73997,150653,78854,51962,49671,143398],[78116,86285,148997,58588,92373,107019,90191,52522,62470,59114],[91659,29267,86101,30391,165900,151656,78628,34375,91216]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b3Checked : colors3b3.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b4 : List (List Nat) := [[59115,51927,123906,80653,81622,81145,14150,65143,164431],[152680,137355,109257,81447,80461,62083,151574,65283,15567],[12496,121940,15055,79430,79117,65655,34518,95783,52473],[151600,79405,91928,132680,160341,14923,164429,88333,165402],[66152,50396,164436,52438,62476,32525,58589,130710,30902,121901],[24872,66172,60631,130711,31046,33867,123599,88155,117338],[80935,34007,5725,78074,12615,165422,11882,10975,16456],[88845,151164,65822,50425,78928,80119,94250,123943,95753],[11079,11959,151165,164437,95789,78557,79440,91416,50224],[149010,149523,50341,16550,102950,115875,32043,80967,17078],[132758,32340,103426,79950,86762,88650,5740,26410,27915],[34434,16567,123523,78419,121483,26411,130118,80459,151645],[79068,143419,17081,149506,58504,132678,165894,62603,73962],[73994,29407,88790,21020,92744,57130,90638,77908,86534],[81992,57131,91356,88139,30289,61959,103125,130130,31829]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b4Checked : colors3b4.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b5 : List (List Nat) := [[103674,34573,73483,30429,90847,91145,65827,164363,12393],[149654,91142,15063,130636,21177,88653,31816,59178,134277],[149655,92167,121390,30283,130639,88067,59179,150542,107020],[152596,153107,95964,109231,80970,29464,64804,165398,86109],[151676,33864,123498,92750,15139,165386,78417,73307,14041],[151677,153133,79580,123978,30404,109264,95272,65315,123467],[160847,133646,90893,151660,132116,86608,30729,102917,65316],[96003,24861,88279,86814,80492,132170,12043,14009,65816,88842],[86612,130128,5817,11044,152701,123464,160361,34059,11997],[153192,90631,122064,13091,13866,121450,73309,65828,12554,109252],[137244,165927,153212,94467,73324,164435,86042,78896,80973],[153213,151124,160769,122021,133828,109263,149526,88157,137228],[50474,28999,123525,60712,61057,62681,27830,130185,149634],[91649,132187,107011,88143,133763,92427,73322,130578,16967],[90190,10020,28468,82189,58664,128641,93419,66334,62175,31827]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b5Checked : colors3b5.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b6 : List (List Nat) := [[81001,78384,66167,152651,30423,81478,95491,32011,151629],[30934,61224,91405,130129,149505,24249,79627,132186,121927],[91724,12068,30516,149018,90197,78931,66307,94425,91149],[88810,92748,14115,151159,32339,164364,134274,66328,73833],[33923,130689,86621,103638,143525,90325,91718,134146,160263],[66333,134218,51754,81004,160843,80651,150647,121904,90636],[102957,78919,91350,32554,152657,153113,15651,12580,86283],[16683,66340,160339,52266,79114,81187,31967,123469,133644],[134150,34009,32522,34382,92742,91729,62687,65304,30535],[88141,80426,133639,79071,107010,88647,32441,121392,160838],[81513,160302,79140,61141,82170,134326,103132,51929,90634],[82025,86239,92166,88281,52011,91862,132679,123981,152682,117431],[133769,86599,82028,107013,160304,91722,103159,62169,88331,160770],[92240,29401,62251,124089,134280,90703,149129,91657,103427],[91863,121939,86751,103161,151564,79652,107015,160840,90709,81162]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b6Checked : colors3b6.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b7 : List (List Nat) := [[160807,86794,88793,132278,90839,122041,107017,91730,92245],[92675,153168,91868,107021,121416,91220,160338,122038,165930,160808],[103639,92747,160873,148998,91869,107022,133713,134157,165424],[92241,133635,160846,107223,134224,123500,149121,137264,152622],[160839,92939,134153,107228,132737,91402,148999,92242,28970,130230],[92749,133765,94431,90904,152616,165418,124012,160262,92381,121527],[61226,130231,30940,107229,149635,90696,121529,149020,91207],[123577,149637,133771,160810,124086,165936,151671,107225,153162,160327],[152695,66339,30986,91219,160301,153127,103466,91915,160845],[78586,31000,91353,160337,92383,153193,132793,133709,80938],[92426,134221,102960,160876,149633,90841,133815,160336,165901],[153207,132790,91914,133715,102918,78442,160340,30475,34381],[92232,13610,80634,133817,134215,30488,92889,61227,107231],[103641,66173,29453,92938,32476,10027,160364,95453,90891],[109175,132791,33925,92243,91214,152586,88598,81409,121964]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b7Checked : colors3b7.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b8 : List (List Nat) := [[124034,134227,32583,132166,130184,26241,29510,34570,88669],[62477,92244,28487,58505,13099,80085,123395,59009,164430],[50315,10532,12966,27944,134329,16653,17194,28486,26325],[103463,132626,15626,143523,88595,61163,164422,62085,82187],[61162,160806,62594,92941,143489,78343,164355,32438,80121],[15174,92429,31881,13901,121510,49914,78444,29511,123471],[24086,150607,164424,143378,31883,10860,82186,123434,117339],[17004,149131,26408,78603,49830,31047,31927,78037,160326],[117411,30794,130761,91723,164423,51843,88084,34489,123575],[34486,90196,59176,24349,52226,88654,149142,90627,132097],[30800,91148,10538,164434,62600,49887,65795,50221,149017],[79465,133704,81623,164432,12470,52441,123975,17165,78559],[12103,124111,78932,14954,79626,9978,80163,80456,119],[109181,29317,30850,15031,93443,37551,86237,88349,91658],[52357,30534,17162,34091,81699,117430,34378,62684,57128]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b8Checked : colors3b8.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors3b9 : List (List Nat) := [[95813,160842,78382,64631,103673,78953,91653,34521,61964],[143511,57067,164359,62091,27831,95258,86044,86553,130053],[164362,60946,160328,27738,12424,78605,86748,33977,121995],[77909,164366,82026,165933,11822,32479,92165,80387,124009],[33871,103133,24333,165890,13932,95958,123432,152700,164353],[150652,102919,78408,80424,86251,134156,90392,117318,79442],[51878,33975,103464,95242,21215,62089,73451,94230,29261],[150597,160874,121351,107018,90701,79406,10324,103462,94256],[32327,36148,17061,59093,13638,123558,49963,80601,124037],[30345,149522,24141,134283,88136,90188,81110,103425,164426],[81165,34437,80463,64792,73821,50399,86099,134228,88086],[31929,24281,94220,62167,95278,28440,13050,149143,44267],[28239,95476,86023,165388,81483,103162,86797,11857,65149],[165390,132759,160261,107009,16634,86097,164427,32395,62173],[165379,109180,90705,29369,94236,80898,62473,80599,64771]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors3b9Checked : colors3b9.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def cs3 : List (List Nat) := colors3b0 ++ colors3b1 ++ colors3b2 ++ colors3b3 ++ colors3b4 ++ colors3b5 ++ colors3b6 ++ colors3b7 ++ colors3b8 ++ colors3b9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem checkedClasses3 : cs3.all (clique forb) = true := by
  simp only [cs3,List.all_append,colors3b0Checked,colors3b1Checked,colors3b2Checked,colors3b3Checked,colors3b4Checked,colors3b5Checked,colors3b6Checked,colors3b7Checked,colors3b8Checked,colors3b9Checked,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf3 : leaf dis forb X3 Y3 cs3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,checkedClasses3⟩,by decide⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b0 : List (List Nat) := [[16683,20053,49671,150145,31528,73288,88143,79581,157734,103125,57884,106010,121927,164433,34573],[34437,131785,53546,130231,30339,61955,133704,125057,63494,135681,27405,78931,160326,132701],[135304,103462,146562,160327,106514,91356,28239,130636,35112,64213,32989,92747,135865,152075,150029],[63625,81958,157714,106009,133717,163410,59906,135350,33795,106497,49448,160302,86239,92938],[44843,53544,164355,102950,21131,49801,64217,146056,146472,129096,160876,150149,163346,122551,35083],[17165,52011,92383,61966,133249,125111,35624,91213,135755,32392,131165,24390,64130,16651,137355],[16170,5817,34091,81699,80898,122550,78116,124492,131144,80492,33358,12043,108239,14150],[116330,60547,163333,92373,100370,122414,64129,81162,121392,123395,74310,132679,164426,73483,51238],[57862,63784,160839,124034,134224,160304,81674,62681,135297,91658,64003,17590,79117,89178],[30535,29992,152168,12496,109258,78928,123978,124522,15651,27226,25814,91145,22664,25355],[32905,82189,33867,20778,34489,107011,92748,9813,133771,61569,133204,134150,28952,62687],[143417,45889,117339,130073,132626,91649,124521,132116,17674,57481,32904,26696,14979,60712,51329],[150030,107221,64299,81447,89672,106516,14412,92750,53032,123946,15910,26807,33871,34886,50474],[33578,60630,25782,92380,62987,123906,34521,122956,121527,35398,62083,132171,30404,163843],[17675,131674,27739,146563,124089,32013,150152,82133,106710,92165,24281,23119,34891,132680,44330]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b0Checked : colors4b0.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b1 : List (List Nat) := [[146059,27207,32476,15031,88136,89618,90845,91350,34998,103427,131717,92230,123500,51499],[86042,11556,132678,31445,30940,50182,86612,87122,138888,74345,105989,21261,129718,146057],[90893,17004,30475,78442,80675,134839,124456,146565,32441,91718,123469,133639,107639,164430],[26923,16492,63113,132791,31751,124491,45864,157766,135683,91402,35541,134737,25926,52951,163860],[134736,26715,122474,62173,133205,135239,14632,33095,131714,20170,12879,16456,123009,35626,133763],[80459,148999,90638,31965,63701,164422,13957,157789,82186,146435,21177,145968,34999,123975],[90841,164423,132187,52226,160873,33977,63190,92885,103464,131606,88842,62085,59412,53377],[125033,30850,146434,34382,27944,58504,60202,61227,35597,59523,62977,31883,62470,106709,92381],[86618,78953,91138,120914,91728,28245,34602,57045,61453,122504,62603,61959,135251,30023,50909],[106205,32011,148997,107022,124998,57992,62597,20564,85717,129117,120961,63787,34375,79440,164435],[92673,150028,89813,145927,107231,92245,149522,16567,13610,16168,14009,35510,80463,135811,143398],[25289,33925,81990,92241,24652,87630,52737,88281,62678,92746,23339,33409,66339,107229],[52354,13638,23837,29401,81110,62477,16569,34486,106197,59926,60631,92675,59691,146561,59176],[151671,105990,5901,78919,78603,86814,160840,160341,86107,116921,134283,79626,88666,28756],[21831,29707,31361,10960,63197,15115,78417,32043,164432,135353,91914,108228,133646,132278]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b1Checked : colors4b1.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b2 : List (List Nat) := [[91405,152695,135757,82025,117338,130130,88595,160339,153127,33356,164363,80651,88157,124417],[151676,125034,116284,107015,132699,62091,90197,24141,74507,89163,135751,89869,165396,123471,160337],[133134,30345,36099,133765,12424,31000,29407,66167,21194,109264,78384,121995,153162,165900],[120917,149131,150019,163408,73276,87261,88647,57567,86088,160364,128530,164431,16085,17591],[33576,14041,80085,131075,103639,117354,123599,33035,89162,116807,125000,163842,60034,23241,34947],[29369,91862,150147,28868,116918,86099,148998,33493,107010,35594,87120,121940,128597,124599,31881],[12393,107017,150146,124490,11560,17478,50312,78932,81622,22097,63493,92232,78382,35627,145958],[64215,134661,73799,79068,123943,149506,17081,52438,120870,131662,133133,29323,61226,35400,135174],[157804,163353,6923,25163,163862,22710,129721,78605,153213,86794,91729,165402,64002,160262],[90190,73994,35595,150022,103133,32554,88141,160770,21075,90705,92244,53547,62169,92886],[66117,11079,11882,22794,17001,30534,121427,160336,62175,27915,58076,91869,92429,164429],[81187,134726,92243,164365,132186,10937,134326,66328,90634,27229,29261,88598,91868,107624],[152680,64131,138377,164878,30729,95763,150021,37536,86237,149526,106711,90636,131257,149020],[11044,29317,121862,130185,58588,79114,89867,33975,57130,50399,32583,150023,57372,77909],[145926,130578,132166,81992,89693,11346,130129,87306,32340,78421,6839,117353,57128,58373,115769]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b2Checked : colors4b2.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b3 : List (List Nat) := [[26410,160338,92426,149507,89179,163933,157753,21020,124598,27321,134222,129207,132297,149129],[92889,117431,61224,63495,164353,149010,124546,116409,122449,123523,92427,135809,163930,44070],[26891,31825,32950,87765,89671,17194,35457,91216,31046,34007,107009,52357,63272,132170],[131273,64001,146474,32327,135754,34630,163398,50315,81004,164364,27830,149523,59093,88790],[90194,50396,62772,91653,102919,62167,88333,80967,32339,61653,30488,64771,31829,60121],[87260,105991,33064,160844,62473,133715,35031,91659,52441,26893,49281,79405,150153,163399],[150632,152602,14031,107695,30516,80973,24349,51715,37635,61964,94230,91928,64803,151635],[109263,124547,151164,86608,92749,65827,81482,88155,78956,130638,74330,163859,122450,91657],[160838,163931,32438,81675,80601,51845,135863,15055,135249,150026,107222,52866,115750,51413],[152645,13866,95753,91210,12068,79465,78896,102917,51927,151564,15399,29976,93955,138927],[89089,92674,135810,64296,160261,160808,82187,122038,165927,26717,131149,26130,130138,25866],[50824,60546,63284,63711,163910,57881,60037,131766,34570,149121,31531,129616,135351,136717,150025],[130118,134786,20807,109160,149128,22618,50221,10891,163911,12470,125113,85588,86611,129031],[133199,133635,14923,134838,134277,10448,108719,91214,24902,138882,13007,65143,22855,308],[149637,146470,92166,107223,34890,52263,79950,62251,33869,81991,24872,130689,51498,134667]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b3Checked : colors4b3.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b4 : List (List Nat) := [[109125,66340,92240,134218,121481,164362,153133,163421,116332,166420,73833,74331,163915,160810],[63107,90839,122958,135862,28998,32522,128594,90126,133316,150018,20267,50984,52522,49365,135307],[143378,89691,92887,132793,106515,135175,160294,25690,34306,88669,146433,135756,78854,59178],[164359,25730,86109,24249,22553,87307,91863,25271,88793,108136,95476,65304,44865,89108],[152700,59607,44604,62089,157768,163841,160263,163356,14093,31927,72917,92939,149635,131151],[106713,53461,117305,157767,74506,165422,80935,81483,121416,160771,50693,134787,163334,89107],[150613,165930,73324,106207,166446,93755,107225,164902,59414,94452,137376,64616,163411,165436],[166425,129672,152189,49190,77906,86748,129109,135173,151053,165894,58898,61454,163918],[151621,100411,81513,135752,124111,59923,106499,164358,131163,87130,86285,131658,138260,152682],[4929,72742,27914,13099,23325,10055,115841,26325,80490,123577,24157,6747,163912,34059],[15686,79948,81113,109175,131203,151660,153107,90904,65309,138280,95491,73322,164427,81623],[129050,107014,33579,77908,90191,73997,117318,135240,86283,88653,160843,89354,44050],[134852,134329,116841,121901,160328,164354,17162,123575,129629,34946,50908,160807,130139,44161],[100565,103638,24333,31967,90699,78444,107013,80426,92231,11822,49451,150155,62684,94256],[134792,90701,30022,133815,23630,123087,88578,124037,163412,164877,132097,151656,33359]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b4Checked : colors4b4.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b5 : List (List Nat) := [[128596,31559,163400,12508,108157,28468,32951,34892,58505,78037,90123,11021,21790,79441],[152596,29380,122473,150647,107727,91219,73836,87326,79140,33864,86621,160842,151574,164437],[33034,10027,10324,23366,28440,58664,10975,31816,27434,32262,56961,36148,129738,286],[29267,64797,120916,121904,134157,30289,121429,151159,151580,136206,150607,28356,36527,202],[121552,10532,164434,78559,15626,80424,134215,121961,80938,81478,77862,138797,79580,119],[32988,143489,22042,145965,25219,6762,26411,73821,131769,116296,129107,7350,32525,135238],[160340,45625,143420,61141,132790,102918,34817,121992,52775,89866,149633,165404,11913,32773],[122918,115730,16171,26809,135759,16490,10538,13519,103637,131655,92941,5740,81001,23878],[150597,66292,109257,131147,133713,121450,57370,22107,121939,22730,73309,137244,138286],[15542,7258,10020,26241,87110,81484,29453,164424,88331,116844,157802,32336,35511],[5953,17078,31047,32395,21278,64298,91915,129626,132279,91207,25414,59525,78408,80461],[90196,21215,29492,106204,91353,28174,22237,62762,59179,59395,25885,63191,90631,244],[5441,29511,64631,21085,121040,107716,80974,82028,121529,79652,124086,50224,129620],[53286,103135,86797,63627,15574,31530,124486,89355,90696,92242,133817,13932,134146,22199],[160361,157786,163354,135248,91723,62466,150017,79071,13390,31929,125110,34381,80387,44245]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b5Checked : colors4b5.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b6 : List (List Nat) := [[102957,151677,16653,34009,165416,123464,86097,79430,122505,30218,31317,129163,92743,32479],[108613,151099,152121,25674,30800,58393,22814,62985,166419,65268,79442,89164],[15139,81165,88861,122959,165379,131205,166401,72722,25179,89158,132226,74346,80456,153212],[60436,146049,61739,64133,28486,78557,11959,57483,90627,129209,52867,166410,22748,32838],[29892,14115,24861,63786,80599,27402,133198,34434,90707,92742,27831,103425,49963,132227],[31028,133709,65655,108752,91149,164875,86553,123982,137903,135250,164428,165933,153193,134280],[86302,116826,12368,131661,87065,78419,122041,116407,122438,64637,107722,106012,164436,7434],[30423,62981,88067,85589,58394,22302,58079,86023,36596,129226,93198,136352,145966,44331],[93253,164923,151144,64792,129052,160847,134666,95278,107680,102960,135253,94220],[49885,133644,12615,160874,31314,79627,129619,121964,121351,164357,16001,80653,131255,35399],[133711,34378,22283,108648,62600,32848,134657,31316,134227,11591,34118,37172,280],[95301,138371,7489,132115,65148,108192,82026,152667,89373,100409,94250,166439],[137797,94964,152140,143419,81409,63106,121390,78893,85586,122373,138266,108663,138777],[130761,117430,87570,74297,152146,165907,79910,160769,149524,88139,73818,72764,108156],[164921,95789,153207,49712,151594,94979,65316,123432,62986,95252,29196,175]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b6Checked : colors4b6.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b7 : List (List Nat) := [[133196,33606,134731,28685,51496,24197,34518,10567,30004,37551,25801,65315,207],[138309,66172,152657,137228,138791,133828,134153,21706,107728,62260,86556,37108],[152188,153113,149018,165386,165947,60417,166457,56850,164924,95988,131586,160],[129115,128641,30902,65822,21586,130053,37024,108740,134732,22343,153192,6201,122064,165913],[109180,35513,80970,132172,35142,135813,121936,135305,163919,87121,164361,123498,131677,157787],[37445,66173,63196,121483,91359,109252,87066,130184,50733,61962,129564,327],[94277,95958,25108,109216,13091,81448,36660,150652,87837,134221,95242,65816],[153157,89670,163409,160362,87628,73787,89302,151118,165398,165890,149505,160845,44089],[30283,152622,14627,14888,29772,30794,15465,136367,152183,79951,37123,65828,108233],[130230,166411,65640,108704,88650,45115,134274,157801,94236,146471,60435,163916,129542],[85522,89690,145925,149017,57565,115772,92744,103132,132737,58154,135252,22218,28459,44328],[165957,150653,125036,160846,87045,106002,152586,64756,157756,10835,134228,57351,116829],[93709,150027,60946,100390,51929,103463,61738,90847,64214,86599,163335,63708,135682,106518],[137285,136763,37185,65660,24777,108751,93940,129561,131603,138761,30916],[65093,134340,133707,32071,20682,61748,130639,133202,36512,108240,326]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b7Checked : colors4b7.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b8 : List (List Nat) := [[107589,150542,94467,123981,72763,91220,5725,151600,25373,291],[108101,152651,91724,90709,30391,165390,107019,166426,51843,50825,79466,259],[136261,93428,92751,160806,88084,163858,163413,62476,138250,165910,165383,137739,64636],[153097,129105,65661,29778,128714,130128,23753,129607,30986,151124,20766,36000,157755],[136773,24265,107020,59009,106498,62594,25619,88654,36084,45354,88086,103466,137349],[90125,22608,34061,134730,28999,21800,66152,37684,88349,30934,107721,31827,15174],[36933,133131,15490,28970,134665,11984,26408,108746,90392,14662,20295,65821],[35909,4907,5418,151165,13603,64804,115771,124623,208],[61736,49803,86101,165388,91142,90325,28487,89303,103641,30429,90703,79365,65283],[95453,59609,51752,136252,131094,134156,61057,22153,165916,57995,137888,36161],[64581,9936,45377,165936,121452,49887,123434,151645,108207,44092],[165445,87131,164882,65780,94777,12333,138415,108669,124455,165897],[164933,95769,138912,133642,86534,95258,166405,86044,37620,165424,65149],[25303,14954,58589,27318,27718,108234,50734,21319,11857,73307,57131,65310,44353],[152133,66334,78628,109231,130074,17514,166445,116315,11472,121425,124009,122448,123467]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b8Checked : colors4b8.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors4b9 : List (List Nat) := [[13126,91730,94425,13901,108151,6465,150588,80163,81514,93443,95272,285],[163419,28750,164366,95964,30856,88845,86751,91148,90891,129675,91722,20254,104],[138400,24086,138771,96003,36673,131092,15567,88279,137258,166440,124],[151109,151629,15434,122413,153178,12580,10860,14543,36015,91416,66307,196],[166469,95447,51754,137391,78343,129161,36611,100412,11997,107645,10800],[95813,66333,12554,94431,109181,49710,52266,136879,137264,52776,321],[36421,65128,79406,61451,134793,15063,122576,12103,152616,29464,63709,107018],[93765,136864,37697,160301,95783,165418,72761,125],[65605,108745,28980,163914,94731,107021,153168,32850,90188,60118,35082,166409],[138821,65795,6977,132698,7273,116795,130250,137785,152701,201],[52950,107228,133769,63617,134738,165901,123525,102958,16967,135750,17513,124966,63112,103426],[94789,37039,6440,107644,5179,85790,93244,292],[23850,64798,87631,116317,163418,137238,163917,4668,124012,73485,108668,44091],[69],[29510,135758,17704,27738,33923,149634,35030,124999,57643,32849,49450,92167,63624]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors4b9Checked : colors4b9.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def cs4 : List (List Nat) := colors4b0 ++ colors4b1 ++ colors4b2 ++ colors4b3 ++ colors4b4 ++ colors4b5 ++ colors4b6 ++ colors4b7 ++ colors4b8 ++ colors4b9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem checkedClasses4 : cs4.all (clique forb) = true := by
  simp only [cs4,List.all_append,colors4b0Checked,colors4b1Checked,colors4b2Checked,colors4b3Checked,colors4b4Checked,colors4b5Checked,colors4b6Checked,colors4b7Checked,colors4b8Checked,colors4b9Checked,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf4 : leaf dis forb X4 Y4 cs4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,checkedClasses4⟩,by decide⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b0 : List (List Nat) := [[69],[64581,20295,93198,164893,23119,20714,165404,21225,160],[65093,10055,93228,164911,12879,11511,165422,12022,175],[15434,64771,25928,153168,4817,180],[107589,20296,28239,136206,20620,21131,23325,244],[108101,10057,136236,150607,11311,11822,28347,259],[25674,107680,5449,153193,136727,5781,264],[35909,64616,4936,5369,107722,13129,5880,35142,327],[36421,64631,107728,34630,10567,28459,15689,328],[36933,25730,64636,26346,107729,20807,329],[37445,25814,21319,95453,137238,22163,30856,104],[30794,36000,137355,93428,93709,10975,136844,119],[93253,36015,4907,136327,5179,164882,5690,165393,124],[93765,165398,145967,94747,164868,150652,4858,20193,181],[136261,20267,136733,107624,137244,11072,4929,20794,265]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b0Checked : colors6b0.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b1 : List (List Nat) := [[94277,165379,6887,36020,136252,4843,10916,21141,125],[36084,65143,107695,4937,11079,10405,20053,9778,326],[136773,36099,137274,23064,5841,5354,65148,4668,202],[137285,36104,5285,150588,4759,20170,64637,20509,208],[137797,36596,19998,11913,22042,65149,21726,9936,209],[94789,30934,36512,10020,11402,11997,107639,286],[95301,15574,36527,4901,6391,6818,107644,292],[150597,108234,93443,36532,95272,21531,94777,20766,293],[138309,137228,15490,153097,36611,10448,196],[153157,136352,36616,6201,6712,64798,21194,201],[153162,30850,37024,137739,136717,25746,64756,207],[34378,15465,25690,31559,36148,107716,10569,21320,280],[34890,34306,15399,30800,5448,36153,107721,21831,285],[93448,37039,93755,25830,94230,108136,28440,5960,291],[64776,107700,34381,32071,11081,10324,21832,13099,308]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b1Checked : colors6b1.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b2 : List (List Nat) := [[65268,108192,34891,26440,22343,21642,5961,28431,313],[11591,10027,65283,108207,34892,15979,95478,11938,319],[23368,6951,6328,65288,12103,95463,93434,108212,314],[108151,136367,4795,6292,64777,20282,13126,5441,320],[136372,108156,9915,136753,21652,65289,94767,11427,321],[164933,37044,137866,93940,21736,143525,10380,94967,107645],[165445,37108,94731,164872,143415,149017,153107,107701,93719],[6984,21800,6307,108213,15686,31047,153178,37123,10960],[23227,136864,94952,12844,136216,37128,108157,64805,5329],[93955,94761,37536,30729,65310,108240,164914,153133,138286],[37551,6985,25926,153143,15521,108241,65316,138260,93960],[94452,93725,25619,153127,107727,13091,65317,164878,37556],[37620,34434,10891,15605,64792,136879,108228,28468,153207],[37635,34518,30940,21215,35111,64797,108233,16201,26952],[23339,153192,34946,6762,37640,95252,64803,136884,108239]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b2Checked : colors6b2.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b3 : List (List Nat) := [[92746,15654,34999,65304,103134,138280,160809,31825,164432],[135754,164437,61139,93208,163935,26383,34522,31956,105992],[160842,35026,92884,65315,11346,6902,95278,11857,22107],[163914,95242,143420,21020,94266,65309,165406,153113,164891],[164426,16655,94250,22237,150632,102958,95447,26641,9953],[11486,136333,94467,10048,36021,13007,150647,93739,93419],[20254,93920,20564,36105,94236,137376,163864,25885,136854],[164902,94472,165383,36533,153212,100408,160808,93745,137749],[165388,36617,137391,138377,136343,65128,94741,95258,150542],[94964,164888,20704,93409,150653,143378,11371,37045,137755],[93930,37129,25894,137396,160807,16037,5214,15651,100388],[37557,94979,92886,138250,100598,165418,31965,148997,102960],[95288,150552,21790,164875,20203,137888,37641,138387,94256],[94984,137903,36159,93403,136747,4774,143419,93945,150572],[137908,23311,20109,95476,28174,64804,11584,36660,22218]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b3Checked : colors6b3.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b4 : List (List Nat) := [[138400,137264,36665,164363,165396,9869,28295,94431,164908],[137365,95496,94456,93214,12096,36671,165386,138415,153213],[138420,63709,136222,37172,106011,137876,102957,93449,164877],[26130,34382,26923,60928,16713,15542,34886,37177,146081],[145965,5740,100407,103132,16456,30986,37183,149138,15945],[63488,137775,135810,12966,21772,35032,31881,10510,37684],[95491,137785,136373,21306,37689,146057,11984,61075,94942],[11882,6865,149018,53411,37695,21706,100582,10800,34486],[63628,5306,36154,26773,103160,94441,10835,21278,16548],[102912,93961,26859,36160,100410,137380,94425,138266,93244],[100352,137769,138402,16550,53374,61074,16056,36161,6437],[149000,36666,143522,145966,34948,12935,10538,11049,31531],[145920,22097,20119,6839,136885,36672,26260,149019,5929],[143360,9838,16512,20666,10349,21177,137397,36673,6353],[26411,60943,31370,63614,9894,37178,16121,102959,6923]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b4Checked : colors6b4.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b5 : List (List Nat) := [[20574,20063,21085,5413,137909,37184,11556,106216,94473],[138421,94985,23353,61076,100412,21596,37185,164885,137860],[20808,9813,23275,12043,6949,106217,37690,21289,95497],[16001,5925,146047,53460,37696,92889,12071,31967,21688],[53283,26344,37697,163859,11021,143509,5865,61159,149020],[148999,92672,31931,35000,20778,16085,106206,21586,23135],[16171,135680,164436,26752,11532,31456,31046,63698,92938],[164361,26296,31454,160768,15981,53375,21261,22199,15626],[26241,163840,100583,160875,61054,94936,165400,16038,28379],[164352,163855,61140,6412,92888,160873,149118,53286,16571],[92751,100369,105989,61222,4879,16632,16170,135815,34570],[164913,135759,160804,93914,92891,143376,31419,148998,26206],[22311,12068,135755,31503,35082,28356,63626,92941,16569],[160847,63615,165424,102920,164894,149007,150613,164433,26207],[163919,31314,34489,100564,32015,26263,143486,160877,63494]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b5Checked : colors6b5.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b6 : List (List Nat) := [[164431,53285,143375,136242,165416,26347,135808,16494,28301],[164907,92673,136838,100390,53377,145925,165434,28385,106208],[92674,164358,149008,16058,34601,163930,146046,135812,106194],[92748,160811,105999,16122,149119,164923,145956,31317,135814],[23241,92747,16168,31457,135806,60946,163932,16567,165420],[22302,135867,25801,30916,160843,16140,16653,100562,150578],[25913,31000,13119,61223,16651,92749,53493,135811,35084],[31028,15567,92750,106214,16679,35112,16142,143487,53546],[15679,135681,16681,63699,100387,34574,53409,26380,35083],[53547,135682,102917,63624,100367,26382,34573,61077,26891],[135756,61227,26893,160805,143524,163860,26298,103122,150558],[135757,143395,5953,103123,92943,26807,34602,26408,106000],[135758,143396,146056,26919,92885,53542,102918,163856,160878],[160769,163861,164362,26809,31416,135862,100563,63495,145957],[63787,143397,160770,31927,165426,92887,145928,53494,31418]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b6Checked : colors6b6.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b7 : List (List Nat) := [[160844,31929,135809,63496,31500,21818,146083,53461,106001],[160845,26921,100600,164359,31885,61057,53410,31502,102962],[160846,103124,100370,61056,53413,32011,92940,135813,31528],[53412,61078,100409,164360,106204,163841,102948,63616,92942],[149010,61141,106205,102949,165436,63627,146082,163842,164435],[32039,163915,63617,23191,61161,106010,26715,22330,143508],[6465,163916,92939,143488,61162,135863,100389,31530,150623],[163917,102950,146048,143416,32041,63701,100585,106012,149139],[163918,31373,164357,63700,106013,92890,149120,143398,61158],[106215,145958,53495,100411,143507,61224,164353,31969,149128],[100586,143510,61225,53496,149129,63711,164354,145968,106014],[164427,145969,163858,164905,149121,63712,135864,100565,26775],[28486,164428,143489,146058,13050,135865,16596,103125,160812],[164429,31883,92882,146049,60945,11000,26717,103133,160874],[164430,53284,103135,160876,20750,136869,135807,146059,100368]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b7Checked : colors6b7.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b8 : List (List Nat) := [[146060,149140,103136,143418,92675,106218,26410,63782,53497],[143521,100597,145927,106196,149141,61226,92676,163862,165402],[100599,143523,163863,145926,6251,164924,135683,106197,149142],[100601,149021,106207,53544,136763,63629,135684,146084,61079],[106209,103157,149130,34598,63783,160771,146085,164364,9999],[149131,63784,106219,160772,164366,145970,143377,16059,103158],[149132,146086,35110,63785,163843,26299,106195,103159,164434],[53545,63713,143511,103161,61163,146061,163844,164921,34817],[164355,135866,163931,102947,143526,10860,149133,92883,137258],[163933,63493,31316,165390,100587,106009,164356,31872,149143],[143506,92742,150638,100602,164887,160810,163934,105991],[148992,63786,53414,92743,26811,26262,103137,6376,22247],[26857,53498,20630,34375,26325,12105,30902,11448,135750],[26895,31827,149022,135751,16546,26185,23366,6747,136358],[6473,145955,160838,165432,26836,106002,9978,16630,15910]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b8Checked : colors6b8.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors6b9 : List (List Nat) := [[5270,12987,16035,16492,31445,11044,53543,26696,160839],[163910,5901,16490,137349,6803,165413,22153,149009,34947],[63708,32013,163911,34490,94220,13019,138371,5796,16634],[16119,31829,164422,53459,102961,23259,5390,12910,31361],[53248,60944,164423,10464,34998,63710,5817,34521,20155],[16143,105984,160803,26204,92744,10489,28245,31240],[31816,35031,6472,26855,34431,53458,11593,92745,25782],[22344,102919,100584,135752,16683,11560,31014,34942],[5229,11472,135753,31372,160806,10289,103162,137891],[160840,93234,26719,4718,61160,138296,143417,31751],[32043,16421,160841,5725,163857,26771,34437,21075],[6977,28487,53376,63625,163912,11959,10937,25866],[164365,15982,61055,4703,6236,163913,22283,10532],[35030,61138,20239,23175,10426,31305,164424,34438],[5418,20682,10560,34515,105990,6440,164425,13071]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors6b9Checked : colors6b9.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def cs6 : List (List Nat) := colors6b0 ++ colors6b1 ++ colors6b2 ++ colors6b3 ++ colors6b4 ++ colors6b5 ++ colors6b6 ++ colors6b7 ++ colors6b8 ++ colors6b9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem checkedClasses6 : cs6.all (clique forb) = true := by
  simp only [cs6,List.all_append,colors6b0Checked,colors6b1Checked,colors6b2Checked,colors6b3Checked,colors6b4Checked,colors6b5Checked,colors6b6Checked,colors6b7Checked,colors6b8Checked,colors6b9Checked,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf6 : leaf dis forb X6 Y6 cs6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,checkedClasses6⟩,by decide⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b0 : List (List Nat) := [[92370,64128,135352,163401,166409,165924,81957,146476,164875,143377,107010,165426],[100564,105992,34598,63617,82188,149505,16056,124998,23339,27943,26696,143378],[106014,103428,107017,27405,135808,6412,16171,17702,63700,32011,92745,160292],[143360,61223,64003,17443,103465,31816,157767,33035,135866,163334,26383,82131],[160256,163358,12987,16001,160772,17166,15031,27832,31559,149630,135353,35540],[100352,105990,102960,92427,33576,34817,160328,92676,31929,135295,34602,63783],[160840,157754,26895,82190,164359,146046,33466,34431,125111,27858,64212,89618,149507],[157768,92165,164355,150142,149521,32467,82132,21688,32950,63787,125115,160303],[157711,61054,63494,106009,102947,125001,164356,27916,4879,31502,17023,89812],[81920,53547,125055,17162,164907,163343,166455,143418,165894,160263,163843],[106197,32013,33795,53546,16140,89670,163336,102949,143487,64004,12554,132792],[100563,163346,106500,157732,32525,63614,9999,26891,33034,35401,92167,102961],[124928,160769,103637,82191,164357,16571,27318,106001,100410,33409,34942,53545],[163864,63493,160293,21177,34570,92672,106000,31872,53374,33036,135354,33551],[12103,33062,9915,28486,132680,16653,145927,17107,92373,33578,53376]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b0Checked : colors7b0.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b1 : List (List Nat) := [[145920,64001,160812,164366,53459,60944,10426,27402,92742,135864,27663,31503],[105989,27944,21289,26923,7434,150143,63786,163856,16142,92743,132795,106707,145955],[34601,157712,163841,16596,5306,16085,64126,32951,92231,135355,106195,160804],[92940,149519,150029,143396,22822,16679,32952,33579,163399,34489,135297,63699],[102917,63782,160327,160771,26382,103636,15626,34999,105999,132735,34573,82187],[106496,89671,16059,33284,107016,135806,16681,146470,24872,23850,35622],[89813,64129,135751,165396,100390,107009,160811,149010,153107,164885,92166,166435],[89600,81956,146561,149527,125114,143415,92675,145928,27942,27152,32043,35626],[63488,160301,107019,60943,100389,163844,26752,23822,26380,27914,81991,135862],[64297,146473,160839,163345,163862,149631,89811,63495,17078,143397,33467,35511],[157696,163335,34490,132791,15115,103425,35084,92943,149120,16683,63701],[135680,124963,32522,135173,32978,5390,149520,10027,34089,11560,27976,35541],[146558,143419,160264,164354,149009,64210,17081,17591,23227,31445,35400,160805],[146049,150018,64294,22199,17592,135752,81958,160261,92372,60945,26299,32441],[36527,24902,25383,28431,28999,20766,108136,66292,13129,7496,21800]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b1Checked : colors7b1.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b2 : List (List Nat) := [[94467,66152,151610,37697,143416,93739,146471,165907,93234,108207,149524,165402],[150016,143376,149017,145966,26836,61138,12470,17478,31418,35399,160806],[149118,53285,146434,20666,33548,150030,27718,124999,35539,102920,26921,106512],[92942,148997,63698,89615,163842,149633,150028,16567,17082,35512,103462,160329],[163840,132737,61139,89870,166456,100412,150024,163354,165400,164893,124964],[135168,132626,100562,106010,61222,160294,30986,29453,32526,106498,26408,35595],[103634,105991,106519,135238,107021,16168,35111,92941,146047,35625,132623,135682,160291],[152111,94985,150025,36512,138286,107716,160306,136222,164877,165936,65661],[4901,33920,6440,164425,135809,124965,157714,17618,106709,25866,64298,35598],[132608,143420,149018,163861,160262,33493,92371,64295,17590,33977,135681,146469],[148992,149526,150027,14520,6839,33353,132678,32550,35538,92674,103459,34091],[102912,107011,103464,106513,12071,35110,61056,16967,135750,24333,35599],[89810,92168,150145,143375,149022,17704,61225,14009,35515,102948,103427,163911],[146432,145965,149522,148998,150026,27347,30391,103122,89672,35112,132793,35627],[21320,151144,94473,23353,36000,150558,5925,109258,14115,64804,165910]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b2Checked : colors7b2.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b3 : List (List Nat) := [[6437,153213,149019,152632,164924,65801,95753,166447,151574,181],[109181,153133,166421,151564,164878,37557,107018,24086,94964,65315,152616],[34061,149121,150017,107221,145957,7462,135239,92428,17194,53544,27831,106514],[26241,12105,15174,25289,30535,22302,106706,160838,89866,27774,17193,63616,135865],[61140,106012,163398,160770,164361,17165,89868,135807,143395,26811,106516,145926],[20750,21831,20155,152189,93449,66341,136352,6865,36160,108240,23837],[100367,31305,11049,64211,20239,89869,148999,17703,163400,103461,146560,135350],[26807,53461,100408,102919,164422,125057,163344,33550,35594,146435,163859],[103424,106002,100407,102958,135176,14604,17675,26893,143489,132681,61226,92430],[14543,36104,65143,34630,13071,15143,107695,20807,29976,6473,9936,27464],[93960,94266,151159,108725,7461,65827,136763,106515,37689,157751,165913,93214],[94277,93244,95278,15651,31000,65828,11072,136367,37185,109175,165933],[125000,92939,165390,157755,150144,53460,163855,136747,164358,164905,165927,166440],[151676,166445,102962,151069,165930,103468,136206,164921,165386,107701,259],[36933,152188,65821,30916,108745,102957,103463,153097,166411,13355,136717]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b3Checked : colors7b3.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b4 : List (List Nat) := [[17190,34306,32262,16512,5448,26325,35328,22855,23878,89616,33064],[138309,137775,136242,109252,96008,14143,31028,37696,166439,64637,107020],[146468,82130,89617,106499,107014,149119,31530,145970,34087,53542,164423,132790],[149632,29992,163913,92883,32442,16143,7350,135863,100388,33063,64299,149000],[107013,106708,106011,102950,15945,164424,35082,135296,13582,92429,27263,53543],[16713,32015,149504,135241,15654,92882,107015,160803,26641,34574,35624],[94984,64798,107700,137244,36666,152168,149528,93709,107022,165406,149021],[60946,163912,89867,31927,32327,163356,35000,35457,166405,107008,16421,146467],[60928,81992,163333,164353,17534,5817,143398,31931,15542,35514,16932],[33464,135240,12582,163353,106194,61055,124966,160305,35083,35597,150019],[92160,92673,16058,22311,32894,29481,164362,34486,35456,103460,149007],[14121,11591,28942,29492,30902,138415,15567,153207,65283,36665,108752],[5961,4795,66173,13126,137396,108233,95496,11584,30516,25416,36159],[66117,138933,109263,94220,95763,15167,36672,157752,160302,138266],[12617,11532,12043,13638,137391,64631,93955,21306,25913,109265,308]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b4Checked : colors7b4.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b5 : List (List Nat) := [[132624,27915,106196,89871,106520,32773,26410,32041,164352,35455,100387],[163328,16651,82133,28858,24760,31531,64127,35510,107012,145958],[94452,95252,15399,25355,109180,22343,65309,137888,28980,12608,37690],[93428,36161,64797,151594,136373,107639,145969,146475,165901,95288,165420],[160768,102959,26411,32383,100368,132736,21772,53458,164360,34059,92938],[152133,151089,37039,153143,7377,24777,25619,107722,94472,21790,66340],[151621,20170,20509,151099,36596,12068,65304,108241,93198,137397,166426],[157733,34515,100565,30475,63784,163910,27830,92431,143486,163355,125113,106497],[165445,37123,65640,149525,94761,166425,5179,108724,103467,165904,100409],[146048,150020,149008,32838,92885,81955,24361,61227,22710,102918,16456,132679,27434],[37445,32583,29196,10448,34118,30488,65655,108239,14665,328],[165957,150588,96003,95272,165393,143417,164891,166401,65148,180],[93443,23311,37183,150647,24349,108212,11081,20254,13610,293],[165946,36533,108151,157753,136216,165416,160809,152085,164913,166419,65289],[105984,106518,145956,33979,25894,32554,92230,146433,6951,31528,35454]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b5Checked : colors7b5.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b6 : List (List Nat) := [[11079,10289,5960,20778,22730,37641,24390,29464,64616,165404,108213],[109125,22856,22042,15686,23325,25271,24249,37640,10569,280],[23880,93448,153192,108719,37177,94741,21278,64805,106013,151053],[93253,37695,151580,160808,15139,93755,65316,163860,165432,151164,109236],[151063,153113,36617,14627,66333,11472,25928,4817,136372,108669],[166469,93208,164902,138420,36099,164364,160304,165418,165931,119],[26185,135294,135684,64296,21261,107219,53286,17674,27406,92232,33975,163857],[151109,151600,22553,136864,138797,23241,29892,36084,66334,108746],[20295,163357,17676,10510,27207,89673,29369,125056,135174,34004,61141,15910],[137797,136753,138777,94979,4929,24377,36671,13007,164888,124],[4937,10567,157734,27321,11448,35026,103125,34063,92233,31361,53375,135351],[53248,34886,82189,149506,146472,23738,31416,35513,100370,164868,150021,160841],[149508,150022,63785,53283,31419,26809,26130,157766,32438,92884,6328,132734],[108613,65288,13119,7489,33095,31046,13498,37184,22344,25373,11593],[136773,137739,152695,164914,103466,7223,12333,107727,36154,165424,65800]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b6Checked : colors7b6.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b7 : List (List Nat) := [[160326,27322,103124,33864,125112,103426,31500,63615,132625,11021,82186],[95301,95789,108157,14377,94777,25885,65829,13631,137908,321],[138807,64636,137376,108751,96009,28685,136733,20282,28468,313],[25801,12615,15679,7497,103635,34375,32039,61224,29964,26298,81990,125054],[6984,136252,138421,137785,36148,150653,4907,66312,24265,30404,202],[37551,25414,138771,29380,109160,152586,66307,21020,165398],[37045,5418,64776,107644,17737,26952,6465,33606,14031,23753,327],[15177,138927,137258,108156,29511,138250,65795,6353,22330,320],[32553,26919,31751,26296,31240,22794,17225,64000,35398,326],[146559,135867,107220,81993,135175,145967,20267,16170,27433,35623,164882,100369],[165422,37128,164363,94747,95783,166415,163863,165917,164908,138912,104],[93765,109216,137238,30729,138791,10048,21818,37172,164911,66167],[108101,16201,9778,6472,11311,137769,66313,10560,30022,319],[95497,23064,93228,94250,137909,37684,6949,138260,152700,66339,14655,107729],[64581,12844,36015,4668,13519,14093,5841,31047,20296,208]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b7Checked : colors7b7.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b8 : List (List Nat) := [[107589,5441,5690,10055,28998,95491,25401,10937,65822,314],[138932,12096,36105,65149,14662,23368,137749,22842,196],[150597,152596,24861,65780,36532,6201,22218,108740,166427],[95988,150572,95258,151165,13866,37556,94230,5413,13091,109264,285],[153157,164887,145968,152075,14888,166420,64771,146474,165900,175],[152645,36616,65317,152091,138400,136236,28868,28174,12496,207],[94789,95799,36673,151677,109237,30218,152622,12580,28440,291],[107218,61057,125110,135683,106511,10538,16655,27430,53284,157769,35596,150023],[5953,136884,137755,138761,107728,164923,165916,6712,152701,165436,264],[28970,20808,25782,24844,23865,150632,37024,136727,108234,95476,64803],[164933,94236,165383,153127,166410,93961,165890,65660,160],[152680,152105,150578,21194,93940,37536,10532,108228,28952,65310],[92744,163858,157731,53377,145925,64002,160807,16569,132794,103123,165434,164365],[65093,21319,26440,22283,23366,28356,107680,36153,19998,329],[36421,30023,21832,30503,107624,6985,14150,28459,292]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b8Checked : colors7b8.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def colors7b9 : List (List Nat) := [[138821,137274,108753,166457,151656,100411,165911,138280,265],[11959,29510,37635,95242,11044,107645,13603,66328,136879,160810,94256],[93719,95769,20794,21531,30004,24889,37108,65128,94767,108192],[35909,13641,4936,5929,66172,21706,35142,13099,28487,201],[137285,151671,64756,107721,23575,36660,157756,150552,5329,93725],[143488,149020,31956,157713,29880,63496,34998,146436,64213,28347,135753,92426],[37129,14632,153212,65816,5449,152121,11984,15055,109231,24904],[152183,152602,10020,64792,136885,137264,36611,150542,20682,209],[65605,37178,151083,24597,149523,29707,15689,165897,108704,166441],[6923,5901,150652,109257,11822,22814,64777,25926,165943,36021],[95813,94731,36020,108648,93745,6977,11556,286],[10057,164894,10800,166446,165413,137903,165937,37620,125],[136261,137228,165947,25108,138296,165379,108668,106517,164872,244],[69],[37044,30534,31014,14153,10960,108663,24392,65268,32071,165388]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colors7b9Checked : colors7b9.all (clique forb) = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def cs7 : List (List Nat) := colors7b0 ++ colors7b1 ++ colors7b2 ++ colors7b3 ++ colors7b4 ++ colors7b5 ++ colors7b6 ++ colors7b7 ++ colors7b8 ++ colors7b9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem checkedClasses7 : cs7.all (clique forb) = true := by
  simp only [cs7,List.all_append,colors7b0Checked,colors7b1Checked,colors7b2Checked,colors7b3Checked,colors7b4Checked,colors7b5Checked,colors7b6Checked,colors7b7Checked,colors7b8Checked,colors7b9Checked,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf7 : leaf dis forb X7 Y7 cs7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by decide,checkedClasses7⟩,by decide⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def m : Array (Array Nat) := #[#[0,1,2,4,3,5,6,8,7,9,11,10,13,12,14,15,16,18,17,19,21,20,23,22,24,25,27,26,29,28,30,32,31,33,34,35,36,38,37,39,41,40,43,42,44,45,47,46,49,48,50,52,51,53,54,55,57,56,59,58,60,62,61,63,64,66,65,67,68,69,70,71,73,72,74,76,75,78,77,79,80,82,81,84,83,85,87,86,88,89,90,92,91,94,93,95,97,96,98,99,101,100,102,103,104,105,107,106,109,108,110,112,111,113,114,116,115,117,118,119,121,120,122,123,124,125,126,127,129,128,130,132,131,134,133,135,136,138,137,140,139,141,143,142,144,145,146,148,147,150,149,151,153,152,154,155,157,156,158,159,160,161,163,162,165,164,166,168,167,169,170,172,171,173,174,175,177,176,178,179,180,181,182,184,183,186,185,187,189,188,190,191,193,192,194,195,196,198,197,199,200,201,202,204,203,205,206,207,208,209,210,211,213,212,214,216,215,218,217,219,220,222,221,224,223,225,227,226,228,229,230,232,231,234,233,235,237,236,238,239,241,240,242,243,244,245,247,246,249,248,250,252,251,253,254,256,255,257,258,259,261,260,262,263,264,265,266,268,267,270,269,271,273,272,274,275,277,276,278,279,280,282,281,283,284,285,286,288,287,289,290,291,292,293,294,296,295,298,297,299,301,300,302,303,305,304,306,307,308,310,309,311,312,313,314,316,315,317,318,319,320,321,323,322,324,325,326,327,328,329],#[0,1,3,2,4,5,7,6,8,10,9,11,12,14,13,15,17,16,18,20,19,21,22,24,23,26,25,27,28,30,29,31,33,32,34,35,37,36,38,40,39,41,42,44,43,46,45,47,48,50,49,51,53,52,54,56,55,57,58,60,59,61,63,62,64,65,67,66,68,69,70,72,71,73,75,74,76,77,79,78,81,80,82,83,85,84,86,88,87,89,91,90,92,93,95,94,96,98,97,99,100,102,101,103,104,106,105,107,108,110,109,111,113,112,114,115,117,116,118,119,120,122,121,123,124,125,126,128,127,129,131,130,132,133,135,134,137,136,138,139,141,140,142,144,143,145,147,146,148,149,151,150,152,154,153,155,156,158,157,159,160,162,161,163,164,166,165,167,169,168,170,171,173,172,174,175,176,178,177,179,180,181,183,182,184,185,187,186,188,190,189,191,192,194,193,195,196,197,199,198,200,201,202,203,205,204,206,207,208,209,210,212,211,213,215,214,216,217,219,218,221,220,222,223,225,224,226,228,227,229,231,230,232,233,235,234,236,238,237,239,240,242,241,243,244,246,245,247,248,250,249,251,253,252,254,255,257,256,258,259,260,262,261,263,264,265,267,266,268,269,271,270,272,274,273,275,276,278,277,279,280,281,283,282,284,285,286,287,289,288,290,291,292,293,295,294,296,297,299,298,300,302,301,303,304,306,305,307,308,309,311,310,312,313,314,315,317,316,318,319,320,321,322,324,323,325,326,327,328,329],#[0,2,1,3,4,6,5,7,8,9,12,13,10,11,14,16,15,17,18,19,22,23,20,21,24,25,28,29,26,27,30,31,32,34,33,36,35,37,38,39,42,43,40,41,44,45,48,49,46,47,50,51,52,54,53,55,58,59,56,57,60,61,62,64,63,65,66,68,67,69,71,70,72,73,74,77,78,75,76,79,80,83,84,81,82,85,86,87,89,88,90,93,94,91,92,95,96,97,99,98,100,101,103,102,104,105,108,109,106,107,110,111,112,114,113,115,116,118,117,119,120,121,123,122,124,125,127,126,128,129,130,133,134,131,132,135,136,139,140,137,138,141,142,143,145,144,146,149,150,147,148,151,152,153,155,154,156,157,159,158,160,161,164,165,162,163,166,167,168,170,169,171,172,174,173,175,176,177,179,178,180,181,182,185,186,183,184,187,188,189,191,190,192,193,195,194,196,197,198,200,199,201,202,203,204,206,205,207,208,209,211,210,212,213,214,217,218,215,216,219,220,223,224,221,222,225,226,227,229,228,230,233,234,231,232,235,236,237,239,238,240,241,243,242,244,245,248,249,246,247,250,251,252,254,253,255,256,258,257,259,260,261,263,262,264,265,266,269,270,267,268,271,272,273,275,274,276,277,279,278,280,281,282,284,283,285,286,287,288,290,289,291,292,293,294,297,298,295,296,299,300,301,303,302,304,305,307,306,308,309,310,312,311,313,314,315,316,318,317,319,320,321,322,323,325,324,326,327,328,329],#[0,5,6,7,8,1,2,3,4,9,10,11,12,13,14,15,16,17,18,25,26,27,28,29,30,19,20,21,22,23,24,31,32,33,34,35,36,37,38,45,46,47,48,49,50,39,40,41,42,43,44,51,52,53,54,55,56,57,58,59,60,65,66,67,68,61,62,63,64,69,70,71,72,73,80,81,82,83,84,85,74,75,76,77,78,79,86,87,88,89,90,91,92,93,94,95,100,101,102,103,96,97,98,99,104,105,106,107,108,109,110,115,116,117,118,111,112,113,114,119,120,121,122,123,125,124,126,127,128,129,136,137,138,139,140,141,130,131,132,133,134,135,142,143,144,145,146,147,148,149,150,151,156,157,158,159,152,153,154,155,160,161,162,163,164,165,166,171,172,173,174,167,168,169,170,175,176,177,178,179,181,180,182,183,184,185,186,187,192,193,194,195,188,189,190,191,196,197,198,199,200,202,201,203,204,205,206,208,207,209,210,211,212,213,220,221,222,223,224,225,214,215,216,217,218,219,226,227,228,229,230,231,232,233,234,235,240,241,242,243,236,237,238,239,244,245,246,247,248,249,250,255,256,257,258,251,252,253,254,259,260,261,262,263,265,264,266,267,268,269,270,271,276,277,278,279,272,273,274,275,280,281,282,283,284,286,285,287,288,289,290,292,291,293,294,295,296,297,298,299,304,305,306,307,300,301,302,303,308,309,310,311,312,314,313,315,316,317,318,320,319,321,322,323,324,325,327,326,328,329],#[0,1,2,3,4,15,16,17,18,19,20,21,22,23,24,5,6,7,8,9,10,11,12,13,14,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,55,56,57,58,59,60,61,62,63,64,45,46,47,48,49,50,51,52,53,54,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,90,91,92,93,94,95,96,97,98,99,80,81,82,83,84,85,86,87,88,89,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,120,121,122,123,124,115,116,117,118,119,125,126,127,128,129,130,131,132,133,134,135,146,147,148,149,150,151,152,153,154,155,136,137,138,139,140,141,142,143,144,145,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,176,177,178,179,180,171,172,173,174,175,181,182,183,184,185,186,187,188,189,190,191,197,198,199,200,201,192,193,194,195,196,202,203,204,205,206,207,209,208,210,211,212,213,214,215,216,217,218,219,230,231,232,233,234,235,236,237,238,239,220,221,222,223,224,225,226,227,228,229,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,260,261,262,263,264,255,256,257,258,259,265,266,267,268,269,270,271,272,273,274,275,281,282,283,284,285,276,277,278,279,280,286,287,288,289,290,291,293,292,294,295,296,297,298,299,300,301,302,303,309,310,311,312,313,304,305,306,307,308,314,315,316,317,318,319,321,320,322,323,324,325,326,328,327,329],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,203,204,205,206,207,208,197,198,199,200,201,202,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,287,288,289,290,291,292,281,282,283,284,285,286,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,315,316,317,318,319,320,309,310,311,312,313,314,321,322,323,324,325,326,327,329,328],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,322,323,324,325,326,327,328,329],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def G1 : Nat := (fromWords [0,1116753065379102720,4362316661637120,17874769586545491968,247])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def paths1 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0],[1,0],[2,1,0],[],[],[],[],[],[],[4],[0,4],[1,0,4],[2,1,0,4],[3,4],[0,3,4],[1,0,3,4],[2,1,0,3,4],[],[],[],[],[],[],[],[5,4],[0,5,4],[1,0,5,4],[2,1,0,5,4],[3,5,4],[0,3,5,4],[1,0,3,5,4],[2,1,0,3,5,4],[],[4,3,5,4],[0,4,3,5,4],[1,0,4,3,5,4],[2,1,0,4,3,5,4],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[6],[0,6],[1,0,6],[2,1,0,6],[],[],[],[],[],[],[4,6],[0,4,6],[1,0,4,6],[2,1,0,4,6],[3,4,6],[0,3,4,6],[1,0,3,4,6],[2,1,0,3,4,6],[],[],[],[],[],[],[],[5,4,6],[0,5,4,6],[1,0,5,4,6],[2,1,0,5,4,6],[3,5,4,6],[0,3,5,4,6],[1,0,3,5,4,6],[2,1,0,3,5,4,6],[],[4,3,5,4,6],[0,4,3,5,4,6],[1,0,4,3,5,4,6],[2,1,0,4,3,5,4,6],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[7,6],[0,7,6],[1,0,7,6],[2,1,0,7,6],[],[],[],[],[],[],[4,7,6],[0,4,7,6],[1,0,4,7,6],[2,1,0,4,7,6],[3,4,7,6],[0,3,4,7,6],[1,0,3,4,7,6],[2,1,0,3,4,7,6],[],[],[],[],[],[],[],[5,4,7,6],[0,5,4,7,6],[1,0,5,4,7,6],[2,1,0,5,4,7,6],[3,5,4,7,6],[0,3,5,4,7,6],[1,0,3,5,4,7,6],[2,1,0,3,5,4,7,6],[],[4,3,5,4,7,6],[0,4,3,5,4,7,6],[1,0,4,3,5,4,7,6],[2,1,0,4,3,5,4,7,6]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pathsOk1 : routes m paths1 X1 Y1 G1 86 := by
 apply routes_compiled [0,1,2,3,4,5,6,7]
 · unfold WBox bit; decide
 · unfold bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem incOk1 : incOK false forb 86 X1 Y1 X2 Y2 := by unfold incOK bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem excOk1 : excOK false G1 X1 Y1 X5 Y5 := by unfold excOK bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def G2 : Nat := (fromWords [0,0,446690230272,468388654897692672])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def paths2 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2],[1,2],[],[],[],[],[],[],[],[],[],[],[],[5],[],[2,5],[1,2,5],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[7],[],[2,7],[1,2,7],[],[],[],[],[],[],[],[],[],[],[],[5,7],[],[2,5,7],[1,2,5,7]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pathsOk2 : routes m paths2 X2 Y2 G2 148 := by
 apply routes_compiled [1,2,5,7]
 · unfold WBox bit; decide
 · unfold bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem incOk2 : incOK true forb 148 X2 Y2 X3 Y3 := by unfold incOK bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem excOk2 : excOK true G2 X2 Y2 X4 Y4 := by unfold excOK bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def G5 : Nat := (fromWords [0,138542697151488,541182410748,567470887532494848])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def paths5 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1],[0,1],[2,1],[0,2,1],[1,0,2,1],[3],[1,3],[0,1,3],[2,1,3],[0,2,1,3],[1,0,2,1,3],[],[],[],[],[4,3],[1,4,3],[0,1,4,3],[2,1,4,3],[0,2,1,4,3],[1,0,2,1,4,3],[],[],[],[],[],[],[],[],[],[5,4,3],[1,5,4,3],[0,1,5,4,3],[2,1,5,4,3],[0,2,1,5,4,3],[1,0,2,1,5,4,3],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[6],[1,6],[0,1,6],[2,1,6],[0,2,1,6],[1,0,2,1,6],[3,6],[1,3,6],[0,1,3,6],[2,1,3,6],[0,2,1,3,6],[1,0,2,1,3,6],[],[],[],[],[4,3,6],[1,4,3,6],[0,1,4,3,6],[2,1,4,3,6],[0,2,1,4,3,6],[1,0,2,1,4,3,6],[],[],[],[],[],[],[],[],[],[5,4,3,6],[1,5,4,3,6],[0,1,5,4,3,6],[2,1,5,4,3,6],[0,2,1,5,4,3,6],[1,0,2,1,5,4,3,6],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[7,6],[1,7,6],[0,1,7,6],[2,1,7,6],[0,2,1,7,6],[1,0,2,1,7,6],[3,7,6],[1,3,7,6],[0,1,3,7,6],[2,1,3,7,6],[0,2,1,3,7,6],[1,0,2,1,3,7,6],[],[],[],[],[4,3,7,6],[1,4,3,7,6],[0,1,4,3,7,6],[2,1,4,3,7,6],[0,2,1,4,3,7,6],[1,0,2,1,4,3,7,6],[],[],[],[],[],[],[],[],[],[5,4,3,7,6],[1,5,4,3,7,6],[0,1,5,4,3,7,6],[2,1,5,4,3,7,6],[0,2,1,5,4,3,7,6],[1,0,2,1,5,4,3,7,6]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pathsOk5 : routes m paths5 X5 Y5 G5 74 := by
 apply routes_compiled [0,1,2,3,4,5,6,7]
 · unfold WBox bit; decide
 · unfold bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem incOk5 : incOK true forb 74 X5 Y5 X6 Y6 := by unfold incOK bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem excOk5 : excOK true G5 X5 Y5 X7 Y7 := by unfold excOK bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def wtab : Array Nat := #[15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417,418,420,424,432,449,450,452,456,464,480,519,523,525,526,531,533,534,537,538,540,547,549,550,553,554,556,561,562,564,568,579,581,582,585,586,588,593,594,596,600,609,610,612,616,624,643,645,646,649,650,652,657,658,660,664,673,674,676,680,688,705,706,708,712,720,736,771,773,774,777,778,780,785,786,788,792,801,802,804,808,816,833,834,836,840,848,864,897,898,900,904,912,928,960,1031,1035,1037,1038,1043,1045,1046,1049,1050,1052,1059,1061,1062,1065,1066,1068,1073,1074,1076,1080,1091,1093,1094,1097,1098,1100,1105,1106,1108,1112,1121,1122,1124,1128,1136,1155,1157,1158,1161,1162,1164,1169,1170,1172,1176,1185,1186,1188,1192,1200,1217,1218,1220,1224,1232,1248,1283,1285,1286,1289,1290,1292,1297,1298,1300,1304,1313,1314,1316,1320,1328,1345,1346,1348,1352,1360,1376,1409,1410,1412,1416,1424,1440,1472,1539,1541,1542,1545,1546,1548,1553,1554,1556,1560,1569,1570,1572,1576,1584,1601,1602,1604,1608,1616,1632,1665,1666,1668,1672,1680,1696,1728,1793,1794,1796,1800,1808,1824,1856,1920]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def acts : Array (Fin 11 × Fin 11) := #[(0,1),(1,2),(2,3),(4,5),(5,6),(6,7),(8,9),(9,10)]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
abbrev Ground := Fin 11
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
abbrev Wire := Finset Ground
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def bits (n : Nat) : Wire := Finset.univ.filter fun i => n.testBit i.val
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def word (i : I) := wtab[i.val]?.getD 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def wr (i : I) := bits (word i)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def tau (n : Nat) := let p := acts[n]?.getD (0,0); Equiv.swap p.1 p.2
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def chosen (i : I) := (List.finRange 11).filter fun z => (word i).testBit z.val

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem chosen_ok (i : I) : (chosen i).Nodup ∧ (chosen i).toFinset = wr i := by
  have base : (List.finRange 11).Nodup := by decide
  refine ⟨base.filter _, ?_⟩
  ext z
  simp [chosen,wr,bits]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def poscol : Array Nat := #[(fromWords [2704804894683666159,13909532449635511746,1351370803814091565,9899214091960715297,585770044560059408,4]),(fromWords [5373545155107072887,13984004644898428612,2684727200528504150,1342676635805814850,1171539814242210849,8]),(fromWords [10602831876252421563,4909570401298193224,5297396772658292379,2649323373988159620,2343078528972789826,16]),(fromWords [2037628642859119069,9819096820787766161,10234505403323005155,5118497259867619592,4686151560387420292,32]),(fromWords [16174712728562728478,1191062527950257185,17298475157102510332,8651679024931701264,9372254742263038216,64]),(fromWords [35993646973091808,2375650933808758846,9279886460190464,9232098035742344223,296956170255467023,129]),(fromWords [18410715311050293248,4539630623345606719,17732932122443776,9006924376967136,567453692601566192,258]),(fromWords [18446744039349813248,4611683819404132415,18014389919547392,18437736874455070720,17870283594136552447,515]),(fromWords [0,4611686018427387840,18428729675200069632,262143,274877905920,1020]),(fromWords [0,13835058055282163712,18446744073709551615,262143,18446743798831644672,1023]),(fromWords [0,0,0,18446744073709289472,18446744073709551615,1023])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def negcol : Array Nat := #[(fromWords [15741939179025885456,4537211624074039869,17095373269895460050,8547529981748836318,17860974029149492207,1019]),(fromWords [13073198918602478728,4462739428811123003,15762016873181047465,17104067437903736765,17275204259467340766,1015]),(fromWords [7843912197457130052,13537173672411358391,13149347301051259236,15797420699721391995,16103665544736761789,1007]),(fromWords [16409115430850432546,8627647252921785454,8212238670386546460,13328246813841932023,13760592513322131323,991]),(fromWords [2272031345146823137,17255681545759294430,1148268916607041283,9795065048777850351,9074489331446513399,959]),(fromWords [18410750426736459807,16071093139900792769,18437464187249361151,9214646037967207392,18149787903454084592,894]),(fromWords [36028762659258367,13907113450363944896,18429011141587107839,18437737149332584479,17879290381107985423,765]),(fromWords [34359738367,13835060254305419200,18428729683790004223,9007199254480895,576460479572999168,508]),(fromWords [18446744073709551615,13835058055282163775,18014398509481983,18446744073709289472,18446743798831645695,3]),(fromWords [18446744073709551615,4611686018427387903,0,18446744073709289472,274877906943]),(fromWords [18446744073709551615,18446744073709551615,18446744073709551615,262143])]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def universemask : Nat := (fromWords [18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,18446744073709551615,1023])
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def sel (z : Ground) (j : I) := (word j).testBit z.val
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def posrow (z : Ground) := poscol[z.val]?.getD 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def negrow (z : Ground) := negcol[z.val]?.getD 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def splitrows : List Ground → Nat × Nat
 | [] => (universemask,0)
 | z::zs =>
   let (u,v) := splitrows zs
   (u &&& negrow z,(v &&& negrow z) ||| (u &&& posrow z))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem universe_bits : ∀j : I, universemask.testBit j.val = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def conditions (i : I) : Prop :=
  ((chosen i).length = 4 ∧ word i < 2048) ∧
  (∀ z : Ground, (posrow z).testBit i.val = sel z i ∧ (negrow z).testBit i.val = !(sel z i)) ∧
  (dis i.val = (splitrows (chosen i)).1 ∧
   forb i.val = (splitrows (chosen i)).2)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def conditionsD (i : I) : Decidable (conditions i) := by unfold conditions; infer_instance
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def geoOne (i : I) : Bool := @decide (conditions i) (conditionsD i)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def geoAt (n : Nat) : Bool := geoOne ⟨n%330,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def geoChunk (b : Nat) : Bool := (List.range 16).all (fun k => geoAt (16*b+k))
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB0 : geoChunk 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB1 : geoChunk 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB2 : geoChunk 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB3 : geoChunk 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB4 : geoChunk 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB5 : geoChunk 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB6 : geoChunk 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB7 : geoChunk 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB8 : geoChunk 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB9 : geoChunk 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB10 : geoChunk 10 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB11 : geoChunk 11 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB12 : geoChunk 12 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB13 : geoChunk 13 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB14 : geoChunk 14 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB15 : geoChunk 15 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB16 : geoChunk 16 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB17 : geoChunk 17 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB18 : geoChunk 18 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB19 : geoChunk 19 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factB20 : geoChunk 20 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem factChunks (b : Fin 21) : geoChunk b.val = true := by
  fin_cases b
  · exact factB0
  · exact factB1
  · exact factB2
  · exact factB3
  · exact factB4
  · exact factB5
  · exact factB6
  · exact factB7
  · exact factB8
  · exact factB9
  · exact factB10
  · exact factB11
  · exact factB12
  · exact factB13
  · exact factB14
  · exact factB15
  · exact factB16
  · exact factB17
  · exact factB18
  · exact factB19
  · exact factB20
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem fact (i : I) : conditions i := by
  let b : Fin 21 := ⟨i.val/16,by have := i.isLt; omega⟩
  have h := List.all_eq_true.mp (factChunks b) (i.val % 16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change geoAt (16*(i.val/16)+i.val % 16) = true at h
  rw [Nat.div_add_mod] at h
  have he : (⟨i.val % 330,Nat.mod_lt _ (by decide)⟩ : I) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  unfold geoAt at h
  rw [he] at h
  exact @of_decide_eq_true (conditions i) (conditionsD i) h
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem wordFacts (i : I) : (chosen i).length = 4 ∧ word i < 2048 := (fact i).1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem column_ok (z : Ground) (i : I) :
  (posrow z).testBit i.val = sel z i ∧ (negrow z).testBit i.val = !(sel z i) := (fact i).2.1 z
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem assembled (i : I) : dis i.val = (splitrows (chosen i)).1 ∧
   forb i.val = (splitrows (chosen i)).2 := (fact i).2.2
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem geometry0 (i : I) : (wr i).card = 4 ∧ word i < 2048 := by
  rw [← (chosen_ok i).2, List.toFinset_card_of_nodup (chosen_ok i).1]
  exact wordFacts i

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem geom_inj : Function.Injective wr := by
  intro i j eq
  have same : word i = word j := by
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases h : b < 11
    · let z : Ground := ⟨b,h⟩
      have hz : z ∈ wr i ↔ z ∈ wr j := by rw [eq]
      have he : (word i).testBit b = true ↔ (word j).testBit b = true := by
        simpa [z,wr,bits] using hz
      cases a : (word i).testBit b <;> cases c : (word j).testBit b <;> simp_all
    · have pow : 2048 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 11 ≤ b by omega)
      rw [Nat.testBit_lt_two_pow ((wordFacts i).2.trans_le pow),
          Nat.testBit_lt_two_pow ((wordFacts j).2.trans_le pow)]
  have sm : StrictMono word := Fin.strictMono_iff_lt_succ.mpr (by decide)
  exact sm.injective same
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem splitrows_correct (l : List Ground) (j : I) :
 (splitrows l).1.testBit j.val = decide ((l.filter (fun z => sel z j)).length = 0) ∧
 (splitrows l).2.testBit j.val = decide ((l.filter (fun z => sel z j)).length = 1) := by
 induction l with
 | nil => simp [splitrows,universe_bits]
 | cons z zs ih =>
   cases h : sel z j <;> simp only [splitrows,Nat.testBit_and,Nat.testBit_or,
     (column_ok z j).1,(column_ok z j).2,ih.1,ih.2,List.filter_cons,h]
   · simp
   · simp
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem selected_card (i j : I) :
 ((chosen i).filter (fun z => sel z j)).length = (wr i ∩ wr j).card := by
 have hn := (chosen_ok i).1.filter (fun z => sel z j)
 have eq : ((chosen i).filter (fun z => sel z j)).toFinset = wr i ∩ wr j := by
   ext z
   simp [sel,chosen,wr,bits,and_comm]
 rw [← eq,List.toFinset_card_of_nodup hn]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem geom_dis (i j : I) : has dis i j = decide ((wr i ∩ wr j).card = 0) := by
 unfold has
 rw [(assembled i).1,(splitrows_correct _ j).1,selected_card]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem geom_forb (i j : I) : has forb i j = decide ((wr i ∩ wr j).card = 1) := by
 unfold has
 rw [(assembled i).2,(splitrows_correct _ j).2,selected_card]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem all_four (s : Wire) (hs : s.card = 4) : ∃ i : I, wr i = s := by
 classical
 have sub : Finset.univ.image wr ⊆ (Finset.univ : Wire).powersetCard 4 := by
   intro w hw
   obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
   exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(geometry0 i).1⟩
 have e := Finset.eq_of_subset_of_card_le sub (by
   rw [Finset.card_powersetCard,Finset.card_image_of_injective _ geom_inj]
   decide)
 have hs' : s ∈ (Finset.univ : Wire).powersetCard 4 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩
 rw [← e] at hs'
 obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hs'
 exact ⟨i,hi⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
noncomputable def tag (w : Wire) : I := if h : ∃i, wr i = w then h.choose else 0
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem wr_tag (w : Wire) (hw : w.card=4) : wr (tag w) = w := by
 rw [tag,dif_pos (all_four w hw)]
 exact Classical.choose_spec (all_four w hw)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem tau_law (k : Nat) (h : ∀ i : I, wr (tableMap m k i) = (wr i).map (tau k).toEmbedding) :
 Law dis forb (tableMap m k) := by
 have cardeq (i j : I) : (wr (tableMap m k i) ∩ wr (tableMap m k j)).card = (wr i ∩ wr j).card := by
   rw [h,h,← Finset.map_inter,Finset.card_map]
 refine ⟨?_,?_,?_⟩
 · intro i j he
   apply geom_inj
   have e := congrArg wr he
   rw [h i,h j] at e
   exact Finset.map_injective _ e
 · intro i j
   rw [geom_dis,geom_dis,cardeq]
 · intro i j
   rw [geom_forb,geom_forb,cardeq]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def sw (a b : Ground) (v : Nat) : Nat :=
 if v.testBit a.val = v.testBit b.val then v else v ^^^ (2^a.val ||| 2^b.val)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem sw_mem (a b z : Ground) (v : Nat) :
 (sw a b v).testBit z.val = v.testBit ((Equiv.swap a b) z).val := by
 by_cases ea : z = a
 · subst z
   by_cases e : a=b
   · subst b; simp [sw]
   · have ne : a.val ≠ b.val := fun en => e (Fin.ext en)
     cases ha : v.testBit a.val <;> cases hb : v.testBit b.val <;>
       simp [sw,ha,hb,e,ne,Ne.symm ne,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
 · by_cases eb : z=b
   · subst z
     have ne : a.val ≠ b.val := fun en => ea (Fin.ext en.symm)
     cases ha : v.testBit a.val <;> cases hb : v.testBit b.val <;>
       simp [sw,ha,hb,ea,ne,Ne.symm ne,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
   · have ne₁ : z.val ≠ a.val := fun h => ea (Fin.ext h)
     have ne₂ : z.val ≠ b.val := fun h => eb (Fin.ext h)
     rw [Equiv.swap_apply_of_ne_of_ne ea eb]
     unfold sw
     split <;> simp [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,ne₁,ne₂,Ne.symm ne₁,Ne.symm ne₂]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem bits_sw (a b : Ground) (v : Nat) :
 bits (sw a b v) = (bits v).map (Equiv.swap a b).toEmbedding := by
 ext z
 constructor
 · intro h
   simp only [bits,Finset.mem_filter,Finset.mem_univ,true_and] at h
   rw [sw_mem] at h
   refine Finset.mem_map.mpr ⟨(Equiv.swap a b) z,?_,?_⟩
   · simp [bits,h]
   · simp
 · intro h
   obtain ⟨x,hx,eq⟩ := Finset.mem_map.mp h
   have h' : v.testBit x.val = true := (Finset.mem_filter.mp hx).2
   apply Finset.mem_filter.mpr
   refine ⟨Finset.mem_univ _,?_⟩
   rw [sw_mem,← eq]
   simpa using h'
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def acted (k : Nat) (v : Nat) := let p := acts[k]?.getD (0,0); sw p.1 p.2 v
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem wr_action (k : Nat) (h : ∀i:I,word (tableMap m k i) = acted k (word i)) :
 ∀ i : I, wr (tableMap m k i) = (wr i).map (tau k).toEmbedding := by
 intro i
 unfold wr
 rw [h]
 exact bits_sw _ _ _
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem action0 : ∀ i : I, wr (tableMap m 0 i) = (wr i).map (tau 0).toEmbedding := wr_action 0 (by decide)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem action1 : ∀ i : I, wr (tableMap m 1 i) = (wr i).map (tau 1).toEmbedding := wr_action 1 (by decide)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem action2 : ∀ i : I, wr (tableMap m 2 i) = (wr i).map (tau 2).toEmbedding := wr_action 2 (by decide)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem action3 : ∀ i : I, wr (tableMap m 3 i) = (wr i).map (tau 3).toEmbedding := wr_action 3 (by decide)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem action4 : ∀ i : I, wr (tableMap m 4 i) = (wr i).map (tau 4).toEmbedding := wr_action 4 (by decide)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem action5 : ∀ i : I, wr (tableMap m 5 i) = (wr i).map (tau 5).toEmbedding := wr_action 5 (by decide)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem action6 : ∀ i : I, wr (tableMap m 6 i) = (wr i).map (tau 6).toEmbedding := wr_action 6 (by decide)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem action7 : ∀ i : I, wr (tableMap m 7 i) = (wr i).map (tau 7).toEmbedding := wr_action 7 (by decide)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem law_all (k : Nat) (hk : k < m.size) : Law dis forb (tableMap m k) := by
 change k < 8 at hk
 interval_cases k
 · exact tau_law _ action0
 · exact tau_law _ action1
 · exact tau_law _ action2
 · exact tau_law _ action3
 · exact tau_law _ action4
 · exact tau_law _ action5
 · exact tau_law _ action6
 · exact tau_law _ action7
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem rowanchor : ∀ i:I, has forb i 69 = false → bit X1 i := by unfold bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colanchor : ∀ i:I, has forb 0 i = false → bit Y1 i := by unfold bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap7 : Cap dis forb X7 Y7 := leaf_valid leaf7
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap6 : Cap dis forb X6 Y6 := leaf_valid leaf6
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap5 : Cap dis forb X5 Y5 := splitCap law_all true 74 paths5 G5 X5 Y5 X6 Y6 X7 Y7 pathsOk5 incOk5 excOk5 cap6 cap7
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap4 : Cap dis forb X4 Y4 := leaf_valid leaf4
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap3 : Cap dis forb X3 Y3 := leaf_valid leaf3
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap2 : Cap dis forb X2 Y2 := splitCap law_all true 148 paths2 G2 X2 Y2 X3 Y3 X4 Y4 pathsOk2 incOk2 excOk2 cap3 cap4
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap1 : Cap dis forb X1 Y1 := splitCap law_all false 86 paths1 G1 X1 Y1 X2 Y2 X5 Y5 pathsOk1 incOk1 excOk1 cap2 cap5
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem absolute (s : Finset Pt) (hs : Valid dis forb s) : s.card ≤ 150 := direct_root wr tag (fun i => (geometry0 i).1) geom_inj wr_tag dis forb geom_dis geom_forb 0 69 (by decide) X1 Y1 rowanchor colanchor cap1 s hs
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem from_numeric (abs : ∀s:Finset Pt, Valid dis forb s → s.card ≤ 150) :
 ¬ (∃ S : Finset (Wire × Wire),
   (∀ p ∈ S, p.1.card = 4 ∧ p.2.card = 7 ∧ p.1 ⊆ p.2) ∧
   (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) ∧ 151 ≤ S.card) := by
 classical
 rintro ⟨S,sz,cross,big⟩
 let toPt := fun (p : Wire × Wire) => (tag p.1,tag p.2ᶜ)
 have comp (p : Wire × Wire) (hp : p∈S) : p.2ᶜ.card = 4 := by
   rw [Finset.card_compl,(sz p hp).2.1]
   decide
 have inj : Set.InjOn toPt (S : Set (Wire × Wire)) := by
   intro p hp q hq he
   have er := congrArg (fun z : Pt => wr z.1) he
   have ec := congrArg (fun z : Pt => wr z.2) he
   change wr (tag p.1) = wr (tag q.1) at er
   change wr (tag p.2ᶜ) = wr (tag q.2ᶜ) at ec
   rw [wr_tag _ (sz p hp).1,wr_tag _ (sz q hq).1] at er
   rw [wr_tag _ (comp p hp),wr_tag _ (comp q hq)] at ec
   exact Prod.ext er (by simpa using congrArg (fun w : Wire => wᶜ) ec)
 have hs : Valid dis forb (S.image toPt) := by
   constructor
   · intro p hp
     obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
     change has dis (tag q.1) (tag q.2ᶜ) = true
     rw [geom_dis,wr_tag _ (sz q hq).1,wr_tag _ (comp q hq)]
     have e : q.1 ∩ q.2ᶜ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
       intro i hi
       obtain ⟨hi₁,hi₂⟩ := Finset.mem_inter.mp hi
       exact (Finset.mem_compl.mp hi₂) ((sz q hq).2.2 hi₁))
     simp [e]
   · intro p hp q hq
     obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
     obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
     change has forb (tag u.1) (tag v.2ᶜ) = false
     rw [geom_forb,wr_tag _ (sz u hu).1,wr_tag _ (comp v hv)]
     have he : u.1 ∩ v.2ᶜ = u.1 \ v.2 := by ext i; simp
     simp [he,cross u hu v hv]
 have b := abs _ hs
 rw [Finset.card_image_of_injOn inj] at b
 omega
end PEqualNP.Outside.L_clb_709_aux.Replay
theorem PEqualNP.Outside.L_clb_709 : ¬ (∃ S : Finset (Finset (Fin 11) × Finset (Fin 11)),
  (∀ p ∈ S, p.1.card = 4 ∧ p.2.card = 7 ∧ p.1 ⊆ p.2) ∧
  (∀ p ∈ S, ∀ q ∈ S, (p.1 \ q.2).card ≠ 1) ∧
  151 ≤ S.card) :=
  PEqualNP.Outside.L_clb_709_aux.Replay.from_numeric PEqualNP.Outside.L_clb_709_aux.Replay.absolute
