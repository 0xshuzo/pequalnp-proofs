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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def tableMap (m : Array (Array Nat)) (s : Nat) (i : I) : I :=
 ⟨(((m[s]?.getD #[])[i.val]?.getD i.val) % 330), Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def runMap (m : Array (Array Nat)) (ls : List Nat) (i : I) : I :=
 ls.foldl (fun j k => tableMap m k j) i
def Law (dis forb : Array Nat) (f : I→I) : Prop :=
 Function.Injective f ∧ (∀ i j, has dis (f i) (f j) = has dis i j) ∧ (∀ i j, has forb (f i) (f j) = has forb i j)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem runLaw {dis forb : Array Nat} {m : Array (Array Nat)}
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
theorem image_valid {dis forb : Array Nat} {s : Finset Pt} {f : I → I}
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
def incOK (right : Bool) (forb : Array Nat) (r : I) (X Y A B : Nat) :=
 if right then ∀ j:I, (bit X j → has forb j r = false → bit A j) ∧ (bit Y j → bit B j)
 else ∀ j:I, (bit X j → bit A j) ∧ (bit Y j → has forb r j = false → bit B j)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def excOK (right : Bool) (G X Y A B : Nat) :=
 if right then ∀ j:I, (bit X j → bit A j) ∧ (bit Y j → ¬ bit G j → bit B j)
 else ∀ j:I, (bit X j → ¬ bit G j → bit A j) ∧ (bit Y j → bit B j)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem splitCap {dis forb : Array Nat} {m : Array (Array Nat)}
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
    (dis forb : Array Nat)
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
abbrev Ground := Fin 11
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
abbrev Wire := Finset Ground
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def bits (n : Nat) : Wire := Finset.univ.filter fun i => n.testBit i.val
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
def weightAt (weights : Array Nat) (v : Ground) : Nat := weights[v.val]?.getD 0
def score (weights : Array Nat) (a : Wire) := ∑ z ∈ a, weightAt weights z
def asPerm : List (Ground × Ground) → Equiv.Perm Ground
  | [] => Equiv.refl _
  | (a,b)::ps => (Equiv.swap a b).trans (asPerm ps)
def moveWord : List (Ground × Ground) → Nat → Nat
  | [], w => w
  | (a,b)::ps, w => moveWord ps (sw a b w)
theorem moveBits (ps : List (Ground × Ground)) (w : Nat) :
    (bits w).map (asPerm ps).toEmbedding = bits (moveWord ps w) := by
  induction ps generalizing w with
  | nil => simp [asPerm,moveWord]
  | cons q ps ih =>
    obtain ⟨a,b⟩ := q
    calc
      _ = ((bits w).map (Equiv.swap a b).toEmbedding).map (asPerm ps).toEmbedding := by
        have emb : (asPerm ((a,b)::ps)).toEmbedding =
            (Equiv.swap a b).toEmbedding.trans (asPerm ps).toEmbedding := by
          ext x <;> rfl
        rw [Finset.map_map,emb]
      _ = _ := by
        rw [← bits_sw]
        exact ih (sw a b w)

theorem swapWeight (weights : Array Nat) {a b : Ground}
    (h : weightAt weights a = weightAt weights b) (z : Ground) :
    weightAt weights ((Equiv.swap a b) z) = weightAt weights z := by
  by_cases ha : z = a
  · subst z
    simpa using h.symm
  · by_cases hb : z = b
    · subst z
      simpa using h
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem uniformWeight (weights : Array Nat) (ps : List (Ground × Ground))
    (h : ∀ a ∈ ps, weightAt weights a.1 = weightAt weights a.2) (z : Ground) :
    weightAt weights (asPerm ps z) = weightAt weights z := by
  induction ps generalizing z with
  | nil => rfl
  | cons a ps ih =>
    obtain ⟨l,r⟩ := a
    change weightAt weights (asPerm ps ((Equiv.swap l r) z)) = _
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    exact swapWeight weights (h (l,r) (by simp)) z

theorem invariantScore (weights : Array Nat) (e : Equiv.Perm Ground) (s : Wire)
    (h : ∀ z, weightAt weights (e z) = weightAt weights z) :
    score weights (s.map e.toEmbedding) = score weights s := by
  unfold score
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl (fun z _ => h z)

def coordClassifier (rep : I → Wire) (weights : Array Nat) (k u v X Y : Nat) :=
  ∀ i : I, X.testBit i.val = u.testBit (score weights (rep i) % k) ∧
    Y.testBit i.val = v.testBit (score weights (rep i) % k)

def groundWitness (word : I → Nat) (weights : Array Nat)
    (ps : Array (List (Ground × Ground))) (G : Nat) (r : I) :=
  ∀ i : I, bit G i.val →
    (∀ a ∈ (ps[i.val]?.getD []), weightAt weights a.1 = weightAt weights a.2) ∧
    moveWord (ps[i.val]?.getD []) (word i) = word r

theorem transportProfile (rep : I → Wire) (word : I → Nat) (tag : Wire → I)
    (repEq : ∀ i, rep i = bits (word i)) (inj : Function.Injective rep)
    (hc4 : ∀i, (rep i).card = 4) (ht : ∀ w : Wire, w.card = 4 → rep (tag w) = w)
    (dis forb : Array Nat)
    (hd : ∀i j : I, has dis i j = decide ((rep i ∩ rep j).card = 0))
    (hf : ∀i j : I, has forb i j = decide ((rep i ∩ rep j).card = 1))
    {weights : Array Nat} {ps : Array (List (Ground × Ground))} {X Y G k u v : Nat} {r : I}
    (classifier : coordClassifier rep weights k u v X Y)
    (path : groundWitness word weights ps G r) :
    ∀i : I, bit G i → ∃ f : I → I, Law dis forb f ∧ f i = r ∧ WBox X Y f := by
  intro i hi
  obtain ⟨hp,hw⟩ := path i hi
  let p := ps[i.val]?.getD []
  let e := asPerm p
  let f := fun j : I => tag ((rep j).map e.toEmbedding)
  have wf (j : I) : rep (f j) = (rep j).map e.toEmbedding := by
    apply ht
    rw [Finset.card_map,hc4]
  have ce (j l : I) : (rep (f j) ∩ rep (f l)).card = (rep j ∩ rep l).card := by
    rw [wf,wf,← Finset.map_inter,Finset.card_map]
  refine ⟨f,⟨?_,?_,?_⟩,?_,?_⟩
  · intro a b hab
    have z := congrArg rep hab
    rw [wf,wf] at z
    exact inj (Finset.map_injective _ z)
  · intro j l
    rw [hd,hd,ce]
  · intro j l
    rw [hf,hf,ce]
  · apply inj
    rw [wf,repEq,repEq]
    change (bits (word i)).map (asPerm p).toEmbedding = bits (word r)
    rw [moveBits]
    exact congrArg bits hw
  · intro j
    have saved : score weights (rep (f j)) = score weights (rep j) := by
      rw [wf]
      exact invariantScore weights e _ (uniformWeight weights p hp)
    constructor
    · intro h
      unfold bit at h ⊢
      rwa [(classifier (f j)).1,saved,← (classifier j).1]
    · intro h
      unfold bit at h ⊢
      rwa [(classifier (f j)).2,saved,← (classifier j).2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem splitBy {dis forb : Array Nat}
 (right : Bool) (r : I) (G X Y A B C D : Nat)
 (pathsOK : ∀ i : I, bit G i → ∃ f : I → I, Law dis forb f ∧ f i = r ∧ WBox X Y f)
 (inc : incOK right forb r X Y A B) (exc : excOK right G X Y C D)
 (yes : Cap dis forb A B) (no : Cap dis forb C D) : Cap dis forb X Y := by
 classical
 intro s hs inS
 by_cases hit : ∃ p ∈ s, bit G (side right p)
 · obtain ⟨p,hp,hpG⟩ := hit
   obtain ⟨f,law,hr,stable⟩ := pathsOK _ hpG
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
end PEqualNP.Outside.L_clb_709_aux.Replay
