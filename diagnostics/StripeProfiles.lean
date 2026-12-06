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

abbrev StripBank := Nat → Array (List Nat)

def entries (t : StripBank) (k b : Nat) : List Nat := (t k)[b]?.getD []

def chunks (t : StripBank) (b : Nat) : List Nat :=
  (List.range 150).flatMap (fun k => entries t k b)

def stripeClass (t : StripBank) (k : Nat) :=
  (List.range 21).flatMap (fun b => (entries t k b).map (fun v => 8192*b+v))

def stripeClasses (t : StripBank) := (List.range 150).map (stripeClass t)

def classPiece (forb : MaskTable) (t : StripBank) (b : Nat) :=
  (List.range 15).all (fun j => clique forb (stripeClass t (15*b+j)))

theorem stripesAreCliques (forb : MaskTable) (t : StripBank)
    (h : ∀ b : Fin 10, classPiece forb t b = true) :
    (stripeClasses t).all (clique forb) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
  have bound := List.mem_range.mp hk
  let b : Fin 10 := ⟨k/15,by omega⟩
  have e := List.all_eq_true.mp (h b) (k%15) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change clique forb (stripeClass t (15*(k/15)+k%15)) = true at e
  rwa [Nat.div_add_mod] at e

theorem liftStripe {t : StripBank} {b v : Nat} (hb : b < 21)
    (h : v ∈ chunks t b) : 8192*b+v ∈ (stripeClasses t).flatten := by
  obtain ⟨k,hk,hv⟩ := List.mem_flatMap.mp h
  apply List.mem_flatten.mpr
  refine ⟨stripeClass t k,List.mem_map.mpr ⟨k,hk,rfl⟩,?_⟩
  exact List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,List.mem_map.mpr ⟨v,hv,rfl⟩⟩

def stripeOK (dis : MaskTable) (X Y : Nat) (t : StripBank) (b : Nat) : Bool :=
  let mask := pack (chunks t b)
  (List.range 16).all (fun k =>
    let r := 16*b+k
    let need := dis r &&& Y
    !(X.testBit r) || ((mask >>> (512*k)) &&& need == need))

theorem stripe_mem {dis : MaskTable} {X Y : Nat} {t : StripBank} {p : Pt}
    (h : ∀ b : Fin 21, stripeOK dis X Y t b = true) (hin : inside X Y p)
    (hd : has dis p.1 p.2 = true) : num p ∈ (stripeClasses t).flatten := by
  let b : Fin 21 := ⟨p.1.val / 16,by have := p.1.isLt; omega⟩
  let k := p.1.val % 16
  have hk : k < 16 := Nat.mod_lt _ (by decide)
  have rowEq : 16*b.val+k = p.1.val := Nat.div_add_mod _ _
  have hx : X.testBit p.1.val = true := hin.1
  have hy : Y.testBit p.2.val = true := hin.2
  have hz := List.all_eq_true.mp (h b) k (List.mem_range.mpr hk)
  dsimp only at hz
  rw [rowEq,hx] at hz
  simp only [Bool.not_true,Bool.false_or,beq_iff_eq] at hz
  have hit := congrArg (fun n : Nat => n.testBit p.2.val) hz
  change (dis p.1.val).testBit p.2.val = true at hd
  have member : (512*k+p.2.val) ∈ chunks t b.val := by
    apply in_pack
    simpa [bit,Nat.testBit_shiftRight,Nat.testBit_and,hd,hy,Nat.add_comm] using hit
  have identity : num p = 8192*b.val + (512*k+p.2.val) := by unfold num; omega
  rw [identity]
  exact liftStripe b.isLt member

theorem stripeBound {dis forb : MaskTable} {X Y : Nat} {t : StripBank}
    (cl : (stripeClasses t).all (clique forb) = true)
    (h : ∀ b : Fin 21, stripeOK dis X Y t b = true) : Cap dis forb X Y := by
  intro s hs hin
  have z := classes_size hs (stripeClasses t) cl (fun p hp => stripe_mem h (hin p hp) (hs.1 p hp))
  simpa [stripeClasses] using z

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
def stripe3c0 : Array (List Nat) := #[[69]]
def stripe3c1 : Array (List Nat) := #[[],[],[],[],[],[3220]]
def stripe3c2 : Array (List Nat) := #[[104],[],[5322],[4804,3598,4109,201],[3141],[],[],[],[],[],[6941],[],[],[],[],[5782],[6277]]
def stripe3c3 : Array (List Nat) := #[[6376,124],[5369,4815],[7881],[],[],[],[],[],[],[6223,108],[],[],[],[],[1172,2665]]
def stripe3c4 : Array (List Nat) := #[[6292,125],[2297],[5406],[],[],[],[],[],[],[4134],[],[3132,3643],[],[],[1042],[5834]]
def stripe3c5 : Array (List Nat) := #[[244],[],[4810],[4916],[],[],[7828],[1049],[],[],[4636],[],[],[1184],[],[],[],[],[3597],[],[1543]]
def stripe3c6 : Array (List Nat) := #[[],[],[],[1684,3163],[],[3129],[],[7965],[7949],[5879,59,6220],[],[],[],[],[],[5717],[],[],[5722]]
def stripe3c7 : Array (List Nat) := #[[],[],[],[],[],[4756,3090],[],[1050,3091],[],[],[4187],[2774],[],[],[2666],[],[],[],[],[],[1556,2073]]
def stripe3c8 : Array (List Nat) := #[[],[2213],[4894],[4180],[3316],[3222],[],[5428],[],[],[],[3597],[],[1093],[],[],[],[],[],[],[2070]]
def stripe3c9 : Array (List Nat) := #[[],[],[5268],[76,3669],[3232],[3223],[],[4916],[],[],[6379],[3316],[],[1128],[],[7194]]
def stripe3c10 : Array (List Nat) := #[[],[],[],[],[],[3304],[],[7749],[7740],[5713,7720,6394],[],[5140,2639],[],[],[1081],[],[1099]]
def stripe3c11 : Array (List Nat) := #[[160],[],[],[326],[],[],[],[1684,3092,4611,5122,7412],[],[],[],[],[],[],[],[],[1225,2639]]
def stripe3c12 : Array (List Nat) := #[[175],[1621,2829,5327],[],[4174,3780],[],[],[],[7237],[],[],[],[],[],[],[6739],[],[],[],[4138]]
def stripe3c13 : Array (List Nat) := #[[6201,201],[],[5202],[1768],[],[],[],[],[69],[],[6746],[],[],[],[1083],[5716],[],[],[3662]]
def stripe3c14 : Array (List Nat) := #[[202],[1744,2608],[8006],[7495],[4677],[],[],[7272],[],[],[4382],[],[],[],[],[],[2570]]
def stripe3c15 : Array (List Nat) := #[[],[1863,4687,5198],[],[148,1554],[],[3235],[],[],[],[7927,4178],[213],[],[],[],[],[],[1207]]
def stripe3c16 : Array (List Nat) := #[[321],[],[],[232,1687],[],[],[],[],[],[],[],[3141,3833],[],[1148],[1062],[],[6713]]
def stripe3c17 : Array (List Nat) := #[[6465],[2256,5285],[],[1686],[],[3131],[],[],[],[],[],[],[],[1149],[],[5714],[6725],[],[],[4646]]
def stripe3c18 : Array (List Nat) := #[[],[],[],[],[],[4840,3132],[7698],[7966],[],[4343],[],[3653],[],[],[],[],[6816]]
def stripe3c19 : Array (List Nat) := #[[],[],[5352],[],[],[3393],[7830],[7924],[],[],[],[],[],[1225],[1084],[],[6804]]
def stripe3c20 : Array (List Nat) := #[[196],[2375,2699],[],[],[4768],[],[],[7293],[],[],[],[],[],[],[],[7316,5650],[],[],[4179,3157]]
def stripe3c21 : Array (List Nat) := #[[207],[2768],[108,7773],[],[3393],[],[],[7292],[],[],[],[],[],[],[2708,1174],[],[],[],[3643]]
def stripe3c22 : Array (List Nat) := #[[208],[],[4691],[5642],[4852],[],[558],[7784],[],[],[],[],[],[],[],[7193],[6213],[],[5146]]
def stripe3c23 : Array (List Nat) := #[[308],[],[5447],[],[],[],[7831],[1172],[244],[],[],[],[],[1226],[],[],[6304]]
def stripe3c24 : Array (List Nat) := #[[6307,326],[],[],[3220],[],[],[],[3286,1554,7453],[],[7756],[],[2773,82],[],[],[],[],[1043]]
def stripe3c25 : Array (List Nat) := #[[327],[4934,5901,6696],[],[],[],[],[],[],[581],[],[],[],[],[1199],[6864],[],[3268,2635]]
def stripe3c26 : Array (List Nat) := #[[],[],[],[],[],[4665,3110],[],[1687],[],[],[],[3828,3322],[],[],[],[],[],[],[3176],[],[1605,2107]]
def stripe3c27 : Array (List Nat) := #[[],[7298],[],[],[3247],[3237],[],[1686],[],[5369,7385],[],[3843],[],[1143],[],[],[3150],[],[],[],[2117]]
def stripe3c28 : Array (List Nat) := #[[6391],[3721,6787],[],[],[],[3238],[],[3732],[7930],[],[70],[],[],[],[2617],[],[1626],[],[],[],[1596]]
def stripe3c29 : Array (List Nat) := #[[],[7350],[267],[1770,3142],[],[3319],[],[3220,1029],[],[],[],[],[],[],[1175],[],[6819]]
def stripe3c30 : Array (List Nat) := #[[],[],[],[],[],[4929,3321],[7914],[5334],[104],[],[],[4165,2268,3086],[],[],[],[],[],[],[],[],[2067]]
def stripe3c31 : Array (List Nat) := #[[5953],[],[],[],[],[3322],[7912],[7804],[],[5738],[],[5189],[],[],[],[],[],[4153],[3132],[],[1564]]
def stripe3c32 : Array (List Nat) := #[[],[],[],[6452,4747],[1027,1862],[],[],[7459],[],[],[6658],[733,1616,1247],[],[],[],[],[2645]]
def stripe3c33 : Array (List Nat) := #[[],[],[106,617],[3304],[],[4771,3201],[],[],[],[],[],[2775],[],[],[6737,7248],[],[1172],[],[],[],[517]]
def stripe3c34 : Array (List Nat) := #[[259],[7242,4141],[],[],[],[],[3202],[],[],[5228],[],[1101],[],[2629],[],[],[6186],[],[],[],[1576]]
def stripe3c35 : Array (List Nat) := #[[],[7207],[],[7816],[],[3368],[],[],[],[5637],[249],[2562],[],[518],[],[7258],[],[4244]]
def stripe3c36 : Array (List Nat) := #[[285],[7494],[],[],[],[],[],[1768,3073],[],[7754,90],[],[5651],[],[2720],[],[7828]]
def stripe3c37 : Array (List Nat) := #[[286],[],[],[1771,7175],[],[],[],[1256],[7752],[71],[],[11],[],[],[],[5780,7259]]
def stripe3c38 : Array (List Nat) := #[[],[],[],[7686],[],[3306],[],[7454],[],[5165],[],[4340,5657],[],[],[],[],[],[4156],[3653],[],[2076]]
def stripe3c39 : Array (List Nat) := #[[],[],[],[],[1101],[],[],[4618],[],[6947],[4691],[13,2118,2634],[],[726],[],[1066],[],[],[5641]]
def stripe3c40 : Array (List Nat) := #[[280],[7273],[4877,7813],[7760],[],[],[],[],[],[],[],[5876],[],[1220],[],[],[],[],[4165,5211],[],[514]]
def stripe3c41 : Array (List Nat) := #[[291],[3792,2643,4176],[],[4292],[3331],[],[],[],[],[4693],[],[],[],[1231],[],[],[],[],[5189]]
def stripe3c42 : Array (List Nat) := #[[292],[5839,7382],[],[6280,4376],[4867],[],[],[],[],[7246],[],[595],[],[1232],[],[],[],[],[5701]]
def stripe3c43 : Array (List Nat) := #[[],[],[],[],[1834],[3285],[649,1160,2693],[3304],[],[],[],[],[],[],[],[],[1684],[],[2068],[],[588]]
def stripe3c44 : Array (List Nat) := #[[6440],[1702],[],[],[],[3370],[733],[],[],[6182],[71],[],[],[725],[1189],[],[],[],[1684,2051]]
def stripe3c45 : Array (List Nat) := #[[],[],[],[],[],[4904,3371],[3237],[5418],[],[],[38],[2119],[],[],[1190],[7758],[],[],[2196]]
def stripe3c46 : Array (List Nat) := #[[],[2745],[],[],[4929],[],[],[3816],[],[],[],[],[4654],[],[6793,7304,1153],[7370],[6831]]
def stripe3c47 : Array (List Nat) := #[[],[5411],[],[3338],[],[],[3111],[],[124],[],[247],[1098,5335],[],[],[],[],[1100],[],[],[5123]]
def stripe3c48 : Array (List Nat) := #[[5901],[],[4747],[6340],[],[],[],[],[125],[],[4698],[],[],[],[7174],[5783,1102],[6166],[],[],[],[525]]
def stripe3c49 : Array (List Nat) := #[[],[],[5416],[3883],[],[4855],[],[],[285],[4345,7947],[],[14],[],[],[],[],[6667],[],[],[5196]]
def stripe3c50 : Array (List Nat) := #[[],[5765],[185],[],[],[],[2600],[],[],[6762,249],[4168],[2631],[4831],[],[],[],[],[4262],[4124]]
def stripe3c51 : Array (List Nat) := #[[],[4316],[],[7437],[4916],[],[560,7809],[3203],[756],[],[],[],[],[2762],[],[],[],[],[],[],[521]]
def stripe3c52 : Array (List Nat) := #[[],[],[761,4935],[4404],[1538],[],[651,7893],[],[],[],[],[],[],[],[],[],[],[4246],[1672],[],[518]]
def stripe3c53 : Array (List Nat) := #[[],[],[],[7249],[1350],[],[],[],[],[7786],[],[587,1026],[],[2664],[6764],[],[1627,1155]]
def stripe3c54 : Array (List Nat) := #[[],[],[],[5763,7389],[1293],[],[2563],[3202,5253,4622],[],[],[],[2561],[5367]]
def stripe3c55 : Array (List Nat) := #[[],[6923],[],[4620],[],[],[],[],[],[7946],[],[],[5333],[],[7273],[],[1629,1154],[],[],[4714],[593]]
def stripe3c56 : Array (List Nat) := #[[],[],[4701],[4422],[],[],[1030],[3734],[],[],[],[3818],[],[],[],[1189],[6319],[],[3688],[],[2057]]
def stripe3c57 : Array (List Nat) := #[[],[],[],[],[],[],[2810,519],[3735],[],[5853,269,5126],[],[],[],[],[6741],[],[],[4134],[3197]]
def stripe3c58 : Array (List Nat) := #[[],[],[],[],[],[],[3370],[1244,5126,1770],[],[4388],[4365],[2261,79],[],[523],[],[],[],[],[1541]]
def stripe3c59 : Array (List Nat) := #[[],[],[],[4691,5815],[1607],[],[],[],[],[4900],[4181],[1547,1104],[],[],[],[],[],[],[4200],[],[2060]]
def stripe3c60 : Array (List Nat) := #[[],[5958],[],[],[],[],[2775],[1771,7799],[],[6925,7894,7417],[],[],[],[],[],[1026],[],[],[],[],[591]]
def stripe3c61 : Array (List Nat) := #[[],[7375],[],[],[],[],[],[4739,7939],[],[7719,6733],[],[],[],[2761],[],[],[6283],[],[5224,4118]]
def stripe3c62 : Array (List Nat) := #[[],[4304,6863],[],[],[1750],[],[3321],[],[119],[5702,5389],[],[5671],[],[],[7252]]
def stripe3c63 : Array (List Nat) := #[[],[6731],[],[],[],[],[],[],[],[5677],[6413],[1816],[],[],[],[],[1608],[],[4144],[4693],[589,1562]]
def stripe3c64 : Array (List Nat) := #[[],[],[],[7949,6326],[],[],[1244,3286],[5132,1245],[616],[],[],[],[],[],[7213],[7830],[],[],[],[],[596]]
def stripe3c65 : Array (List Nat) := #[[],[],[],[296,6470],[1099],[],[],[3287],[636],[],[6235],[],[],[],[2650],[7831,719]]
def stripe3c66 : Array (List Nat) := #[[5725],[4423,3690,2783],[72],[],[1239],[],[],[],[],[7207,4346],[],[],[],[],[],[],[],[],[],[],[1582]]
def stripe3c67 : Array (List Nat) := #[[],[],[],[],[],[],[1273],[],[286],[5200,6391],[6925],[4138,5641],[],[],[],[1063],[],[],[3708]]
def stripe3c68 : Array (List Nat) := #[[],[2887,3767],[],[],[],[],[1072],[],[],[4829,5712],[],[5677,1304],[],[],[],[],[],[],[3709],[],[597]]
def stripe3c69 : Array (List Nat) := #[[],[],[166,694],[7467],[],[],[1189],[],[],[7239],[],[],[4646],[],[1187],[],[],[],[1554,2067]]
def stripe3c70 : Array (List Nat) := #[[5740],[],[],[7764,1834,3339],[],[],[],[],[],[6222],[4842,6730],[],[5122],[],[],[],[1686]]
def stripe3c71 : Array (List Nat) := #[[],[],[183],[1835],[1666],[],[],[],[],[4691,6731],[],[],[],[],[6795],[643,7238],[],[],[4189]]
def stripe3c72 : Array (List Nat) := #[[],[],[697],[],[],[],[],[1160,5259],[],[5340,234],[],[],[],[],[],[],[1606],[4155],[2050],[],[2054]]
def stripe3c73 : Array (List Nat) := #[[],[],[4636],[4831],[],[],[7978],[],[],[266,4180],[6870,4614],[2632,526]]
def stripe3c74 : Array (List Nat) := #[[],[],[],[5713,7253],[],[],[7979],[4615],[],[],[72,6219],[1244],[4821],[],[],[7250]]
def stripe3c75 : Array (List Nat) := #[[],[4201],[],[5853],[1805],[],[],[],[7947,291],[],[],[735,1033],[5370],[],[],[],[],[],[],[],[523]]
def stripe3c76 : Array (List Nat) := #[[],[6871],[4793],[7240],[],[],[],[1834],[],[],[6733],[1030],[],[],[],[7756],[3205],[],[2198]]
def stripe3c77 : Array (List Nat) := #[[],[],[],[5707],[],[],[],[1835],[],[],[6147],[2055],[],[524],[6702],[7759],[],[],[2199,3086]]
def stripe3c78 : Array (List Nat) := #[[],[],[],[4888],[],[],[],[7460],[],[7242],[4189],[5852],[],[2735],[],[],[],[],[5140,5651],[],[1558]]
def stripe3c79 : Array (List Nat) := #[[],[6947,5849],[],[],[1096],[],[],[],[7771],[4689],[],[2638],[],[],[],[618],[],[],[4220],[],[1546]]
def stripe3c80 : Array (List Nat) := #[[],[],[],[5828],[],[],[],[7971],[],[5852],[],[5160],[],[2768],[],[1098,587],[],[],[4221,5677]]
def stripe3c81 : Array (List Nat) := #[[],[],[],[6153],[],[],[],[7972],[],[],[4688],[781],[4613],[],[],[],[2574,1044],[],[4204],[5199]]
def stripe3c82 : Array (List Nat) := #[[],[3851,5817],[],[285],[],[],[],[],[280],[6764],[6359,4894,6922],[5891],[],[],[],[],[1098]]
def stripe3c83 : Array (List Nat) := #[[5817],[2852,3805],[],[],[1291],[],[],[],[],[],[4692],[],[],[],[],[7248,584],[],[],[5245],[4713]]
def stripe3c84 : Array (List Nat) := #[[],[4899,5674,4362],[],[],[],[],[],[],[7773,292],[],[],[519],[],[2756],[7376,6762],[],[],[],[5736]]
def stripe3c85 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[7788],[5168,7245],[4122],[4355],[],[],[],[],[6172],[],[5756],[],[2087,595]]
def stripe3c86 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[6237],[],[],[2767],[7333],[],[2756,6156],[],[5757,3668,2070],[5121]]
def stripe3c87 : Array (List Nat) := #[[],[],[],[4423,3254],[],[],[1322],[3368,3713,5337],[],[],[],[],[],[],[],[645,7305],[],[],[2178]]
def stripe3c88 : Array (List Nat) := #[[],[],[583],[],[],[],[],[],[7786],[],[6223],[1537,2315],[],[515],[],[7698],[1115,2691]]
def stripe3c89 : Array (List Nat) := #[[],[1828],[],[3892,7251],[],[],[],[1320,4831],[798],[],[269],[78,3307],[],[],[],[5761]]
def stripe3c90 : Array (List Nat) := #[[],[],[],[5847,7435],[],[],[],[],[631],[7273,4656,7750],[],[5379],[],[],[],[],[],[],[5195,4173]]
def stripe3c91 : Array (List Nat) := #[[],[],[7865],[6358],[],[],[],[3880],[],[5899],[],[1293],[],[],[7239],[7249],[1114],[],[2049]]
def stripe3c92 : Array (List Nat) := #[[],[3876],[],[5940],[],[],[],[],[771],[5203],[],[1612,85,4313,1037],[],[],[],[],[],[],[1562]]
def stripe3c93 : Array (List Nat) := #[[],[5923],[],[7763],[],[],[],[],[792],[105],[6890],[2636],[],[],[],[],[3202],[],[3703],[],[524]]
def stripe3c94 : Array (List Nat) := #[[],[],[],[],[1155],[],[],[],[],[],[4701],[213,1606],[5334],[],[],[7809],[3074],[4261],[],[4615]]
def stripe3c95 : Array (List Nat) := #[[],[],[],[],[],[],[2602],[],[797],[7276,6923],[],[524],[],[],[7216],[],[3146],[],[3191],[5195]]
def stripe3c96 : Array (List Nat) := #[[],[7459,4388],[],[7978],[],[],[],[],[],[5191],[4363],[1238],[4653],[],[],[],[],[],[5201,5657]]
def stripe3c97 : Array (List Nat) := #[[],[],[299],[7391],[],[],[3114],[],[804],[5386,7459],[],[],[],[],[],[589],[2572],[],[],[4691]]
def stripe3c98 : Array (List Nat) := #[[],[],[],[7946,5959],[1241,1614],[],[],[5343,7960],[],[],[],[2630,1617],[],[],[],[],[3078]]
def stripe3c99 : Array (List Nat) := #[[],[],[],[7865],[],[],[],[],[],[6698,5343],[6221,6727],[],[],[514],[6704],[],[2567],[],[],[5190]]
def stripe3c100 : Array (List Nat) := #[[],[],[],[],[],[],[2777],[3797],[],[7785,5412],[250],[522],[4828],[],[],[],[3254],[],[],[4654]]
def stripe3c101 : Array (List Nat) := #[[],[],[],[],[],[],[2859],[],[],[],[105,4319,6361],[2054,1750],[],[],[2743],[1101],[1607],[],[5226]]
def stripe3c102 : Array (List Nat) := #[[],[],[],[],[],[],[],[4825],[],[],[4679,108,6411],[1610],[4855],[517],[],[],[2697],[],[],[4656,5122]]
def stripe3c103 : Array (List Nat) := #[[],[],[],[4825],[],[],[],[4907],[],[],[],[2128,591,1545],[5123],[],[],[1209],[3208],[],[1673]]
def stripe3c104 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[5924,7434],[4831],[1751,597],[4857],[519],[7251],[],[],[],[4108],[5192]]
def stripe3c105 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[4874,6873],[727,1618,2133],[],[521],[7353],[],[1206],[],[],[5159]]
def stripe3c106 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[2563,1756,1108],[],[525],[6728,7350],[],[],[],[5712],[4690,5160],[2090]]
def stripe3c107 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[2635,1757],[5335],[526],[],[],[2641,3085],[],[1542],[5225],[1584]]
def stripe3c108 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[2129],[],[727],[],[620],[2563,3152,6192],[],[1665,5166],[5198]]
def stripe3c109 : Array (List Nat) := #[[],[],[],[4394],[],[],[],[],[],[],[],[2827,1290,2130],[],[732],[],[7350],[3081,1665],[],[1543],[5191]]
def stripe3c110 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[2637,4319,792,2269],[],[],[6839],[1132],[2693],[],[5160],[4614],[1578]]
def stripe3c111 : Array (List Nat) := #[[],[],[],[6364],[],[],[],[3882],[],[],[],[584,1095],[],[733],[6841],[7351],[],[],[2179,1564]]
def stripe3c112 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[729],[],[697,1206],[2699],[],[2181,4215,5706],[5162,4679],[2096]]
def stripe3c113 : Array (List Nat) := #[[],[],[],[6410],[],[],[],[],[803],[],[],[1107,1803],[5162],[],[],[],[],[],[5239,5671],[4653,5197]]
def stripe3c114 : Array (List Nat) := #[[],[],[],[6424],[],[],[],[],[],[4858,7210],[],[1241,2271],[],[],[],[],[1721,2637],[],[5737],[4689]]
def stripe3c115 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[2314,729],[4656],[],[],[],[3149,2743],[],[2177],[5228,4688],[2061]]
def stripe3c116 : Array (List Nat) := #[[],[],[],[5899],[1613],[],[],[],[],[4714],[],[1802],[4614],[],[],[],[1718,2643],[],[5751],[4692]]
def stripe3c117 : Array (List Nat) := #[[],[5418],[],[5912],[],[],[],[3883],[],[6906],[],[2120,2777],[],[735],[],[],[2745,3143]]
def stripe3c118 : Array (List Nat) := #[[],[1835],[],[4877,7900],[],[],[],[],[637],[],[],[2826,5341,779],[5337],[],[],[],[],[],[],[4716]]
def stripe3c119 : Array (List Nat) := #[[],[],[],[],[1157],[],[],[],[],[7681],[6678],[2131,1102],[],[2679],[7276],[],[1719],[],[5130]]
def stripe3c120 : Array (List Nat) := #[[],[],[],[8007,1665,4934],[1802],[],[],[],[],[],[6749],[],[],[],[],[1154,7304],[3155,1094]]
def stripe3c121 : Array (List Nat) := #[[],[4907],[],[3911],[],[],[],[5133,1161,1665],[],[6357],[],[2132],[],[],[],[515],[],[],[],[],[590]]
def stripe3c122 : Array (List Nat) := #[[],[2340,4774],[269,810],[3368,3910,1749],[],[],[1163],[],[],[],[],[],[],[],[],[],[3257]]
def stripe3c123 : Array (List Nat) := #[[],[7434],[],[],[],[],[],[3819,4741],[],[],[6675,267],[],[5159],[],[],[],[1554],[4259],[],[],[582]]
def stripe3c124 : Array (List Nat) := #[[],[],[],[7862],[],[],[],[3818,5250],[],[4615,6393],[],[2829],[],[],[],[],[],[4225],[],[5158],[515]]
def stripe3c125 : Array (List Nat) := #[[],[6982,5709],[],[7305,4935],[],[],[762],[],[],[4716],[],[2317],[],[],[6822],[591]]
def stripe3c126 : Array (List Nat) := #[[],[2668],[7702],[7307],[],[],[],[],[],[],[266],[],[],[],[2651],[554],[],[4114],[3151],[],[584]]
def stripe3c127 : Array (List Nat) := #[[],[],[620],[1832,6471,7351],[],[],[678],[],[],[4875,4309],[],[],[],[],[],[],[],[],[1675],[4678]]
def stripe3c128 : Array (List Nat) := #[[],[],[],[6218],[1721],[],[2691],[],[],[],[6164],[1611],[],[],[2723],[7881,695],[],[],[],[],[583]]
def stripe3c129 : Array (List Nat) := #[[],[],[7965],[],[1718],[],[3074],[1832],[],[],[6734],[84,515],[],[],[],[],[1025],[],[1686]]
def stripe3c130 : Array (List Nat) := #[[],[2346],[],[6224],[],[],[735,1069],[5256],[259],[],[],[1036],[],[],[],[],[],[],[1561],[],[594]]
def stripe3c131 : Array (List Nat) := #[[],[4278],[781],[],[],[],[3289],[],[],[5737,7895,4831],[],[],[],[],[],[1095],[2632],[],[],[],[592]]
def stripe3c132 : Array (List Nat) := #[[119],[3911,6762,1786],[],[],[],[],[],[],[],[5204,5898,6435,6728],[],[],[],[],[],[1231]]
def stripe3c133 : Array (List Nat) := #[[],[6839],[],[4741,6274],[4783],[],[],[],[],[],[4317,6429],[3331,1546],[],[2685]]
def stripe3c134 : Array (List Nat) := #[[],[],[778],[5958],[1323,1610],[],[3205,7976],[5340],[],[7971],[],[],[],[],[2742]]
def stripe3c135 : Array (List Nat) := #[[],[],[],[],[1753],[],[],[7287,4620],[],[4654,5225],[],[5701,1541],[5369],[],[],[],[],[],[],[5194]]
def stripe3c136 : Array (List Nat) := #[[],[],[],[3255],[],[],[7915],[4747],[],[],[4124,4633],[5146],[],[],[],[7173],[],[4247],[],[],[519]]
def stripe3c137 : Array (List Nat) := #[[],[4232],[],[3162],[1209],[],[],[3602],[],[4877],[4828],[],[],[],[7307],[],[],[],[],[4680],[522]]
def stripe3c138 : Array (List Nat) := #[[],[3630],[],[7903],[],[],[],[],[],[4181,6659],[106],[2053],[],[],[],[1129],[],[],[],[],[526,2093]]
def stripe3c139 : Array (List Nat) := #[[],[5740],[7949],[],[1103],[],[],[],[],[],[],[5846],[4829],[],[],[552],[],[],[5244],[],[2050,513]]
def stripe3c140 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[4680,6696,5714],[4331],[280],[4615],[],[2630],[],[3084],[],[3196]]
def stripe3c141 : Array (List Nat) := #[[],[],[4831],[4685],[1207],[],[2726],[4745],[7915],[],[],[5130,4118],[5160]]
def stripe3c142 : Array (List Nat) := #[[],[2132],[],[],[],[],[],[],[],[5678],[],[589,4144],[5158],[522],[6663],[],[],[],[3141],[5226]]
def stripe3c143 : Array (List Nat) := #[[],[5446],[677],[7751],[3380],[],[811],[1749],[],[6873],[],[],[],[],[],[678,1157]]
def stripe3c144 : Array (List Nat) := #[[],[],[7757],[5769],[],[],[],[],[],[7382],[6216],[76],[5121],[],[],[],[3211],[],[2066],[],[586]]
def stripe3c145 : Array (List Nat) := #[[],[],[],[],[1669],[],[1247],[7448],[],[7437,6735,93],[4179,6166],[],[],[],[],[],[3156]]
def stripe3c146 : Array (List Nat) := #[[],[4858],[7897],[7353,3864],[],[3307],[],[4823],[],[],[],[4108,5166],[],[],[],[],[],[],[1687]]
def stripe3c147 : Array (List Nat) := #[[],[3665],[],[3663],[],[],[],[7805],[],[7755],[4103,4877],[5364],[4858],[],[],[],[],[],[],[],[1548]]
def stripe3c148 : Array (List Nat) := #[[],[],[250],[7819],[],[],[],[4829],[],[],[4177],[],[],[513],[],[],[1687],[],[],[4613],[1550,587]]
def stripe3c149 : Array (List Nat) := #[[],[],[],[4793],[],[],[],[5129,7427],[],[7170,6871],[],[593,4124],[],[2684],[],[],[],[],[],[],[1539]]
def stripe3page0 : Array (Array (List Nat)) := #[stripe3c0,stripe3c1,stripe3c2,stripe3c3,stripe3c4,stripe3c5,stripe3c6,stripe3c7]
def stripe3page1 : Array (Array (List Nat)) := #[stripe3c8,stripe3c9,stripe3c10,stripe3c11,stripe3c12,stripe3c13,stripe3c14,stripe3c15]
def stripe3page2 : Array (Array (List Nat)) := #[stripe3c16,stripe3c17,stripe3c18,stripe3c19,stripe3c20,stripe3c21,stripe3c22,stripe3c23]
def stripe3page3 : Array (Array (List Nat)) := #[stripe3c24,stripe3c25,stripe3c26,stripe3c27,stripe3c28,stripe3c29,stripe3c30,stripe3c31]
def stripe3page4 : Array (Array (List Nat)) := #[stripe3c32,stripe3c33,stripe3c34,stripe3c35,stripe3c36,stripe3c37,stripe3c38,stripe3c39]
def stripe3page5 : Array (Array (List Nat)) := #[stripe3c40,stripe3c41,stripe3c42,stripe3c43,stripe3c44,stripe3c45,stripe3c46,stripe3c47]
def stripe3page6 : Array (Array (List Nat)) := #[stripe3c48,stripe3c49,stripe3c50,stripe3c51,stripe3c52,stripe3c53,stripe3c54,stripe3c55]
def stripe3page7 : Array (Array (List Nat)) := #[stripe3c56,stripe3c57,stripe3c58,stripe3c59,stripe3c60,stripe3c61,stripe3c62,stripe3c63]
def stripe3page8 : Array (Array (List Nat)) := #[stripe3c64,stripe3c65,stripe3c66,stripe3c67,stripe3c68,stripe3c69,stripe3c70,stripe3c71]
def stripe3page9 : Array (Array (List Nat)) := #[stripe3c72,stripe3c73,stripe3c74,stripe3c75,stripe3c76,stripe3c77,stripe3c78,stripe3c79]
def stripe3page10 : Array (Array (List Nat)) := #[stripe3c80,stripe3c81,stripe3c82,stripe3c83,stripe3c84,stripe3c85,stripe3c86,stripe3c87]
def stripe3page11 : Array (Array (List Nat)) := #[stripe3c88,stripe3c89,stripe3c90,stripe3c91,stripe3c92,stripe3c93,stripe3c94,stripe3c95]
def stripe3page12 : Array (Array (List Nat)) := #[stripe3c96,stripe3c97,stripe3c98,stripe3c99,stripe3c100,stripe3c101,stripe3c102,stripe3c103]
def stripe3page13 : Array (Array (List Nat)) := #[stripe3c104,stripe3c105,stripe3c106,stripe3c107,stripe3c108,stripe3c109,stripe3c110,stripe3c111]
def stripe3page14 : Array (Array (List Nat)) := #[stripe3c112,stripe3c113,stripe3c114,stripe3c115,stripe3c116,stripe3c117,stripe3c118,stripe3c119]
def stripe3page15 : Array (Array (List Nat)) := #[stripe3c120,stripe3c121,stripe3c122,stripe3c123,stripe3c124,stripe3c125,stripe3c126,stripe3c127]
def stripe3page16 : Array (Array (List Nat)) := #[stripe3c128,stripe3c129,stripe3c130,stripe3c131,stripe3c132,stripe3c133,stripe3c134,stripe3c135]
def stripe3page17 : Array (Array (List Nat)) := #[stripe3c136,stripe3c137,stripe3c138,stripe3c139,stripe3c140,stripe3c141,stripe3c142,stripe3c143]
def stripe3page18 : Array (Array (List Nat)) := #[stripe3c144,stripe3c145,stripe3c146,stripe3c147,stripe3c148,stripe3c149]
def table3 (k : Nat) : Array (List Nat) := if k < 150 then (if k < 72 then (if k < 32 then (if k < 16 then (if k < 8 then (stripe3page0[k%8]?.getD #[]) else (stripe3page1[k%8]?.getD #[])) else (if k < 24 then (stripe3page2[k%8]?.getD #[]) else (stripe3page3[k%8]?.getD #[]))) else (if k < 48 then (if k < 40 then (stripe3page4[k%8]?.getD #[]) else (stripe3page5[k%8]?.getD #[])) else (if k < 56 then (stripe3page6[k%8]?.getD #[]) else (if k < 64 then (stripe3page7[k%8]?.getD #[]) else (stripe3page8[k%8]?.getD #[]))))) else (if k < 112 then (if k < 88 then (if k < 80 then (stripe3page9[k%8]?.getD #[]) else (stripe3page10[k%8]?.getD #[])) else (if k < 96 then (stripe3page11[k%8]?.getD #[]) else (if k < 104 then (stripe3page12[k%8]?.getD #[]) else (stripe3page13[k%8]?.getD #[])))) else (if k < 128 then (if k < 120 then (stripe3page14[k%8]?.getD #[]) else (stripe3page15[k%8]?.getD #[])) else (if k < 136 then (stripe3page16[k%8]?.getD #[]) else (if k < 144 then (stripe3page17[k%8]?.getD #[]) else (stripe3page18[k%8]?.getD #[])))))) else #[]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_0 : stripeOK dis X3 Y3 table3 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_1 : stripeOK dis X3 Y3 table3 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_2 : stripeOK dis X3 Y3 table3 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_3 : stripeOK dis X3 Y3 table3 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_4 : stripeOK dis X3 Y3 table3 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_5 : stripeOK dis X3 Y3 table3 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_6 : stripeOK dis X3 Y3 table3 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_7 : stripeOK dis X3 Y3 table3 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_8 : stripeOK dis X3 Y3 table3 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_9 : stripeOK dis X3 Y3 table3 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_10 : stripeOK dis X3 Y3 table3 10 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_11 : stripeOK dis X3 Y3 table3 11 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_12 : stripeOK dis X3 Y3 table3 12 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_13 : stripeOK dis X3 Y3 table3 13 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_14 : stripeOK dis X3 Y3 table3 14 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_15 : stripeOK dis X3 Y3 table3 15 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_16 : stripeOK dis X3 Y3 table3 16 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_17 : stripeOK dis X3 Y3 table3 17 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_18 : stripeOK dis X3 Y3 table3 18 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_19 : stripeOK dis X3 Y3 table3 19 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip3_20 : stripeOK dis X3 Y3 table3 20 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem stripAll3 (b : Fin 21) : stripeOK dis X3 Y3 table3 b = true := by
  fin_cases b
  · exact strip3_0
  · exact strip3_1
  · exact strip3_2
  · exact strip3_3
  · exact strip3_4
  · exact strip3_5
  · exact strip3_6
  · exact strip3_7
  · exact strip3_8
  · exact strip3_9
  · exact strip3_10
  · exact strip3_11
  · exact strip3_12
  · exact strip3_13
  · exact strip3_14
  · exact strip3_15
  · exact strip3_16
  · exact strip3_17
  · exact strip3_18
  · exact strip3_19
  · exact strip3_20
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_0 : classPiece forb table3 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_1 : classPiece forb table3 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_2 : classPiece forb table3 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_3 : classPiece forb table3 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_4 : classPiece forb table3 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_5 : classPiece forb table3 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_6 : classPiece forb table3 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_7 : classPiece forb table3 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_8 : classPiece forb table3 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part3_9 : classPiece forb table3 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem partAll3 (b : Fin 10) : classPiece forb table3 b = true := by
  fin_cases b
  · exact part3_0
  · exact part3_1
  · exact part3_2
  · exact part3_3
  · exact part3_4
  · exact part3_5
  · exact part3_6
  · exact part3_7
  · exact part3_8
  · exact part3_9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf3 : Cap dis forb X3 Y3 := stripeBound (stripesAreCliques forb table3 partAll3) stripAll3
def stripe4c0 : Array (List Nat) := #[[],[],[299,3669],[6952],[1805],[],[519],[540],[7752],[5853],[6223],[],[4821,7706],[],[7239],[],[],[],[2689],[2086],[593]]
def stripe4c1 : Array (List Nat) := #[[],[],[],[5763,2829],[1669],[],[4394],[4611,6150],[],[5203],[],[],[],[],[],[7351,2177],[713,2632,4609,1629],[],[],[4678]]
def stripe4c2 : Array (List Nat) := #[[],[],[],[3663],[2344,221],[],[],[6869],[],[],[],[1244,2635],[5158],[18],[],[7756],[4232,4793],[7298],[4619,2573],[4679]]
def stripe4c3 : Array (List Nat) := #[[],[],[],[],[1027],[],[296],[6281,2562],[],[],[38,4319],[2826],[7705],[1],[],[],[2645,4278],[],[],[2066,7762,4654]]
def stripe4c4 : Array (List Nat) := #[[],[],[4747],[],[2315],[3883],[4392,649],[6873],[],[],[],[],[4646],[],[7863],[6216],[],[6792,7208],[2693],[5228,7698],[515]]
def stripe4c5 : Array (List Nat) := #[[],[],[781,8006,267],[7816],[2856],[],[2859],[4622,6786],[],[],[],[2271,1101],[],[],[],[2231],[2177,4683,93,6283]]
def stripe4c6 : Array (List Nat) := #[[5817],[7978,3851,5958],[],[],[1323,590],[],[],[],[],[7971,7170,4388,6764],[],[],[],[1743],[7862],[1612],[72]]
def stripe4c7 : Array (List Nat) := #[[],[],[],[],[],[],[2086],[3203,6785],[7947],[7434,582],[],[2261],[2066],[],[1642,7726,6704],[515],[1607],[],[],[7685],[586]]
def stripe4c8 : Array (List Nat) := #[[],[],[1206],[],[],[],[],[518,6440,5337,6659],[],[7946,5389],[7258],[1546],[],[],[],[1154],[3152,4225],[],[],[5191,4656]]
def stripe4c9 : Array (List Nat) := #[[],[4304,7459],[6280],[5959,5416,2650,1238,779],[],[],[],[],[],[5200],[],[1033],[],[2762],[],[1098,1642],[],[],[4712]]
def stripe4c10 : Array (List Nat) := #[[],[1621],[4394],[4376],[137,1099,1721],[],[],[4225,5343],[],[],[269],[2636],[],[515],[],[],[2699,2132,3078]]
def stripe4c11 : Array (List Nat) := #[[],[6787],[1290],[2120],[136],[4929],[2177],[137,3368],[],[],[],[1537],[],[],[2651],[7193,1641],[1554,1044],[4153]]
def stripe4c12 : Array (List Nat) := #[[],[6220,7718],[],[2231],[1103,2118],[],[3880,1322],[6955],[],[7719],[7752],[2638],[],[725,20],[],[1066],[],[],[2574]]
def stripe4c13 : Array (List Nat) := #[[],[],[],[1206,5828],[810,1753,2630],[],[],[3286,5643,4739],[],[],[],[2268],[],[],[6839],[1026,76],[1099],[],[],[],[3]]
def stripe4c14 : Array (List Nat) := #[[],[],[1291,7897,6735],[3163,7437],[2123],[3370],[],[],[],[],[213],[2053],[],[214],[],[1209],[602,1608],[7299],[2696]]
def stripe4c15 : Array (List Nat) := #[[],[6839],[],[2631,7900],[2230],[],[2347],[],[],[],[6216,7698],[733,1238,2118],[5123],[],[],[620],[645],[6795]]
def stripe4c16 : Array (List Nat) := #[[],[3364],[4877],[6869,6364],[],[],[1030],[],[],[617],[4122,4692,5202],[],[7685],[],[],[6838],[1606,7816],[6793]]
def stripe4c17 : Array (List Nat) := #[[],[],[620],[5899,7865],[],[],[],[],[],[4714,6947],[],[781,1606],[],[1143],[],[1576,589],[3767,2567],[7301],[],[],[590]]
def stripe4c18 : Array (List Nat) := #[[],[],[108],[2347,7175,1350],[2773],[4904],[3799],[5769],[],[],[],[1290],[],[],[],[1611],[1719,4611,3665],[],[],[2118],[20]]
def stripe4c19 : Array (List Nat) := #[[],[6440,4687],[3786,72],[2139],[327,2858],[],[],[4829],[],[],[],[],[],[],[7786],[129],[3664,2133,4167,642,2691]]
def stripe4c20 : Array (List Nat) := #[[],[5765],[4793],[7389],[2231],[],[],[6357],[],[6731],[266],[526],[],[],[],[1095],[],[7171,6704],[1543],[2141],[582]]
def stripe4c21 : Array (List Nat) := #[[],[],[],[],[1209],[],[3074,4225],[5846,4741,2068],[],[],[6922],[729,2773],[5160],[],[],[],[1115,534],[],[],[5225],[583]]
def stripe4c22 : Array (List Nat) := #[[],[],[],[6274,3368,7307],[1614,2829],[],[],[1160,2858,3883,2179,5633,5126],[],[],[],[2269],[],[213],[],[2153],[],[7170]]
def stripe4c23 : Array (List Nat) := #[[],[],[],[3669,5447],[1834],[],[7893,1757],[4109,5259,4615],[],[5225],[4698],[1026,1616],[],[],[6226,7816],[],[4179]]
def stripe4c24 : Array (List Nat) := #[[],[],[4180],[7435],[1607],[],[],[648,5253,6443],[],[5712],[3797],[],[7901],[526],[6273],[2118,6237],[],[],[1541],[],[595]]
def stripe4c25 : Array (List Nat) := #[[],[5418,7976,5817],[183],[],[2742],[],[],[],[],[6735],[7893],[2561,2133],[],[735],[],[],[4739],[6663,4134],[2572,2066]]
def stripe4c26 : Array (List Nat) := #[[],[],[6955],[713,76],[1157,641],[],[3585],[5334],[803],[],[70,5710,6361],[2129,2634],[],[733]]
def stripe4c27 : Array (List Nat) := #[[],[5446],[7453,185],[4825],[1718],[],[3202],[5133,2582,3287,2347,1832],[],[7382],[],[2563],[7893],[],[],[],[],[7297]]
def stripe4c28 : Array (List Nat) := #[[5901],[],[],[4180],[],[],[],[],[],[5191,4875,5898],[4894,4187,6746],[],[7686],[],[2233],[],[3211],[],[4215],[5192,4693]]
def stripe4c29 : Array (List Nat) := #[[],[2768,6923],[5447],[5131,6785,7467],[],[],[],[5853],[],[4689],[],[1802],[],[1732],[],[],[4281,2574,1206],[],[],[],[592]]
def stripe4c30 : Array (List Nat) := #[[],[],[],[],[588],[],[],[],[],[6923],[105,6675,6237],[1293],[],[],[2650],[7250,1537],[4685],[],[5239,5671],[4691],[523]]
def stripe4c31 : Array (List Nat) := #[[],[],[7757],[],[],[],[],[4747],[],[779],[7243,7949],[85],[],[519],[1596],[2154,591],[1627,4679],[],[4220],[4689],[1556]]
def stripe4c32 : Array (List Nat) := #[[],[4232],[4810],[5769,6424,4831],[3331],[],[],[],[631],[4656],[],[],[],[2768],[7307],[],[2062,2693],[],[5706],[],[2060]]
def stripe4c33 : Array (List Nat) := #[[],[7893],[1207],[],[],[],[],[223],[7740],[],[5341,6727,4168],[],[],[],[6229],[5650],[],[],[1675,2563],[7760,4716],[591]]
def stripe4c34 : Array (List Nat) := #[[],[5849],[6857],[],[808,267,2179],[],[],[2690],[],[6357],[7242],[],[5335],[],[2666,2119],[719,2120],[3],[],[],[],[2]]
def stripe4c35 : Array (List Nat) := #[[],[],[],[4793,4292,7305],[725,2826],[],[],[],[],[],[4179,5200],[1750],[],[514],[2230,7252],[5717,1719],[],[],[2691,1542]]
def stripe4c36 : Array (List Nat) := #[[],[4201,3368],[1094,5713],[],[2859],[],[1160],[6149],[],[5204,7894,4654],[],[2120],[],[521],[],[1610],[],[6694],[2690]]
def stripe4c37 : Array (List Nat) := #[[],[],[697],[4747],[2632],[],[3286],[6871,3882],[],[71,5340],[],[],[],[],[6182],[1063],[3589,590,2061,4102],[],[2050]]
def stripe4c38 : Array (List Nat) := #[[6923],[],[6326],[587],[],[],[],[6658],[],[4877],[4874],[1617],[],[],[],[6841],[],[],[5757],[2156,7705,4614],[22,1562]]
def stripe4c39 : Array (List Nat) := #[[],[],[4691],[7978],[2827],[],[4395],[4825],[],[266],[6221],[78,593,2132,2774],[4829],[],[],[],[],[],[2566],[5122]]
def stripe4c40 : Array (List Nat) := #[[],[2887,3690],[6410,617],[5958,3339],[],[],[],[4831,732],[581],[],[],[1757,2317],[],[],[6739],[],[],[],[],[4688],[589]]
def stripe4c41 : Array (List Nat) := #[[],[2745],[],[2653,4685],[],[],[],[],[792],[7459],[6678],[2131,522,1756],[],[1128],[],[],[3654,1114,3254],[],[],[],[525]]
def stripe4c42 : Array (List Nat) := #[[],[],[],[6153],[4768],[],[],[6787],[],[],[4317],[5651,524],[],[215],[],[],[7305,185],[],[5224,2565,2070,1564],[],[1038]]
def stripe4c43 : Array (List Nat) := #[[],[2852],[],[4741,8007],[1207],[],[7978,1247],[1244,28],[],[5386,4181],[7947],[],[],[],[7174],[7305],[],[],[2567]]
def stripe4c44 : Array (List Nat) := #[[6839],[3154],[],[7764],[],[],[7976],[1029],[],[4693],[72,7773,5386],[],[],[],[2665,1081],[7698,7249],[1094],[6662]]
def stripe4c45 : Array (List Nat) := #[[],[],[4636],[1834,2745],[],[],[],[],[],[],[7259],[2314],[],[],[],[1718,6327],[3150,1225],[],[2051,1673],[4690,2105],[93]]
def stripe4c46 : Array (List Nat) := #[[],[],[],[],[],[3110],[],[3880,6151],[],[],[],[2777,2315],[],[],[2743,1721,7761],[1666,643],[4737],[],[1554],[],[513,90]]
def stripe4c47 : Array (List Nat) := #[[],[],[810],[2315,7249,6470],[182,2689,1239],[],[3205],[5928],[],[],[5845,7751],[1104],[],[513],[],[],[1098]]
def stripe4c48 : Array (List Nat) := #[[],[],[],[7751,3254],[1862],[],[1163],[6657,1749],[],[7276],[6870],[],[],[],[],[],[201,4682],[7210],[2067],[7750],[524]]
def stripe4c49 : Array (List Nat) := #[[],[],[],[7763,5912,7253],[],[],[1244],[5428,4823,4309,7427,2777],[],[7239],[6413],[82,1541],[4615]]
def stripe4c50 : Array (List Nat) := #[[],[],[],[2317],[296,2263],[],[3289,129],[5129],[],[5677],[5340],[1547],[7687],[],[],[],[2643],[],[2697],[5196,7751]]
def stripe4c51 : Array (List Nat) := #[[],[5839],[7965],[5940],[4867],[],[2563],[4620,7459],[],[7245],[],[4118,1816],[],[1199],[],[],[],[],[3176,5146,4179]]
def stripe4c52 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[291],[7754,5228,602],[4688,6235],[2637,1545],[],[2767],[7762],[1667,7758],[],[],[3708],[],[19]]
def stripe4c53 : Array (List Nat) := #[[],[6863],[],[7862],[],[],[2693,3714,2261],[],[],[7947,6873],[],[],[],[726],[1062],[],[4791,4177],[],[2570],[5190],[91]]
def stripe4c54 : Array (List Nat) := #[[],[5674,3876,7207],[],[5400],[],[],[2775],[],[],[5737,5168],[],[5641,1098,3843],[4613],[],[],[],[7855],[],[5189,4108]]
def stripe4c55 : Array (List Nat) := #[[],[],[],[2141,1554,1290],[],[],[],[6952],[],[],[7169,267],[2562],[],[],[7350],[7258],[4738,77],[],[],[4613,5160],[2087]]
def stripe4c56 : Array (List Nat) := #[[],[],[],[6955],[1802],[],[1672],[3202,5940,6367,537,2693],[],[],[],[],[],[],[],[6736],[694,4279,5645],[],[1665,2569],[],[70]]
def stripe4c57 : Array (List Nat) := #[[],[2699,4278],[4423,6234],[],[],[],[1069],[],[],[],[3668,4691],[],[],[2664],[],[7238,2233,6151],[3714],[],[1672],[],[71]]
def stripe4c58 : Array (List Nat) := #[[308],[6731,2256,4815],[6471],[326],[],[],[],[7799],[],[],[],[1102],[],[2223],[],[],[2127,2563,3766,3205,7810]]
def stripe4c59 : Array (List Nat) := #[[],[],[],[296],[2122,1101],[],[3111,2346],[4907],[],[6222],[71],[2054],[],[727],[],[7809],[3595],[7206],[2181]]
def stripe4c60 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[804],[105,603],[],[2128],[],[2629],[6793,1644],[],[3146],[],[5677],[7773,5162],[522,2580,75]]
def stripe4c61 : Array (List Nat) := #[[],[],[3883],[4422,7946],[],[],[1832,3370,213],[5763],[],[],[],[727,14],[],[],[],[78,5714],[4790,2244,4235],[],[2562]]
def stripe4c62 : Array (List Nat) := #[[],[],[],[1114],[1538],[],[],[1834],[],[5126],[7771,6749],[2775],[],[19],[],[],[1721,4103,4684],[4114,7169],[],[4646]]
def stripe4c63 : Array (List Nat) := #[[],[],[7865,6169],[1154,695],[],[3905],[],[7960],[],[],[4189,5387,6873,7188],[1751,5364],[],[1640],[],[],[],[],[],[],[519]]
def stripe4c64 : Array (List Nat) := #[[],[5901],[],[7351],[],[3644],[],[2263,4745],[7381],[],[],[2827],[],[],[],[],[79],[],[5244,2179],[2120,4615,7708],[1]]
def stripe4c65 : Array (List Nat) := #[[],[],[],[],[],[],[4309,1541],[],[],[778,7207,7755],[7187],[],[],[217],[2617,6728],[],[3715],[],[],[2119,5123,7686],[1582]]
def stripe4c66 : Array (List Nat) := #[[],[],[],[],[],[],[],[2070,7272],[7788],[],[],[3643,4340],[7903],[729],[],[],[6304],[],[3157],[7763],[2090,2606,1062,1596]]
def stripe4c67 : Array (List Nat) := #[[],[],[],[],[],[],[38],[1554,4110],[],[4178],[4828],[],[],[],[],[6792,6229],[4101],[],[4733,3597],[],[2585,2054,78]]
def stripe4c68 : Array (List Nat) := #[[],[],[],[],[],[],[],[2579],[],[7785],[5210,4365],[],[2107],[3],[],[1231],[4680,91,586,7188],[],[4165,5226],[],[518]]
def stripe4c69 : Array (List Nat) := #[[4929,6747],[4907,1863],[6941,7773],[3338,1749],[1291],[],[],[],[7206],[6762],[],[],[],[],[1153],[697],[],[],[],[],[72]]
def stripe4c70 : Array (List Nat) := #[[],[7494],[],[],[],[],[],[7965],[7786],[6220,7385,7895],[],[792,5379],[],[2679],[],[],[131,7208],[],[4204,5651],[],[587]]
def stripe4c71 : Array (List Nat) := #[[],[],[],[],[811],[3090],[],[],[],[4180,269],[4363,6733,7434],[79],[],[518],[2630],[6170],[4168],[],[],[5195]]
def stripe4c72 : Array (List Nat) := #[[],[],[778],[],[2178],[3201],[1756],[],[],[],[],[],[],[],[2153,7213],[695,6749,7259],[3780,3257],[],[],[4680,5159],[514]]
def stripe4c73 : Array (List Nat) := #[[],[3630],[7949],[7391],[],[],[299],[5340],[],[4716,6698],[],[587,2119,4144],[2261,5334],[517],[],[],[],[],[2699]]
def stripe4c74 : Array (List Nat) := #[[],[],[7246],[5446],[591],[],[],[],[],[],[6658],[589],[],[],[],[207,1157],[3720,2743,1025],[],[4200],[7764],[1037]]
def stripe4c75 : Array (List Nat) := #[[],[4316,2829],[5406],[6983,3892],[183,2124],[],[],[1161],[],[4309,5713],[],[11],[],[1661],[],[5716],[],[],[],[7752]]
def stripe4c76 : Array (List Nat) := #[[],[],[],[4804],[1096],[],[],[],[],[108,5412],[5406,4701],[1107],[],[1231],[7785],[],[],[],[5140,3191,4118],[5194],[597]]
def stripe4c77 : Array (List Nat) := #[[286],[1835,2132,2783],[6982],[3864,7240,2858,7686],[266,3380],[],[7809],[1320],[],[],[],[],[],[],[],[6858]]
def stripe4c78 : Array (List Nat) := #[[202],[],[],[4691,5713,3780],[3759],[],[],[7453],[],[],[],[],[],[],[6228,7216,6741],[],[3085,5134],[],[3703,4124,3151]]
def stripe4c79 : Array (List Nat) := #[[119],[2340,7434],[],[],[],[],[],[],[],[4831,6696,7210,7750,4134,5852],[],[],[],[],[6864,7273],[],[3143,7725],[],[],[],[594]]
def stripe4c80 : Array (List Nat) := #[[6762,7350],[],[5658],[643,1835,7949],[220],[],[],[],[],[93],[],[],[],[],[1608],[6227],[697,4166],[4225,6701]]
def stripe4c81 : Array (List Nat) := #[[],[3721],[],[],[2049,5],[4665],[3623],[3797],[],[],[7946],[],[4614],[],[7304],[],[1718],[4156],[2177],[4692],[1564]]
def stripe4c82 : Array (List Nat) := #[[5740],[7979,2346,5327],[106,7494],[2233],[],[],[],[],[],[7273],[],[2829],[5333],[],[1042],[38],[4687,583]]
def stripe4c83 : Array (List Nat) := #[[],[],[5723,6346],[],[],[],[],[26],[756,7773],[],[],[],[],[2761],[6762,7251],[],[75,2641,6172,7214],[],[3141]]
def stripe4c84 : Array (List Nat) := #[[7258],[7350,1828],[],[1665,4877,7760],[2743],[],[],[],[],[7756],[5190,6411],[],[],[],[2156],[],[],[],[],[2154],[584]]
def stripe4c85 : Array (List Nat) := #[[5953],[],[694,4894],[6471,7819,838],[],[],[],[6954,2181],[],[4680,6733],[],[1803,1095],[],[],[],[6746],[1207]]
def stripe4c86 : Array (List Nat) := #[[244],[],[4831,5853],[4916,3598,1309],[],[],[],[5418,1835,2051,5847],[],[],[],[84,1241,519],[7900]]
def stripe4c87 : Array (List Nat) := #[[5441],[],[4701],[4935],[],[],[1072],[7287],[],[7246,5924],[108],[],[],[1220],[6352,6841],[1206,6740]]
def stripe4c88 : Array (List Nat) := #[[],[7382,5740],[5815],[6954],[],[],[4134],[6283],[],[],[4877,7435],[584,2130],[4831],[],[],[1606],[2745,3074]]
def stripe4c89 : Array (List Nat) := #[[],[5198],[],[7353],[1613],[3285],[],[5122],[],[5343,6659],[],[1611],[],[],[],[2230],[4176],[],[2561],[4713,2138,7706]]
def stripe4c90 : Array (List Nat) := #[[],[],[269],[5642,6741,7903],[1241],[],[],[],[],[5702],[4177],[2631],[4653],[],[7817],[584,6283],[],[],[4221],[],[1576]]
def stripe4c91 : Array (List Nat) := #[[],[],[6430],[1098,6224],[],[],[],[1049,5641,7924],[],[5714],[7244],[],[],[2117],[],[],[],[],[3643,4665],[],[2579]]
def stripe4c92 : Array (List Nat) := #[[],[6947],[],[603],[],[],[],[],[7186],[7437,618,6728],[6941,7238],[],[],[],[],[79],[133,1154],[],[5756],[],[1539,2561]]
def stripe4c93 : Array (List Nat) := #[[],[3767],[6364],[3910],[70],[],[3715],[3092,4395,6789,139],[],[4829],[],[515],[],[],[],[6329],[],[6785],[],[],[2570]]
def stripe4c94 : Array (List Nat) := #[[],[5923],[],[5316,285,2826,3255],[1666],[],[811],[6442],[],[6871],[],[595,2630],[5121],[],[],[],[2126,1155]]
def stripe4c95 : Array (List Nat) := #[[],[],[],[6452],[],[],[],[],[119],[],[4633],[1037],[],[2256],[],[1102],[2637,6831,4178,3208],[],[5737],[],[1035,588,2093]]
def stripe4c96 : Array (List Nat) := #[[7434],[4176],[],[],[],[],[],[7293],[],[4691],[4382,5145],[],[7708],[1226],[2138,7353,1719,7750],[],[589],[],[],[],[596]]
def stripe4c97 : Array (List Nat) := #[[],[],[5918],[5847],[3828],[3371],[],[5637,1050,735],[],[],[6147,3669,4103],[3086],[],[],[],[6346],[5280],[6702]]
def stripe4c98 : Array (List Nat) := #[[],[],[],[],[],[],[],[7448],[],[],[],[3141,5166,4108],[4656],[1184],[],[6172],[3594,4181],[],[3688],[5199],[1083]]
def stripe4c99 : Array (List Nat) := #[[],[4423,7809],[],[6738],[2631],[],[733],[],[],[5899,6925],[],[],[],[],[7276,6663],[6739],[2572,183],[],[],[5226],[517]]
def stripe4c100 : Array (List Nat) := #[[280],[3399],[5899],[6740],[1610,80,1350,4404],[],[],[5256],[],[],[],[],[],[2152],[],[],[2639,3585,3155]]
def stripe4c101 : Array (List Nat) := #[[7489],[],[],[],[],[],[],[7804],[],[],[106,7453],[5189,4138],[2105],[1696],[],[],[7299,1043],[],[5211],[],[2599]]
def stripe4c102 : Array (List Nat) := #[[],[],[],[],[],[],[],[5762],[],[7681,5165],[3666],[4852],[],[2167],[6702,7685],[],[6725,7194,7705],[4155],[4684]]
def stripe4c103 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[7228],[569,6182,90],[5650,6219],[],[],[1660],[2742],[7881],[],[],[4690,2068],[5121],[2067]]
def stripe4c104 : Array (List Nat) := #[[175],[],[],[4620],[],[],[560],[7972,5642],[],[],[],[5677,4867,5140],[],[],[],[552],[],[],[5751,4138],[],[1081]]
def stripe4c105 : Array (List Nat) := #[[207],[2375],[7813],[4109,5428,1225],[838,1750,4783],[],[2344],[7971],[],[],[],[],[],[],[],[],[2124,3659]]
def stripe4c106 : Array (List Nat) := #[[],[],[5322],[],[4340],[],[],[4916],[636],[],[4636],[],[],[1232],[],[],[7237,6156,7719,2756,3081],[],[5201]]
def stripe4c107 : Array (List Nat) := #[[160],[],[],[],[],[],[7698],[3073],[],[],[],[5876],[],[],[],[],[514],[],[4732,5657,1562],[],[1546,2107,2617,1084]]
def stripe4c108 : Array (List Nat) := #[[6201],[],[5202,5959],[6326],[4256],[],[],[],[286],[],[],[],[],[2244],[7376],[6235,5761,7173],[3660],[],[5736],[],[2073]]
def stripe4c109 : Array (List Nat) := #[[],[],[],[],[2745,2374],[],[],[],[],[7242],[5201],[],[],[2684],[7248],[618],[1100,4741,4233,605],[],[],[2139],[79,521]]
def stripe4c110 : Array (List Nat) := #[[327],[],[],[],[4677],[],[1581],[5852,4618],[637],[],[5146],[1247],[],[2756],[6795],[7304,6684]]
def stripe4c111 : Array (List Nat) := #[[],[4899],[],[532],[3892],[],[],[],[280],[7720],[5917],[4165,5846,5130],[],[2720],[],[],[3149],[],[3196]]
def stripe4c112 : Array (List Nat) := #[[],[],[],[],[],[3129],[],[],[],[59],[7750,5708,7382],[],[],[],[],[],[],[],[5701,3662,2049],[7761,4714,5197],[1558,2050]]
def stripe4c113 : Array (List Nat) := #[[],[6435,6696,7273],[],[5707,5196,6218],[4355],[],[],[],[292],[6223],[],[],[],[1737],[],[],[5295],[],[5166,4727]]
def stripe4c114 : Array (List Nat) := #[[],[],[],[],[],[4155],[],[3091],[104],[],[6730],[4124],[],[2208],[],[7350,6662],[3202],[7207],[],[2153],[2571,76]]
def stripe4c115 : Array (List Nat) := #[[],[],[5834],[3883],[],[3368],[],[221,810],[],[],[3602,7770],[2632],[4828],[],[1084],[],[1665,4180],[6661],[1561]]
def stripe4c116 : Array (List Nat) := #[[],[2643],[],[],[],[],[],[7412,7],[],[],[5125],[],[7698],[],[2141],[2156],[3156],[],[3197,5130],[5198,2108],[2117]]
def stripe4c117 : Array (List Nat) := #[[],[],[],[],[],[],[2777],[3602,4394,6870,6364],[],[],[4679],[3597,735],[2086,5159],[22],[],[],[4610],[],[2571],[7687]]
def stripe4c118 : Array (List Nat) := #[[],[],[],[201,6340],[4417],[],[],[],[124],[],[],[3828],[],[2255],[],[6681],[6213,5691,531,7689]]
def stripe4c119 : Array (List Nat) := #[[326],[],[4298],[7495],[3744],[],[],[7749,4404],[],[],[],[],[],[1744],[],[7759],[3268,2635,2130]]
def stripe4c120 : Array (List Nat) := #[[5725,291],[],[],[797],[],[],[],[],[7227],[],[],[4355,1108],[],[1093],[],[1101],[],[],[3086,4144]]
def stripe4c121 : Array (List Nat) := #[[259],[],[],[5815],[],[],[2691,1673],[],[],[5738],[],[1612,597],[],[1605,523],[],[],[],[],[5195],[],[1550,2586]]
def stripe4c122 : Array (List Nat) := #[[],[],[],[],[],[],[],[5132,7292],[],[],[6164],[3316,2639],[],[],[],[],[5189,7178,6667],[],[],[5158,7765],[18,2070,1543]]
def stripe4c123 : Array (List Nat) := #[[],[],[7369,4382],[5202,6410],[3232],[],[],[],[125],[],[],[],[],[],[],[6225,5834,7248,6727],[],[],[5641,3668],[2107]]
def stripe4c124 : Array (List Nat) := #[[],[],[7881],[1043],[3316],[4394],[],[1665,5250],[],[],[6734,6166],[],[5162],[524,2],[],[],[5701,6277]]
def stripe4c125 : Array (List Nat) := #[[],[6982],[6224,5416],[4423,6358,7251],[1293,4916],[],[],[],[616],[],[6429],[13],[],[1225],[],[],[3658]]
def stripe4c126 : Array (List Nat) := #[[],[7298,3792,6470],[3911],[4394,1832],[4165],[],[],[],[285],[],[],[280],[],[2250],[],[],[2059,3593]]
def stripe4c127 : Array (List Nat) := #[[4907,5418,208],[5411],[],[],[3141],[],[],[7460],[],[],[],[],[],[],[1083],[1743],[],[],[3709]]
def stripe4c128 : Array (List Nat) := #[[],[],[],[3911,5853],[],[],[651],[4392,7939],[],[5637],[4181,7383],[1030,213,591],[5337],[],[],[],[],[],[],[],[1548]]
def stripe4c129 : Array (List Nat) := #[[],[],[5769],[],[3393],[],[2600],[2265,3713,651],[],[],[],[5341],[],[],[],[],[5180,22,3084,6816],[],[],[],[2076]]
def stripe4c130 : Array (List Nat) := #[[],[1744],[],[],[],[4417,3132],[735],[7237],[],[],[],[],[],[1711],[6764],[554],[],[],[4189],[],[2096]]
def stripe4c131 : Array (List Nat) := #[[],[4141],[],[],[],[],[],[],[244],[],[5211],[4665],[],[2173],[],[1575],[7343],[],[],[],[1605,1042,2057]]
def stripe4c132 : Array (List Nat) := #[[],[],[],[],[4852],[],[],[7805],[],[],[4614,4124],[5657,5146],[],[],[],[],[7840,2570],[],[],[],[1093,2565,1584]]
def stripe4c133 : Array (List Nat) := #[[],[6762,3665],[4935],[727,2742,3142],[],[3393],[1582,7979],[1245,7966],[7771],[],[],[],[],[1738]]
def stripe4c134 : Array (List Nat) := #[[],[3280],[1130],[],[],[],[],[],[798],[4900],[],[],[],[2735],[1627,6737,7760],[7194,1129,587],[],[],[4677],[],[2605]]
def stripe4c135 : Array (List Nat) := #[[6465,285],[4934,5709],[],[],[],[],[],[],[],[6435,7786],[],[1618,4313,3331,5160],[],[1655],[],[],[],[],[3132]]
def stripe4c136 : Array (List Nat) := #[[104],[],[3870],[4174,6280],[],[],[],[],[],[],[6925,4831],[5852,1036,779,1610],[],[],[],[6795],[],[],[],[7771],[526]]
def stripe4c137 : Array (List Nat) := #[[124],[7375],[7702],[],[3905],[],[],[],[],[],[6359],[5891],[],[],[],[],[7328,7699,20,6186],[],[],[],[2600]]
def stripe4c138 : Array (List Nat) := #[[196],[7242,4388,2668,6351],[],[],[3247],[],[],[],[771],[],[],[1304],[],[],[7725],[],[],[],[3653,4173,5722]]
def stripe4c139 : Array (List Nat) := #[[],[3805,2608],[],[],[3843],[],[2602],[],[],[4615],[],[5335],[2108],[1149],[],[6281],[6319],[],[],[],[2629]]
def stripe4c140 : Array (List Nat) := #[[321],[4362],[],[],[],[],[558,3114,3624],[],[797],[],[],[5701,4319],[],[2685],[],[],[5807,6192]]
def stripe4c141 : Array (List Nat) := #[[],[6871,3911],[],[4888],[3653],[],[],[7784,4107,6365],[],[5678],[],[],[],[522],[7888],[],[3721],[],[5160]]
def stripe4c142 : Array (List Nat) := #[[125],[],[],[],[4929],[],[],[],[7225],[],[],[3653,5671],[],[],[],[],[5792],[],[],[4653],[1578]]
def stripe4c143 : Array (List Nat) := #[[],[],[],[4404],[82,2314],[],[],[2774],[69],[],[],[4619,76],[],[2249,525],[],[],[],[],[5712],[],[74,2569]]
def stripe4c144 : Array (List Nat) := #[[6977,7273,201],[],[],[],[],[],[],[],[259],[],[],[],[],[],[2107],[7370],[7749,1626,6713],[],[5245]]
def stripe4c145 : Array (List Nat) := #[[],[],[583,1129],[],[],[],[3798],[6273,5768],[],[],[],[],[4654,5122],[732],[],[645,2086],[2697,3666,4678],[],[],[],[2061]]
def stripe4c146 : Array (List Nat) := #[[6440,5179,292],[],[],[],[4271],[],[],[],[],[],[3870],[4677,3132],[],[1148]]
def stripe4c147 : Array (List Nat) := #[[4668],[],[7466],[],[],[3131],[],[7454],[7949],[],[5711],[],[],[2172],[1629],[1132],[6166],[],[],[7770],[77]]
def stripe4c148 : Array (List Nat) := #[[69]]
def stripe4c149 : Array (List Nat) := #[[],[],[1320],[4934,3162],[1155,2262,81],[],[298],[299,6280],[],[],[],[2055],[],[],[],[2119],[4686],[],[2178]]
def stripe4page0 : Array (Array (List Nat)) := #[stripe4c0,stripe4c1,stripe4c2,stripe4c3,stripe4c4,stripe4c5,stripe4c6,stripe4c7]
def stripe4page1 : Array (Array (List Nat)) := #[stripe4c8,stripe4c9,stripe4c10,stripe4c11,stripe4c12,stripe4c13,stripe4c14,stripe4c15]
def stripe4page2 : Array (Array (List Nat)) := #[stripe4c16,stripe4c17,stripe4c18,stripe4c19,stripe4c20,stripe4c21,stripe4c22,stripe4c23]
def stripe4page3 : Array (Array (List Nat)) := #[stripe4c24,stripe4c25,stripe4c26,stripe4c27,stripe4c28,stripe4c29,stripe4c30,stripe4c31]
def stripe4page4 : Array (Array (List Nat)) := #[stripe4c32,stripe4c33,stripe4c34,stripe4c35,stripe4c36,stripe4c37,stripe4c38,stripe4c39]
def stripe4page5 : Array (Array (List Nat)) := #[stripe4c40,stripe4c41,stripe4c42,stripe4c43,stripe4c44,stripe4c45,stripe4c46,stripe4c47]
def stripe4page6 : Array (Array (List Nat)) := #[stripe4c48,stripe4c49,stripe4c50,stripe4c51,stripe4c52,stripe4c53,stripe4c54,stripe4c55]
def stripe4page7 : Array (Array (List Nat)) := #[stripe4c56,stripe4c57,stripe4c58,stripe4c59,stripe4c60,stripe4c61,stripe4c62,stripe4c63]
def stripe4page8 : Array (Array (List Nat)) := #[stripe4c64,stripe4c65,stripe4c66,stripe4c67,stripe4c68,stripe4c69,stripe4c70,stripe4c71]
def stripe4page9 : Array (Array (List Nat)) := #[stripe4c72,stripe4c73,stripe4c74,stripe4c75,stripe4c76,stripe4c77,stripe4c78,stripe4c79]
def stripe4page10 : Array (Array (List Nat)) := #[stripe4c80,stripe4c81,stripe4c82,stripe4c83,stripe4c84,stripe4c85,stripe4c86,stripe4c87]
def stripe4page11 : Array (Array (List Nat)) := #[stripe4c88,stripe4c89,stripe4c90,stripe4c91,stripe4c92,stripe4c93,stripe4c94,stripe4c95]
def stripe4page12 : Array (Array (List Nat)) := #[stripe4c96,stripe4c97,stripe4c98,stripe4c99,stripe4c100,stripe4c101,stripe4c102,stripe4c103]
def stripe4page13 : Array (Array (List Nat)) := #[stripe4c104,stripe4c105,stripe4c106,stripe4c107,stripe4c108,stripe4c109,stripe4c110,stripe4c111]
def stripe4page14 : Array (Array (List Nat)) := #[stripe4c112,stripe4c113,stripe4c114,stripe4c115,stripe4c116,stripe4c117,stripe4c118,stripe4c119]
def stripe4page15 : Array (Array (List Nat)) := #[stripe4c120,stripe4c121,stripe4c122,stripe4c123,stripe4c124,stripe4c125,stripe4c126,stripe4c127]
def stripe4page16 : Array (Array (List Nat)) := #[stripe4c128,stripe4c129,stripe4c130,stripe4c131,stripe4c132,stripe4c133,stripe4c134,stripe4c135]
def stripe4page17 : Array (Array (List Nat)) := #[stripe4c136,stripe4c137,stripe4c138,stripe4c139,stripe4c140,stripe4c141,stripe4c142,stripe4c143]
def stripe4page18 : Array (Array (List Nat)) := #[stripe4c144,stripe4c145,stripe4c146,stripe4c147,stripe4c148,stripe4c149]
def table4 (k : Nat) : Array (List Nat) := if k < 150 then (if k < 72 then (if k < 32 then (if k < 16 then (if k < 8 then (stripe4page0[k%8]?.getD #[]) else (stripe4page1[k%8]?.getD #[])) else (if k < 24 then (stripe4page2[k%8]?.getD #[]) else (stripe4page3[k%8]?.getD #[]))) else (if k < 48 then (if k < 40 then (stripe4page4[k%8]?.getD #[]) else (stripe4page5[k%8]?.getD #[])) else (if k < 56 then (stripe4page6[k%8]?.getD #[]) else (if k < 64 then (stripe4page7[k%8]?.getD #[]) else (stripe4page8[k%8]?.getD #[]))))) else (if k < 112 then (if k < 88 then (if k < 80 then (stripe4page9[k%8]?.getD #[]) else (stripe4page10[k%8]?.getD #[])) else (if k < 96 then (stripe4page11[k%8]?.getD #[]) else (if k < 104 then (stripe4page12[k%8]?.getD #[]) else (stripe4page13[k%8]?.getD #[])))) else (if k < 128 then (if k < 120 then (stripe4page14[k%8]?.getD #[]) else (stripe4page15[k%8]?.getD #[])) else (if k < 136 then (stripe4page16[k%8]?.getD #[]) else (if k < 144 then (stripe4page17[k%8]?.getD #[]) else (stripe4page18[k%8]?.getD #[])))))) else #[]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_0 : stripeOK dis X4 Y4 table4 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_1 : stripeOK dis X4 Y4 table4 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_2 : stripeOK dis X4 Y4 table4 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_3 : stripeOK dis X4 Y4 table4 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_4 : stripeOK dis X4 Y4 table4 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_5 : stripeOK dis X4 Y4 table4 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_6 : stripeOK dis X4 Y4 table4 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_7 : stripeOK dis X4 Y4 table4 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_8 : stripeOK dis X4 Y4 table4 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_9 : stripeOK dis X4 Y4 table4 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_10 : stripeOK dis X4 Y4 table4 10 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_11 : stripeOK dis X4 Y4 table4 11 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_12 : stripeOK dis X4 Y4 table4 12 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_13 : stripeOK dis X4 Y4 table4 13 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_14 : stripeOK dis X4 Y4 table4 14 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_15 : stripeOK dis X4 Y4 table4 15 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_16 : stripeOK dis X4 Y4 table4 16 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_17 : stripeOK dis X4 Y4 table4 17 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_18 : stripeOK dis X4 Y4 table4 18 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_19 : stripeOK dis X4 Y4 table4 19 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip4_20 : stripeOK dis X4 Y4 table4 20 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem stripAll4 (b : Fin 21) : stripeOK dis X4 Y4 table4 b = true := by
  fin_cases b
  · exact strip4_0
  · exact strip4_1
  · exact strip4_2
  · exact strip4_3
  · exact strip4_4
  · exact strip4_5
  · exact strip4_6
  · exact strip4_7
  · exact strip4_8
  · exact strip4_9
  · exact strip4_10
  · exact strip4_11
  · exact strip4_12
  · exact strip4_13
  · exact strip4_14
  · exact strip4_15
  · exact strip4_16
  · exact strip4_17
  · exact strip4_18
  · exact strip4_19
  · exact strip4_20
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_0 : classPiece forb table4 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_1 : classPiece forb table4 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_2 : classPiece forb table4 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_3 : classPiece forb table4 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_4 : classPiece forb table4 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_5 : classPiece forb table4 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_6 : classPiece forb table4 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_7 : classPiece forb table4 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_8 : classPiece forb table4 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part4_9 : classPiece forb table4 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem partAll4 (b : Fin 10) : classPiece forb table4 b = true := by
  fin_cases b
  · exact part4_0
  · exact part4_1
  · exact part4_2
  · exact part4_3
  · exact part4_4
  · exact part4_5
  · exact part4_6
  · exact part4_7
  · exact part4_8
  · exact part4_9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf4 : Cap dis forb X4 Y4 := stripeBound (stripesAreCliques forb table4 partAll4) stripAll4
def stripe6c0 : Array (List Nat) := #[[69]]
def stripe6c1 : Array (List Nat) := #[[160],[],[3911,6735,4330,4841],[],[],[],[],[7237],[],[],[],[3086],[],[],[],[],[],[],[],[],[1053,1564]]
def stripe6c2 : Array (List Nat) := #[[175],[1863,4687,3319,3830],[],[],[],[],[],[7749],[],[],[],[3116],[],[],[],[],[],[],[],[],[1071,1582]]
def stripe6c3 : Array (List Nat) := #[[4817,180],[7242],[],[1352],[],[],[],[7427],[],[],[],[],[],[],[],[],[],[],[5712]]
def stripe6c4 : Array (List Nat) := #[[244],[],[3912,4236,4747,6941],[3663],[],[],[],[],[],[],[],[],[],[1093],[],[],[5134]]
def stripe6c5 : Array (List Nat) := #[[259],[1865,3119,3630],[],[3771],[],[],[],[],[],[],[],[],[],[1605],[],[],[5164],[],[3151]]
def stripe6c6 : Array (List Nat) := #[[5449,5781,264],[],[],[1098],[],[],[],[],[],[],[],[],[],[1184],[],[],[5655],[],[5737]]
def stripe6c7 : Array (List Nat) := #[[4936,5369,5880,327],[4937],[],[],[3141,2374],[],[],[7272],[],[],[],[],[],[1226]]
def stripe6c8 : Array (List Nat) := #[[328],[2375,7497],[],[3883],[3653,1862],[],[],[7287],[],[],[],[],[],[1232]]
def stripe6c9 : Array (List Nat) := #[[329],[],[4423],[1154,1770],[4165],[],[],[7292],[],[],[],[],[],[1233]]
def stripe6c10 : Array (List Nat) := #[[104],[],[4935,5779],[1238,6280],[4677],[],[],[],[],[],[],[5341],[],[],[],[],[6166]]
def stripe6c11 : Array (List Nat) := #[[119],[2783],[],[6218],[3232],[],[],[],[],[],[],[3316,3597],[],[],[],[],[6283,5772]]
def stripe6c12 : Array (List Nat) := #[[4907,5179,5690,124],[],[],[],[3247],[],[],[],[],[],[],[3141],[],[],[],[],[5255],[],[],[],[1042,1553]]
def stripe6c13 : Array (List Nat) := #[[4858,181],[],[3809],[],[],[],[],[],[],[],[],[3653,4635],[],[],[],[],[],[6703],[3196],[],[1558,1028]]
def stripe6c14 : Array (List Nat) := #[[4929,265],[2880],[3883,4410],[],[],[],[],[],[],[],[],[],[],[1128],[],[],[5189,5661,6172]]
def stripe6c15 : Array (List Nat) := #[[6887,4843,125],[2724],[4757],[],[3252],[],[],[],[],[],[],[4165],[],[],[],[],[5180],[],[],[],[1539]]
def stripe6c16 : Array (List Nat) := #[[4937,326],[2887,2213,1586],[3669],[],[3316],[],[],[7799],[],[],[],[],[],[1199]]
def stripe6c17 : Array (List Nat) := #[[5841,5354,4668,202],[],[6680],[],[3331],[],[],[7804],[],[],[],[],[],[],[],[],[5701,6202]]
def stripe6c18 : Array (List Nat) := #[[5285,4759,208],[],[3786,4125],[],[3336],[],[],[7293],[],[],[],[],[],[],[],[],[6213],[],[3132]]
def stripe6c19 : Array (List Nat) := #[[209],[3721,1744],[3614,5658,5342],[],[3828],[],[],[7805],[],[],[],[],[],[],[],[],[6725]]
def stripe6c20 : Array (List Nat) := #[[286],[1828,3210,3805],[],[6358],[3744],[],[],[],[],[],[],[4677],[],[1143]]
def stripe6c21 : Array (List Nat) := #[[4901,6391,6818,292],[7382],[],[],[3759],[],[],[],[],[],[],[5189],[],[1148]]
def stripe6c22 : Array (List Nat) := #[[293],[],[5147,4382],[],[3764],[],[],[],[],[],[],[3331,5160,4665],[],[1738],[],[],[],[],[3141]]
def stripe6c23 : Array (List Nat) := #[[196],[7298,2256],[],[],[3843],[],[],[],[],[],[],[],[],[],[],[],[7237,6156],[],[5641]]
def stripe6c24 : Array (List Nat) := #[[6201,6712,201],[],[4810],[],[3848],[],[],[7454],[],[],[],[],[],[],[],[],[5280],[],[5701]]
def stripe6c25 : Array (List Nat) := #[[207],[],[],[6274,1170],[4256],[],[],[7412],[],[],[],[],[],[],[],[],[6667,5645],[],[5706]]
def stripe6c26 : Array (List Nat) := #[[280],[7273,2377],[4936],[1114,6983],[1610,3380],[],[],[],[],[],[],[],[],[1220]]
def stripe6c27 : Array (List Nat) := #[[5448,285],[7207],[5447],[6224],[2122,1538,3385],[],[],[],[],[],[],[],[],[1225]]
def stripe6c28 : Array (List Nat) := #[[5960,291],[],[],[1254,3864],[4271],[],[],[],[],[],[],[3336,3643,4118],[],[1640]]
def stripe6c29 : Array (List Nat) := #[[308],[2889,2132,4907],[5448],[7495],[1613],[],[],[7432],[],[],[],[],[],[1204]]
def stripe6c30 : Array (List Nat) := #[[5961,313],[],[5959,5258],[1864,3855],[2123],[],[],[7924],[],[],[],[],[],[1696]]
def stripe6c31 : Array (List Nat) := #[[319],[3399,1835,7787,3746],[],[],[2124],[],[],[7939],[],[],[],[5366],[],[1711]]
def stripe6c32 : Array (List Nat) := #[[6951,6328,314],[3911],[6984],[],[],[],[],[7944],[],[],[],[5351,3322],[],[1716]]
def stripe6c33 : Array (List Nat) := #[[4795,6292,5441,320],[4934],[3898],[],[],[],[],[7433],[],[],[],[],[],[1655],[],[],[5295]]
def stripe6c34 : Array (List Nat) := #[[321],[1723,3235],[5268],[],[],[],[],[7945],[],[],[],[4655],[],[1660],[],[],[5300,5681]]
def stripe6c35 : Array (List Nat) := #[[],[2188],[5352],[],[4276],[],[],[],[],[],[],[3828,4855],[],[1149],[],[],[6794],[4261],[],[],[1093]]
def stripe6c36 : Array (List Nat) := #[[],[],[],[],[4340],[],[],[],[],[],[],[4619,3607],[],[1205],[],[],[],[4151],[1561,5651],[],[1605,1032]]
def stripe6c37 : Array (List Nat) := #[[6984,6307],[7494,2768],[5416],[6471],[4355],[],[],[],[],[],[],[],[],[1717],[],[],[],[],[5722]]
def stripe6c38 : Array (List Nat) := #[[5329],[4652],[6843],[],[4360],[],[],[7461],[],[],[],[4840],[],[1661],[],[],[5792,5144]]
def stripe6c39 : Array (List Nat) := #[[],[],[],[6153],[4768],[],[],[7966],[],[],[],[3843,4649],[],[1744],[],[],[7214],[],[5677],[],[1074]]
def stripe6c40 : Array (List Nat) := #[[6985],[7329],[],[1350],[4783],[],[],[7972],[],[],[],[3848],[],[1745],[],[],[7188],[],[5687]]
def stripe6c41 : Array (List Nat) := #[[],[4899],[],[1043],[4788],[],[],[7973],[],[],[],[4340,3613],[],[1231],[],[],[],[],[5671],[],[1038]]
def stripe6c42 : Array (List Nat) := #[[],[2699,7413],[],[3892],[4852,1666],[],[],[7448],[],[],[],[],[],[1732],[],[],[5807],[],[5751]]
def stripe6c43 : Array (List Nat) := #[[],[8009],[4831],[6364,2376],[4867,1750,2343],[],[],[7453],[],[],[],[],[],[1737]]
def stripe6c44 : Array (List Nat) := #[[6762],[],[6955],[],[2178,4872],[],[],[7459],[],[],[],[5140],[],[1743],[],[],[5812],[],[5736]]
def stripe6c45 : Array (List Nat) := #[[],[7462],[],[7249],[2231],[],[],[7960],[],[],[],[2634],[4830],[],[],[],[7208],[],[],[5161],[592]]
def stripe6c46 : Array (List Nat) := #[[],[],[],[1807,7380],[1754],[],[],[3795],[],[],[],[3096],[7688],[],[],[],[4682],[],[],[],[597,95]]
def stripe6c47 : Array (List Nat) := #[[6902],[3154,3665],[5723],[],[2258],[],[],[7971],[],[],[],[2772,5166],[],[],[],[],[],[],[],[5194]]
def stripe6c48 : Array (List Nat) := #[[],[],[4636],[],[],[],[],[7965],[],[],[],[5130,4154],[],[],[],[],[],[4156],[5657],[],[74,1566,1051]]
def stripe6c49 : Array (List Nat) := #[[],[1761],[271,5853],[2065],[],[],[],[],[],[],[],[4138,5335],[4654],[],[],[],[],[],[3176],[],[586]]
def stripe6c50 : Array (List Nat) := #[[],[3294,1856,4815],[],[],[3253],[],[],[],[],[],[],[4355,3627,3307],[],[],[],[],[5261],[],[3191]]
def stripe6c51 : Array (List Nat) := #[[],[],[3870,4180],[1309],[3337],[],[],[],[],[],[],[3808,4124],[],[],[],[],[6304,5782],[],[],[],[24]]
def stripe6c52 : Array (List Nat) := #[[],[],[],[],[3765],[],[],[],[],[],[],[4360,3633],[2104],[],[],[],[6677],[],[5756],[5160],[1062,1543]]
def stripe6c53 : Array (List Nat) := #[[],[],[],[],[3849],[],[],[7784],[],[],[],[4629,5146],[],[],[],[],[6319,7305,5271],[],[3086],[],[1548]]
def stripe6c54 : Array (List Nat) := #[[],[3179],[4320],[],[4277],[],[],[],[],[],[],[4852,3297],[],[],[],[],[6683],[4114],[3197],[],[1048]]
def stripe6c55 : Array (List Nat) := #[[5214],[7845,7459],[],[1318],[4361],[],[],[],[],[],[],[3818],[2084],[],[],[],[6324],[],[],[5159]]
def stripe6c56 : Array (List Nat) := #[[],[],[],[7389],[4789],[],[],[],[],[],[],[4867,2774],[2294,4656],[],[],[],[7178],[],[1541],[],[1578]]
def stripe6c57 : Array (List Nat) := #[[],[],[5406,3819],[],[4873],[],[],[],[],[],[],[5176,4144],[],[],[],[],[6816,7315],[],[3096],[],[1035]]
def stripe6c58 : Array (List Nat) := #[[4774],[],[],[],[3391],[],[],[],[],[],[],[4872,3291,3833],[],[],[],[],[6831,5675],[4155],[3116]]
def stripe6c59 : Array (List Nat) := #[[],[3392],[6927,3725,5834],[3598],[3892],[],[],[7460],[],[],[],[5364],[],[],[],[],[6836]]
def stripe6c60 : Array (List Nat) := #[[],[1677],[],[3719],[3897],[],[],[],[],[],[],[4319],[],[],[],[],[7328,6192],[],[],[],[523,1556,1068]]
def stripe6c61 : Array (List Nat) := #[[],[3904],[],[],[3903],[],[],[],[],[],[],[5384,4344,3102],[],[],[],[],[6293,7343],[],[5757],[],[1546]]
def stripe6c62 : Array (List Nat) := #[[],[],[],[],[4404],[],[],[6365],[],[],[],[3337],[7707,4653],[],[],[],[7348,5150,6804],[],[],[],[1037]]
def stripe6c63 : Array (List Nat) := #[[],[7350],[329],[1554,2347],[1614,2118,4409],[],[],[3584],[],[],[],[],[],[],[],[],[],[6817]]
def stripe6c64 : Array (List Nat) := #[[5740],[7753],[72],[6410],[4415],[],[],[],[],[],[],[],[2103,4828],[],[],[],[],[6701],[1682]]
def stripe6c65 : Array (List Nat) := #[[],[4774,2318],[5388],[7305],[2264,4916],[],[],[6144],[],[],[],[],[],[],[],[],[6703,4738]]
def stripe6c66 : Array (List Nat) := #[[],[3792],[4922],[],[4921],[],[],[3731],[],[],[],[5379,4830],[],[],[],[],[6713,5301],[6793]]
def stripe6c67 : Array (List Nat) := #[[6865],[3690,2608],[5322],[],[4927,1718],[],[4259],[],[],[],[],[],[2278],[],[],[],[],[],[1562]]
def stripe6c68 : Array (List Nat) := #[[5306],[2643],[4894,164],[2197],[3386],[],[],[6284],[],[],[],[4329],[4856]]
def stripe6c69 : Array (List Nat) := #[[],[],[],[2283],[3392],[],[],[],[],[],[],[3849,4313,3132],[4608,2106],[],[],[],[6308,7194]]
def stripe6c70 : Array (List Nat) := #[[6437],[7864],[166],[],[3393],[],[4222],[3730],[],[],[],[],[2048],[],[],[],[6697,7330]]
def stripe6c71 : Array (List Nat) := #[[],[4743,2346,2857],[],[6955],[3898,2180],[],[],[],[],[],[],[],[],[],[],[],[],[4258,6702],[1544]]
def stripe6c72 : Array (List Nat) := #[[6839,5929],[],[5713,3735],[1684],[3904],[],[],[],[],[],[],[],[],[],[],[],[5813],[6656],[1563]]
def stripe6c73 : Array (List Nat) := #[[6353],[1646,2157],[128,4282,4793],[],[3905],[],[],[],[],[],[],[],[],[],[],[],[6325],[4096]]
def stripe6c74 : Array (List Nat) := #[[6923],[1702,7929],[],[1835,6794],[4410],[],[],[3599,6270],[],[],[],[],[4655]]
def stripe6c75 : Array (List Nat) := #[[5413],[3364],[4190,3679,4701],[],[4416],[],[],[],[],[],[],[4361],[7912],[],[],[],[6837]]
def stripe6c76 : Array (List Nat) := #[[],[],[6969,5212],[],[4417],[],[],[3732],[],[],[],[4873],[2108],[],[],[],[7349,6788],[],[],[],[1045]]
def stripe6c77 : Array (List Nat) := #[[6949],[1621,3851],[4424,6891,4905],[],[4922],[],[],[],[],[],[],[5385],[7913]]
def stripe6c78 : Array (List Nat) := #[[5925],[7809,3879],[5304],[7391],[4928],[],[4308],[],[],[],[],[2777],[],[],[],[],[],[6783]]
def stripe6c79 : Array (List Nat) := #[[5865],[2829],[],[1768],[4929],[],[4131],[3815],[],[],[],[],[],[],[],[],[],[4245],[1564],[],[19]]
def stripe6c80 : Array (List Nat) := #[[],[7893],[4394,5202,6751],[7355],[2232],[],[],[],[],[],[],[2560],[7902],[],[],[],[],[],[1543]]
def stripe6c81 : Array (List Nat) := #[[],[7979,3340],[],[2176,6880,6470],[],[],[],[6354],[],[],[],[2826],[],[],[],[],[4608],[],[],[],[596]]
def stripe6c82 : Array (List Nat) := #[[],[7789,7434],[4877,5815],[1720,6878],[],[],[4223],[],[],[],[],[],[],[],[],[],[],[],[],[5120],[521]]
def stripe6c83 : Array (List Nat) := #[[],[7846],[],[1665,3803],[],[],[],[3710],[],[],[],[4824],[2279],[],[],[],[],[],[],[5227],[0,1560]]
def stripe6c84 : Array (List Nat) := #[[6412],[],[187],[],[],[],[4134],[3796],[],[],[],[2776],[],[],[],[],[],[],[1662],[5225],[512,15]]
def stripe6c85 : Array (List Nat) := #[[4879],[7978],[248],[],[1802],[],[],[3878],[],[],[],[2639],[2065,7685],[],[],[],[4743]]
def stripe6c86 : Array (List Nat) := #[[],[],[],[6843,1630],[],[],[],[],[],[],[],[3802,2779],[],[],[],[],[4687],[4112],[1542],[5156],[1073]]
def stripe6c87 : Array (List Nat) := #[[],[3876],[5927,185],[6927,3780],[2314],[],[],[6282],[],[],[],[2829],[],[],[],[],[4683]]
def stripe6c88 : Array (List Nat) := #[[],[],[],[1631],[],[],[],[6271],[],[],[],[],[4616],[],[],[],[],[],[1551,3157],[5199],[1584,1054,593]]
def stripe6c89 : Array (List Nat) := #[[],[],[],[6738,7439,1687],[1721],[],[],[6150],[],[],[],[],[2260],[],[],[],[],[4222],[],[5229],[79]]
def stripe6c90 : Array (List Nat) := #[[],[],[110],[1771,3725],[],[],[4133],[],[],[],[],[],[],[],[],[],[5170,4736],[4111],[],[],[591,1576]]
def stripe6c91 : Array (List Nat) := #[[],[],[],[3809],[],[],[4225],[],[],[],[],[2561],[2086,7904],[],[],[],[5766],[6661],[],[],[1067,1594]]
def stripe6c92 : Array (List Nat) := #[[],[7866],[],[],[1833],[],[],[],[],[],[],[2562],[7890],[],[],[],[4740],[6782],[1552],[],[518,90]]
def stripe6c93 : Array (List Nat) := #[[],[7930],[],[6741],[],[],[],[],[],[],[],[2636],[7695],[],[],[],[4742],[6692],[1663],[5163],[1083]]
def stripe6c94 : Array (List Nat) := #[[],[7976],[6857,183],[6881],[],[],[],[3602],[],[],[],[2635],[],[],[],[],[4734],[],[],[],[92,1580]]
def stripe6c95 : Array (List Nat) := #[[],[7948],[5918,269],[1225,6340],[],[],[],[],[],[],[],[],[2258],[],[],[],[4795],[],[3122],[5195]]
def stripe6c96 : Array (List Nat) := #[[],[4927],[267],[1337,6424],[2316],[],[4341],[3879],[],[],[],[2637],[],[],[],[],[4739]]
def stripe6c97 : Array (List Nat) := #[[],[7375,7950],[295],[6452],[2344],[],[4394],[],[],[],[],[2638],[7910],[],[],[],[],[4223]]
def stripe6c98 : Array (List Nat) := #[[],[7487],[297],[1804],[1806,2315],[],[4257],[6355],[],[],[],[],[2083],[],[],[],[4609]]
def stripe6c99 : Array (List Nat) := #[[],[],[],[1806,2315],[1805],[],[4395],[6280,3733],[],[],[],[],[4613,2063],[],[],[],[4610]]
def stripe6c100 : Array (List Nat) := #[[],[],[],[2317,1722],[],[],[],[3883],[],[],[],[],[4818],[],[],[],[4684],[4260],[3102],[5157],[20]]
def stripe6c101 : Array (List Nat) := #[[5953],[],[],[2231,1832],[1834],[],[],[],[],[],[],[2831],[4819,7696],[],[],[],[4685],[4131]]
def stripe6c102 : Array (List Nat) := #[[],[],[],[2343],[],[],[4390],[],[],[],[],[2773],[4614],[],[],[],[4686],[4132,6792],[],[5230],[16]]
def stripe6c103 : Array (List Nat) := #[[],[],[],[2233,6840],[],[],[],[6151],[],[],[],[],[2259],[],[],[],[4790],[6693],[],[5121],[21,522]]
def stripe6c104 : Array (List Nat) := #[[],[],[],[7351,6842],[],[],[4342],[6443],[],[],[],[2775],[],[],[],[],[],[4133,6664],[],[5122],[1586]]
def stripe6c105 : Array (List Nat) := #[[],[],[5434],[7353,6924],[],[],[4309],[6152],[],[],[],[],[7697],[],[],[],[4737],[6819],[],[5196]]
def stripe6c106 : Array (List Nat) := #[[],[],[],[2345,7309,6926],[],[],[4258],[3713],[],[],[],[],[2296,4658],[],[],[],[],[],[],[5197],[519]]
def stripe6c107 : Array (List Nat) := #[[],[],[],[7435,6952],[],[],[4261],[3712],[],[],[],[2828],[4820,2066],[],[],[],[4741],[],[],[5198]]
def stripe6c108 : Array (List Nat) := #[[],[],[],[],[],[],[4260],[3734,6272],[],[],[],[2830],[2105,7900,4644],[],[],[],[],[],[],[],[520,1]]
def stripe6c109 : Array (List Nat) := #[[],[],[],[],[],[],[],[3797,6283],[],[],[],[],[7901,4645],[],[],[],[],[6818],[1554],[],[1596,2,595]]
def stripe6c110 : Array (List Nat) := #[[],[],[6807,5946],[7463,2139],[],[],[],[6273,3817],[],[],[],[],[7706],[],[],[],[],[4244],[],[],[75]]
def stripe6c111 : Array (List Nat) := #[[6465],[],[],[6954],[],[],[],[3818],[],[],[],[2827],[2085],[],[],[],[4791],[4224],[3167],[],[76]]
def stripe6c112 : Array (List Nat) := #[[],[],[],[7465],[],[],[],[6357],[],[],[],[],[4646,2281,7708],[],[],[],[],[6784,4152],[1683],[],[77]]
def stripe6c113 : Array (List Nat) := #[[],[],[],[6797],[],[],[],[6356,3814],[],[],[],[2778],[7709],[],[],[],[],[4134],[1664],[],[78,517]]
def stripe6c114 : Array (List Nat) := #[[],[],[],[7393],[],[],[4343],[3880],[],[],[],[],[7911,2107],[],[],[],[],[6694,4243],[1672],[],[513]]
def stripe6c115 : Array (List Nat) := #[[],[],[],[],[],[],[4344],[3881,6367],[],[],[],[],[2282,7710],[],[],[],[],[4246,6704],[1673],[],[514]]
def stripe6c116 : Array (List Nat) := #[[],[],[],[2199],[],[],[],[6368],[],[],[],[],[2261],[],[],[],[4792],[6705],[1665],[],[587,18,1065]]
def stripe6c117 : Array (List Nat) := #[[],[4858],[212],[3910],[],[],[],[],[],[],[],[],[4821],[],[],[],[4793],[4225,6794],[],[5164],[588]]
def stripe6c118 : Array (List Nat) := #[[],[2808],[],[7307,2141],[],[],[],[3601],[],[],[],[2770],[4829],[],[],[],[],[6785],[],[5226],[589]]
def stripe6c119 : Array (List Nat) := #[[],[],[4366],[],[],[],[4132],[],[],[],[],[],[4831,2064],[],[],[],[5797,4735],[6795],[],[5228],[590]]
def stripe6c120 : Array (List Nat) := #[[],[],[],[1834],[],[],[4345],[6438],[],[],[],[2563],[4832,7914],[],[],[],[],[6796,4154],[1684]]
def stripe6c121 : Array (List Nat) := #[[],[],[],[],[],[],[],[3882],[],[],[],[2564],[2293,7892],[],[],[],[],[4257,6663],[1685],[],[22,1562]]
def stripe6c122 : Array (List Nat) := #[[6251],[],[],[],[],[],[],[],[],[],[],[],[2295,7893],[],[],[],[4611],[4259,6662],[1686],[],[23,1084]]
def stripe6c123 : Array (List Nat) := #[[],[],[],[],[],[],[4392],[6285,3735],[],[],[],[],[2297,7903],[],[],[],[5691,4612],[6820],[1565]]
def stripe6c124 : Array (List Nat) := #[[],[1807],[],[],[1830],[],[],[6439],[],[],[],[],[7905,4853],[],[],[],[],[6821],[1674],[5123],[524]]
def stripe6c125 : Array (List Nat) := #[[],[7867],[],[],[],[],[],[6440],[],[],[],[],[7915,4854],[],[],[],[],[6706,4113],[1675],[5124],[526]]
def stripe6c126 : Array (List Nat) := #[[],[],[],[1723],[2342],[],[],[6441],[],[],[],[],[7891,4855],[],[],[],[],[6822],[1676],[],[3,594]]
def stripe6c127 : Array (List Nat) := #[[],[],[],[],[2049],[],[4393],[6369,3819],[],[],[],[],[4857],[],[],[],[],[4247,6797],[],[],[4,1081]]
def stripe6c128 : Array (List Nat) := #[[],[2668],[],[],[],[],[],[],[],[],[],[2771],[4643],[],[],[],[4794,6186],[4262],[1677],[],[515,91]]
def stripe6c129 : Array (List Nat) := #[[],[],[],[6740,7296],[],[],[],[6149],[],[],[],[],[2283,7705],[],[],[],[],[],[1687],[],[93,1550,516]]
def stripe6c130 : Array (List Nat) := #[[],[],[],[],[],[],[],[],[],[],[],[2630],[2298,7687],[],[],[],[],[4242],[3182],[5162],[1047,94]]
def stripe6c131 : Array (List Nat) := #[[6376],[],[5863],[2235,1686],[],[],[4262],[6442],[],[],[],[2631],[4833],[],[],[],[],[],[1536]]
def stripe6c132 : Array (List Nat) := #[[],[3913,3256],[4246],[2281,1749,6326],[1607],[],[4346],[],[],[],[],[],[],[],[],[],[4678]]
def stripe6c133 : Array (List Nat) := #[[6747],[],[162,6982],[2319,7251,1609],[],[],[],[],[],[],[],[],[],[],[],[],[4679,5286],[],[1566]]
def stripe6c134 : Array (List Nat) := #[[6473],[1786,7718],[246],[2260],[],[],[],[],[],[],[],[],[7698],[],[],[],[],[6691],[],[5190],[1592]]
def stripe6c135 : Array (List Nat) := #[[5270],[4795,7843,2852],[108],[6869,2120],[],[],[4391],[],[],[],[],[],[],[],[],[],[],[],[],[5191]]
def stripe6c136 : Array (List Nat) := #[[5901,6803],[],[106,5769],[],[2179],[],[],[],[],[],[],[],[],[],[],[],[6277],[],[1553],[],[70,1573]]
def stripe6c137 : Array (List Nat) := #[[5796],[4827],[250],[7437],[1722],[],[],[6364],[],[],[],[4108],[],[],[],[],[7299],[],[],[],[71]]
def stripe6c138 : Array (List Nat) := #[[5390],[7927,4718],[6875],[7253,6785],[],[],[4307],[],[],[],[],[],[4657],[],[],[],[],[],[],[],[582]]
def stripe6c139 : Array (List Nat) := #[[5817],[2272],[3771],[],[2230,1753],[],[4096],[3600,6366],[],[],[],[],[],[],[],[],[],[],[],[],[583]]
def stripe6c140 : Array (List Nat) := #[[],[7951,2297],[],[1628,3669,6664],[],[],[],[],[],[],[],[2632],[7680],[],[],[],[],[],[],[5155]]
def stripe6c141 : Array (List Nat) := #[[6472],[3401],[],[7240,2279,1206],[2263,1663],[],[4306],[],[],[],[],[2633]]
def stripe6c142 : Array (List Nat) := #[[],[3368],[5960,299],[6438],[2174],[],[],[],[],[],[],[],[4615,2280],[],[],[],[4680]]
def stripe6c143 : Array (List Nat) := #[[5229],[3280,2097],[],[6796],[],[],[],[],[],[],[],[],[4858],[],[],[],[4681,6819],[],[],[5158]]
def stripe6c144 : Array (List Nat) := #[[4718],[],[],[2143,7175],[],[],[],[3816],[],[],[],[3122],[],[],[],[],[7224],[4153],[],[5192]]
def stripe6c145 : Array (List Nat) := #[[5725],[],[37,4691],[7467,2195],[1669],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[5193],[17]]
def stripe6c146 : Array (List Nat) := #[[6977],[3767,2745],[],[3911,1290],[],[],[4224],[6281],[],[],[],[],[],[],[],[],[],[],[],[],[72]]
def stripe6c147 : Array (List Nat) := #[[4703,6236],[7790,2340],[5899],[],[],[],[],[3711],[],[],[],[],[],[],[],[],[],[],[],[],[525,73]]
def stripe6c148 : Array (List Nat) := #[[],[2234],[3855,6791],[6729],[2262,1670],[],[],[3794],[],[],[],[],[],[],[],[],[],[],[],[],[584]]
def stripe6c149 : Array (List Nat) := #[[5418,6440],[2368,4879],[4298],[],[1747],[],[],[],[],[],[],[],[7686],[],[],[],[],[],[],[],[585]]
def stripe6page0 : Array (Array (List Nat)) := #[stripe6c0,stripe6c1,stripe6c2,stripe6c3,stripe6c4,stripe6c5,stripe6c6,stripe6c7]
def stripe6page1 : Array (Array (List Nat)) := #[stripe6c8,stripe6c9,stripe6c10,stripe6c11,stripe6c12,stripe6c13,stripe6c14,stripe6c15]
def stripe6page2 : Array (Array (List Nat)) := #[stripe6c16,stripe6c17,stripe6c18,stripe6c19,stripe6c20,stripe6c21,stripe6c22,stripe6c23]
def stripe6page3 : Array (Array (List Nat)) := #[stripe6c24,stripe6c25,stripe6c26,stripe6c27,stripe6c28,stripe6c29,stripe6c30,stripe6c31]
def stripe6page4 : Array (Array (List Nat)) := #[stripe6c32,stripe6c33,stripe6c34,stripe6c35,stripe6c36,stripe6c37,stripe6c38,stripe6c39]
def stripe6page5 : Array (Array (List Nat)) := #[stripe6c40,stripe6c41,stripe6c42,stripe6c43,stripe6c44,stripe6c45,stripe6c46,stripe6c47]
def stripe6page6 : Array (Array (List Nat)) := #[stripe6c48,stripe6c49,stripe6c50,stripe6c51,stripe6c52,stripe6c53,stripe6c54,stripe6c55]
def stripe6page7 : Array (Array (List Nat)) := #[stripe6c56,stripe6c57,stripe6c58,stripe6c59,stripe6c60,stripe6c61,stripe6c62,stripe6c63]
def stripe6page8 : Array (Array (List Nat)) := #[stripe6c64,stripe6c65,stripe6c66,stripe6c67,stripe6c68,stripe6c69,stripe6c70,stripe6c71]
def stripe6page9 : Array (Array (List Nat)) := #[stripe6c72,stripe6c73,stripe6c74,stripe6c75,stripe6c76,stripe6c77,stripe6c78,stripe6c79]
def stripe6page10 : Array (Array (List Nat)) := #[stripe6c80,stripe6c81,stripe6c82,stripe6c83,stripe6c84,stripe6c85,stripe6c86,stripe6c87]
def stripe6page11 : Array (Array (List Nat)) := #[stripe6c88,stripe6c89,stripe6c90,stripe6c91,stripe6c92,stripe6c93,stripe6c94,stripe6c95]
def stripe6page12 : Array (Array (List Nat)) := #[stripe6c96,stripe6c97,stripe6c98,stripe6c99,stripe6c100,stripe6c101,stripe6c102,stripe6c103]
def stripe6page13 : Array (Array (List Nat)) := #[stripe6c104,stripe6c105,stripe6c106,stripe6c107,stripe6c108,stripe6c109,stripe6c110,stripe6c111]
def stripe6page14 : Array (Array (List Nat)) := #[stripe6c112,stripe6c113,stripe6c114,stripe6c115,stripe6c116,stripe6c117,stripe6c118,stripe6c119]
def stripe6page15 : Array (Array (List Nat)) := #[stripe6c120,stripe6c121,stripe6c122,stripe6c123,stripe6c124,stripe6c125,stripe6c126,stripe6c127]
def stripe6page16 : Array (Array (List Nat)) := #[stripe6c128,stripe6c129,stripe6c130,stripe6c131,stripe6c132,stripe6c133,stripe6c134,stripe6c135]
def stripe6page17 : Array (Array (List Nat)) := #[stripe6c136,stripe6c137,stripe6c138,stripe6c139,stripe6c140,stripe6c141,stripe6c142,stripe6c143]
def stripe6page18 : Array (Array (List Nat)) := #[stripe6c144,stripe6c145,stripe6c146,stripe6c147,stripe6c148,stripe6c149]
def table6 (k : Nat) : Array (List Nat) := if k < 150 then (if k < 72 then (if k < 32 then (if k < 16 then (if k < 8 then (stripe6page0[k%8]?.getD #[]) else (stripe6page1[k%8]?.getD #[])) else (if k < 24 then (stripe6page2[k%8]?.getD #[]) else (stripe6page3[k%8]?.getD #[]))) else (if k < 48 then (if k < 40 then (stripe6page4[k%8]?.getD #[]) else (stripe6page5[k%8]?.getD #[])) else (if k < 56 then (stripe6page6[k%8]?.getD #[]) else (if k < 64 then (stripe6page7[k%8]?.getD #[]) else (stripe6page8[k%8]?.getD #[]))))) else (if k < 112 then (if k < 88 then (if k < 80 then (stripe6page9[k%8]?.getD #[]) else (stripe6page10[k%8]?.getD #[])) else (if k < 96 then (stripe6page11[k%8]?.getD #[]) else (if k < 104 then (stripe6page12[k%8]?.getD #[]) else (stripe6page13[k%8]?.getD #[])))) else (if k < 128 then (if k < 120 then (stripe6page14[k%8]?.getD #[]) else (stripe6page15[k%8]?.getD #[])) else (if k < 136 then (stripe6page16[k%8]?.getD #[]) else (if k < 144 then (stripe6page17[k%8]?.getD #[]) else (stripe6page18[k%8]?.getD #[])))))) else #[]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_0 : stripeOK dis X6 Y6 table6 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_1 : stripeOK dis X6 Y6 table6 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_2 : stripeOK dis X6 Y6 table6 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_3 : stripeOK dis X6 Y6 table6 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_4 : stripeOK dis X6 Y6 table6 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_5 : stripeOK dis X6 Y6 table6 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_6 : stripeOK dis X6 Y6 table6 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_7 : stripeOK dis X6 Y6 table6 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_8 : stripeOK dis X6 Y6 table6 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_9 : stripeOK dis X6 Y6 table6 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_10 : stripeOK dis X6 Y6 table6 10 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_11 : stripeOK dis X6 Y6 table6 11 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_12 : stripeOK dis X6 Y6 table6 12 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_13 : stripeOK dis X6 Y6 table6 13 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_14 : stripeOK dis X6 Y6 table6 14 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_15 : stripeOK dis X6 Y6 table6 15 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_16 : stripeOK dis X6 Y6 table6 16 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_17 : stripeOK dis X6 Y6 table6 17 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_18 : stripeOK dis X6 Y6 table6 18 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_19 : stripeOK dis X6 Y6 table6 19 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip6_20 : stripeOK dis X6 Y6 table6 20 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem stripAll6 (b : Fin 21) : stripeOK dis X6 Y6 table6 b = true := by
  fin_cases b
  · exact strip6_0
  · exact strip6_1
  · exact strip6_2
  · exact strip6_3
  · exact strip6_4
  · exact strip6_5
  · exact strip6_6
  · exact strip6_7
  · exact strip6_8
  · exact strip6_9
  · exact strip6_10
  · exact strip6_11
  · exact strip6_12
  · exact strip6_13
  · exact strip6_14
  · exact strip6_15
  · exact strip6_16
  · exact strip6_17
  · exact strip6_18
  · exact strip6_19
  · exact strip6_20
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_0 : classPiece forb table6 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_1 : classPiece forb table6 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_2 : classPiece forb table6 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_3 : classPiece forb table6 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_4 : classPiece forb table6 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_5 : classPiece forb table6 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_6 : classPiece forb table6 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_7 : classPiece forb table6 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_8 : classPiece forb table6 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part6_9 : classPiece forb table6 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem partAll6 (b : Fin 10) : classPiece forb table6 b = true := by
  fin_cases b
  · exact part6_0
  · exact part6_1
  · exact part6_2
  · exact part6_3
  · exact part6_4
  · exact part6_5
  · exact part6_6
  · exact part6_7
  · exact part6_8
  · exact part6_9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf6 : Cap dis forb X6 Y6 := stripeBound (stripesAreCliques forb table6 partAll6) stripAll6
def stripe7c0 : Array (List Nat) := #[[],[],[],[],[],[],[],[6784],[],[],[37],[2258],[],[514],[],[],[4280],[7212,4113],[],[7753],[2569,2084,1035,1586]]
def stripe7c1 : Array (List Nat) := #[[],[7864],[6955],[3367,2120],[1830],[],[],[6273],[],[],[268],[],[2260,7688],[],[],[2118],[],[4114],[2049]]
def stripe7c2 : Array (List Nat) := #[[6412],[7979],[1318],[2829,7435],[],[],[],[6356],[],[],[],[2633],[7710,5124],[521],[],[],[4736],[],[],[4644]]
def stripe7c3 : Array (List Nat) := #[[],[],[1059],[7240,1807],[267],[],[],[3879,6659],[],[],[211],[],[5161],[],[],[],[4794],[4096],[],[2119,7686]]
def stripe7c4 : Array (List Nat) := #[[],[4795,7809,6839],[782],[3256,6983],[2772],[],[],[],[],[],[],[],[],[],[],[],[4281],[],[2174],[4608,7710,5124]]
def stripe7c5 : Array (List Nat) := #[[],[],[],[7353],[808,2049,1834],[],[],[6439],[],[],[],[2315,2564],[2048,7686,4656],[],[],[],[4223],[],[],[4680]]
def stripe7c6 : Array (List Nat) := #[[],[],[],[2319,3282],[698,1663],[],[],[6868],[],[],[270,7698],[],[],[],[],[2231],[],[6782],[2051],[5192,2106],[519]]
def stripe7c7 : Array (List Nat) := #[[],[],[5304],[7891],[182],[],[],[6443],[],[],[212],[2053],[],[],[],[2235],[],[],[2686,2065],[2120,4655],[515]]
def stripe7c8 : Array (List Nat) := #[[4879],[],[639],[3340,6926],[],[],[],[3710,6150],[],[],[7892],[],[7705,4643],[],[],[2121],[],[],[],[2063],[516]]
def stripe7c9 : Array (List Nat) := #[[],[],[778],[],[],[],[4395],[],[],[],[0],[],[],[],[],[2175],[],[4154],[],[7695,4615],[1067,2615,2054,3]]
def stripe7c10 : Array (List Nat) := #[[],[7948,4362],[],[7437],[1027],[],[4394],[6660],[],[],[7750],[],[7893,4645],[],[],[],[1720],[4223],[],[7688]]
def stripe7c11 : Array (List Nat) := #[[],[1807],[],[7949,2315],[266,2633],[],[],[6270],[],[],[],[2055],[2259,4657],[4],[],[],[],[],[],[7698,2084]]
def stripe7c12 : Array (List Nat) := #[[],[],[187],[2742],[641,2174],[],[4393],[],[],[],[271],[],[5333,7697,2106],[],[],[2048],[],[],[],[5121],[517]]
def stripe7c13 : Array (List Nat) := #[[],[],[4793],[7296],[1802,268,783],[],[4222],[6149],[],[],[],[2560],[7696],[],[],[],[4282],[],[],[4645],[24]]
def stripe7c14 : Array (List Nat) := #[[],[3911,1723],[269,723],[3910],[294,810],[],[4224],[],[],[],[],[2261],[],[],[],[],[1608],[6663]]
def stripe7c15 : Array (List Nat) := #[[],[2234],[],[2826,3087,6927],[],[],[4307],[6657,3600],[],[],[],[2630],[],[],[],[],[4792],[6656],[],[5164],[526]]
def stripe7c16 : Array (List Nat) := #[[7434],[7950],[4905],[3368,2347],[],[],[],[6442],[],[],[],[2631],[7685],[211],[],[],[1723],[6691],[2687],[],[16]]
def stripe7c17 : Array (List Nat) := #[[5306],[7893],[212],[],[1833,183],[],[],[6782],[],[],[],[2119],[7891],[],[],[],[4283],[],[],[2064,5156],[1]]
def stripe7c18 : Array (List Nat) := #[[],[],[6438,295],[],[184,811,1721],[],[],[6355],[],[],[],[2828],[],[],[],[],[4225],[4132],[2063,2573],[7751]]
def stripe7c19 : Array (List Nat) := #[[],[7434],[],[1806],[2231,1805],[],[],[6438],[],[],[267],[],[4613,5332,7695],[],[],[],[1663],[],[],[4679,5123]]
def stripe7c20 : Array (List Nat) := #[[],[7867],[297,7466],[296],[516,2854],[],[],[],[],[],[7751],[],[],[0,520],[],[],[4734],[7206]]
def stripe7c21 : Array (List Nat) := #[[],[],[],[],[],[],[],[6785],[],[],[7893],[2054],[2086],[513],[],[],[4679],[],[1554,5651],[5163],[1556,1045,2595]]
def stripe7c22 : Array (List Nat) := #[[],[],[],[3366,2576,7467],[2858],[],[],[],[],[],[7680,36],[2563],[],[],[],[2234],[],[7297,4151,6664],[2071]]
def stripe7c23 : Array (List Nat) := #[[],[],[7438],[2176,1804,3338],[],[],[],[6144,3599],[],[],[71],[],[2085],[523],[],[],[4790],[],[],[4653],[4]]
def stripe7c24 : Array (List Nat) := #[[],[],[694],[],[699,2743],[],[],[6953,6151],[],[],[7891],[],[],[],[],[],[],[7209,4133],[2175],[5191,7697],[22]]
def stripe7c25 : Array (List Nat) := #[[],[6923],[299],[],[1722,2316],[],[],[6357],[],[],[],[2831],[5121],[],[],[],[1719],[],[1664],[2048,7687]]
def stripe7c26 : Array (List Nat) := #[[5390],[1835,3368],[],[7946,3400],[210,1321,2773],[],[],[],[],[],[],[],[],[],[],[2083],[4608,4101],[],[2064]]
def stripe7c27 : Array (List Nat) := #[[],[],[697,1207,6843],[6869],[2632],[],[],[6866],[],[],[],[],[],[],[],[],[],[7294,4155],[1553],[4616,5157],[514]]
def stripe7c28 : Array (List Nat) := #[[],[],[5815,1208],[1723,7865],[],[],[],[6950,3601],[],[],[38],[2260],[],[],[],[],[4680],[6785],[2562],[4613]]
def stripe7c29 : Array (List Nat) := #[[7496],[4937],[4382,5416],[326,807,3855,4423],[3759],[],[],[],[756],[],[],[],[],[1640]]
def stripe7c30 : Array (List Nat) := #[[],[],[],[],[4929],[],[],[],[616],[],[],[4355,3627,3122],[],[1711],[],[],[],[4152,7207],[4154,2068],[],[2067,1562]]
def stripe7c31 : Array (List Nat) := #[[],[4278],[1094],[2260,6842],[2631],[],[],[3794],[],[],[],[],[],[],[],[],[],[4112,6702],[2560,1561],[5158]]
def stripe7c32 : Array (List Nat) := #[[],[],[4282],[3142,2345],[780,2771],[],[4133],[],[],[],[],[],[4616],[16],[],[2119],[],[7170],[1662,2574]]
def stripe7c33 : Array (List Nat) := #[[],[],[183,698],[],[2744],[],[],[6354],[],[],[7695],[2830],[5158],[],[],[],[],[],[1541,2177,2572],[4681],[2]]
def stripe7c34 : Array (List Nat) := #[[],[],[],[],[],[],[],[3795],[],[],[7950],[],[2108],[],[],[2084],[1665],[],[2568],[7706],[0,2616,1560,1053]]
def stripe7c35 : Array (List Nat) := #[[],[],[],[6410,4877,7950,1832],[2827],[],[],[3878],[],[],[],[],[2258,7706],[2],[],[],[4096,1554],[],[],[4646]]
def stripe7c36 : Array (List Nat) := #[[],[7976],[],[],[2343,2857],[],[],[],[],[],[],[2829],[5330,7687],[23,525],[],[],[4166,1551,4610],[6783],[],[4643]]
def stripe7c37 : Array (List Nat) := #[[],[],[],[],[3744],[],[],[],[125],[],[],[4873],[],[1220],[],[],[7214,5150],[],[4655,2569],[4658],[1037,2096]]
def stripe7c38 : Array (List Nat) := #[[4901,6440],[],[1234],[1290],[1152,2830],[],[],[6954],[],[],[],[],[],[213],[],[2085],[4737],[],[],[2066],[585]]
def stripe7c39 : Array (List Nat) := #[[],[],[1206],[],[725,1209],[],[],[6951],[],[],[],[2259],[],[],[],[],[1536,4609],[4156,7205],[1562],[4614],[21]]
def stripe7c40 : Array (List Nat) := #[[6839],[6328],[],[7974],[585,2770,1323],[],[],[],[],[],[],[2562],[5155],[],[],[],[1606],[],[1536,2070,2571]]
def stripe7c41 : Array (List Nat) := #[[],[3879],[583,7949],[],[2342,2831],[],[],[3712],[],[],[],[],[4608,5160],[515,17],[],[],[4678]]
def stripe7c42 : Array (List Nat) := #[[],[5817],[1320],[],[2747],[],[],[3881],[],[],[7890],[2056],[4644,5123],[],[],[],[],[4111],[2689,1566],[],[71]]
def stripe7c43 : Array (List Nat) := #[[],[],[],[2771,5815],[2344,2859],[],[],[],[],[],[7752],[],[4818],[],[],[],[1721],[7168,6701],[2066,1542,2570]]
def stripe7c44 : Array (List Nat) := #[[5925],[5923],[4936,6969],[],[3232],[],[],[7460],[],[],[],[4361],[],[2762],[],[],[],[],[3688,3102],[],[2070]]
def stripe7c45 : Array (List Nat) := #[[6437,181],[],[],[],[],[],[],[],[265],[],[],[5641],[],[],[],[],[],[],[5757,1563,5176,4118],[],[1084,2607]]
def stripe7c46 : Array (List Nat) := #[[],[],[7702],[],[4789],[],[],[7971],[],[],[],[4852],[],[2685,522],[],[],[],[],[5677,4108,5160],[],[2581,1038]]
def stripe7c47 : Array (List Nat) := #[[7462],[],[810],[3255],[1293],[],[4392],[],[],[],[],[2316],[],[725,18],[],[],[4167],[6693],[1665,2561]]
def stripe7c48 : Array (List Nat) := #[[],[3913,6982],[5918,809],[1665,713,5959,3198],[],[],[],[6272],[],[],[7946],[],[],[210],[],[],[4793],[],[],[5190]]
def stripe7c49 : Array (List Nat) := #[[],[],[781],[2235],[],[],[],[3796],[],[],[7948],[],[7708],[20],[],[],[4735],[4131,6662],[],[7750,5122],[521]]
def stripe7c50 : Array (List Nat) := #[[6865],[],[4366,5447,3771,7453],[],[3392],[],[],[],[805],[],[],[3337],[],[1744],[],[],[5280],[],[4733]]
def stripe7c51 : Array (List Nat) := #[[],[2857],[3855,1319],[6729],[],[],[],[6867],[],[],[7949],[],[2063,5157],[],[],[],[4278],[7296],[1543],[7752]]
def stripe7c52 : Array (List Nat) := #[[],[],[],[2231],[782,2826],[],[4309],[],[],[],[],[],[2104,4615],[],[],[2177],[],[7171],[],[7696],[582,19]]
def stripe7c53 : Array (List Nat) := #[[],[6412],[1291],[2317],[],[],[],[3882],[],[],[],[2318],[5120,7698,2103,4654],[],[],[],[4104,1609],[4225]]
def stripe7c54 : Array (List Nat) := #[[6473],[6351,4879,6951,1744],[4423],[5400,2888],[3336,1862],[],[],[7799],[],[],[],[],[],[1199]]
def stripe7c55 : Array (List Nat) := #[[7461],[],[],[],[4921],[],[],[],[291],[],[],[3848,4154,3102],[],[2229,19],[],[],[5691],[],[3703],[2103],[2073]]
def stripe7c56 : Array (List Nat) := #[[],[7459,2880],[],[6424],[4417],[],[],[],[292],[],[],[4165,3132,5166],[],[2679],[],[],[5295],[],[],[],[2093]]
def stripe7c57 : Array (List Nat) := #[[],[],[],[],[],[],[4308],[],[],[],[],[2827],[],[],[],[2120],[5675],[],[2688],[2107],[1550,15,518,1065,2087,2600]]
def stripe7c58 : Array (List Nat) := #[[259],[],[],[],[],[],[],[],[],[],[],[],[4658,5164],[1205],[],[],[5134],[],[4220,3613],[],[2605,2090,1081,1546]]
def stripe7c59 : Array (List Nat) := #[[],[5163],[],[6340],[4165],[],[],[],[285],[],[],[],[4653,5159],[2249],[],[],[5645],[],[4732,5641],[],[2571]]
def stripe7c60 : Array (List Nat) := #[[5448],[],[806,128,6471,7494],[7686,1749],[1538,2560,296],[],[],[],[],[],[7696]]
def stripe7c61 : Array (List Nat) := #[[],[5951],[],[6452],[4928],[],[],[7293],[],[],[],[5896],[],[2756,524],[],[],[7237,6703,5170],[],[],[],[2599]]
def stripe7c62 : Array (List Nat) := #[[],[],[],[6954],[1319],[],[4390],[],[],[],[210,7697],[],[],[3,518],[],[],[1718],[7204,6706],[1663],[],[583]]
def stripe7c63 : Array (List Nat) := #[[7350],[7951],[],[5416,7866],[295],[],[],[6955],[],[],[],[2771],[2084],[],[],[],[4791],[],[2176,1544],[],[73]]
def stripe7c64 : Array (List Nat) := #[[],[7753,5390],[],[2687],[2314],[],[4391],[],[],[],[],[2317],[7707,4646],[517,212],[],[],[4224],[],[],[],[584]]
def stripe7c65 : Array (List Nat) := #[[],[7462],[329],[7439,2065],[1806,2856],[],[],[],[],[],[],[2770],[],[519],[],[],[4169],[],[2048],[5155]]
def stripe7c66 : Array (List Nat) := #[[],[],[],[],[3898],[],[],[7454],[],[],[],[4872,3597],[],[1204,526],[],[],[6172],[],[4712,2072,1565],[],[1566]]
def stripe7c67 : Array (List Nat) := #[[],[],[37],[7351,7751],[2232,2689],[],[],[3602],[],[],[7947],[],[],[512],[],[],[],[7203],[],[7708],[72,2565]]
def stripe7c68 : Array (List Nat) := #[[5817],[7350],[1150,548],[7355],[2746],[],[],[3584],[],[],[72],[],[],[],[],[],[],[4134],[],[7685],[513]]
def stripe7c69 : Array (List Nat) := #[[],[4390],[],[],[696,2315,2829],[],[],[3711],[],[],[],[],[7890],[],[],[2086],[4168],[],[2563],[7705,4657]]
def stripe7c70 : Array (List Nat) := #[[],[7866],[5927],[4905],[126,1718,2688],[],[],[],[],[],[],[2048,2561],[5156],[],[],[],[],[],[1551],[],[522]]
def stripe7c71 : Array (List Nat) := #[[],[5929,3399,7375],[],[4366,4916,6326],[3897],[],[],[7939],[],[],[],[],[],[2256],[],[],[7343],[],[5751]]
def stripe7c72 : Array (List Nat) := #[[5961,4795],[4934,3392],[],[5940,840],[3391],[],[],[],[637],[],[],[5384],[],[1737],[],[],[6324]]
def stripe7c73 : Array (List Nat) := #[[],[6975],[],[],[3904],[],[],[],[581],[],[],[4108,5651],[],[2767],[],[],[7861,7194],[],[],[2104,4654]]
def stripe7c74 : Array (List Nat) := #[[308],[4425,3340,3851,5446],[4922],[1337],[],[],[],[7287],[],[],[],[3843],[],[2769],[],[],[6319]]
def stripe7c75 : Array (List Nat) := #[[],[],[],[3339,1834,7465],[5,2687],[],[],[],[],[],[7951],[],[7892,2083],[24],[],[],[1552],[],[],[],[512]]
def stripe7c76 : Array (List Nat) := #[[],[],[267],[4282,184,6955],[2742],[],[],[6783],[],[],[213],[],[],[516],[],[],[],[6694],[],[7680]]
def stripe7c77 : Array (List Nat) := #[[],[7207,4416],[5959],[779,4404],[4922],[],[],[7965],[],[],[],[4340,5140],[],[2684],[],[],[6816]]
def stripe7c78 : Array (List Nat) := #[[],[],[],[],[3393],[],[],[7453],[],[],[],[3316,5176],[],[1143],[],[],[5301],[6705,7211],[4138],[],[2061,1580]]
def stripe7c79 : Array (List Nat) := #[[],[],[5388],[1835,7807],[1291],[],[4306],[],[],[],[],[2826],[4655,2064],[],[],[],[1664],[],[],[5120],[520]]
def stripe7c80 : Array (List Nat) := #[[7377],[],[5406],[201,1043],[4271],[],[],[],[804],[],[],[4360],[],[1226],[],[],[],[],[4677,3633,5687]]
def stripe7c81 : Array (List Nat) := #[[],[3876],[3786,4125],[],[3828],[],[],[7960],[],[],[],[3086],[],[1745],[],[],[6325],[],[4165,3643],[],[2586]]
def stripe7c82 : Array (List Nat) := #[[],[],[],[5899,3254],[1747],[],[],[6440],[],[],[],[2319],[2261],[1],[],[2233],[],[4222],[],[2085,7707],[70]]
def stripe7c83 : Array (List Nat) := #[[5179],[],[],[],[4355],[],[],[],[104],[],[],[4649],[5163,2105],[2228],[],[],[],[],[2069],[],[1605,2585,2064]]
def stripe7c84 : Array (List Nat) := #[[],[],[7977,6326,72],[2858],[70],[],[],[3883],[],[],[35],[2773],[4614],[],[],[],[1607],[6784],[2564,1552]]
def stripe7c85 : Array (List Nat) := #[[328],[2256,6473],[],[8007,4620,5912],[4677,1350],[],[],[],[119],[],[],[],[],[1743]]
def stripe7c86 : Array (List Nat) := #[[180],[],[],[],[],[],[],[7804],[],[],[],[5891,5160],[],[],[],[],[],[4153],[3132],[],[2117,1553,1051,2561]]
def stripe7c87 : Array (List Nat) := #[[293],[2889,5418],[6927,7965,3870],[],[4415],[],[],[],[],[],[],[3331],[],[1716],[],[],[],[],[3191]]
def stripe7c88 : Array (List Nat) := #[[],[],[],[],[3765],[],[],[7945],[],[],[],[],[],[1655],[],[],[5144],[],[4629],[2105,5161],[2106,1576,1073,2579]]
def stripe7c89 : Array (List Nat) := #[[6951],[],[],[1318,7978,6952],[1211,2686],[],[],[],[],[],[],[2118],[7680],[22],[],[],[],[6692,7169]]
def stripe7c90 : Array (List Nat) := #[[5960],[2887,2097],[4394,6346,8006],[4888],[4873],[],[],[7272],[],[],[],[],[],[1717],[],[],[],[],[],[],[1564]]
def stripe7c91 : Array (List Nat) := #[[280],[7494,2377],[6472,5658,6941,7865],[695],[4872],[],[],[],[],[],[],[],[],[2629]]
def stripe7c92 : Array (List Nat) := #[[],[],[7496,4894],[],[4409],[],[],[7461],[],[],[],[3336,4629],[7709],[2223],[],[],[],[],[5736,3597]]
def stripe7c93 : Array (List Nat) := #[[],[6947],[],[],[4927],[],[],[7972],[],[],[],[3141,3643],[],[2740],[],[],[],[],[4124,3708],[5160],[20,1592]]
def stripe7c94 : Array (List Nat) := #[[4817],[6435,3280],[],[1352],[3849],[],[],[],[797],[],[],[],[],[2173],[],[],[5300],[],[3607,5657]]
def stripe7c95 : Array (List Nat) := #[[119],[],[],[],[3331],[],[],[],[],[],[],[3096],[],[],[],[],[7348],[],[],[4656],[2629,1062,524,1578,2091]]
def stripe7c96 : Array (List Nat) := #[[],[],[4877,1290],[1609,2830],[1207],[],[4134],[6952],[],[],[],[2120],[],[723],[],[],[4222,4612],[],[],[],[17]]
def stripe7c97 : Array (List Nat) := #[[],[],[6169,6857],[5316],[3316],[],[],[],[798],[],[],[],[],[2250],[],[],[5792,7725],[],[3653,4144]]
def stripe7c98 : Array (List Nat) := #[[],[2318,7718],[3911,1292],[2631,4793],[1236],[],[],[3797],[],[],[7753],[],[],[],[],[2176],[4102],[],[],[7709]]
def stripe7c99 : Array (List Nat) := #[[4929,124],[4815],[7993],[],[3903],[],[],[],[],[],[],[4867],[],[],[],[],[6725,5681,7705],[],[],[],[1048]]
def stripe7c100 : Array (List Nat) := #[[4937],[2375,3256],[],[2745,6785],[2258,1295],[],[4223],[],[],[],[],[2121],[4821],[],[],[],[4279],[],[],[2086]]
def stripe7c101 : Array (List Nat) := #[[],[],[7354],[6840],[2118,2745],[],[4096],[],[],[],[269],[],[2066],[],[],[],[],[7208],[2050,2565],[5193],[1028]]
def stripe7c102 : Array (List Nat) := #[[6328],[],[],[6843,2233,1554,7862],[],[],[4131],[6441],[],[],[],[2772],[],[],[],[],[1662],[],[2052,2566],[2118]]
def stripe7c103 : Array (List Nat) := #[[7489],[4927,5306,3401],[5960],[6470,797],[327,4416],[],[],[7944],[],[],[],[],[],[2117]]
def stripe7c104 : Array (List Nat) := #[[7223],[4141],[],[],[3386],[],[],[],[264],[],[],[],[5162],[1231],[],[],[5701,6667],[],[5239],[],[1074,1584]]
def stripe7c105 : Array (List Nat) := #[[],[2829],[],[2746,6924],[1096],[],[],[6271],[],[],[266],[],[4820,5122],[],[],[2232],[1553],[],[],[4678]]
def stripe7c106 : Array (List Nat) := #[[321],[6185,5439],[],[1309],[],[],[],[],[293],[],[],[5189,5677,4665],[],[1661],[],[],[6836]]
def stripe7c107 : Array (List Nat) := #[[313],[],[3898],[4109,3892],[],[],[],[7292],[],[],[],[5897],[],[2255],[],[],[7735,6304,5661]]
def stripe7c108 : Array (List Nat) := #[[7497],[4423,7487],[],[1225,7463,5388,1722],[1607],[],[],[3880],[],[],[70],[],[5331],[],[],[2174]]
def stripe7c109 : Array (List Nat) := #[[6984,4907,202],[],[7881],[5828],[3380],[],[],[],[776],[],[],[],[],[],[],[],[5180,7349,6713],[],[3197]]
def stripe7c110 : Array (List Nat) := #[[],[],[4636],[838,4804],[4783],[],[],[],[771],[],[],[],[],[2664],[],[],[7699],[],[5130],[],[1558]]
def stripe7c111 : Array (List Nat) := #[[5418,6465,327],[5839],[1353,7369],[2376],[4277,838],[],[],[7432],[],[],[],[],[],[1148]]
def stripe7c112 : Array (List Nat) := #[[6353,320],[6985],[5946],[4935],[],[],[],[],[259],[],[],[],[],[1660],[],[],[7855,6186,7178]]
def stripe7c113 : Array (List Nat) := #[[326],[],[6410,841],[7977,2343,7175,1720,6664],[2630],[],[],[6656]]
def stripe7c114 : Array (List Nat) := #[[],[7978],[3883],[2857],[2855],[],[],[],[],[],[73],[],[2065],[724],[],[],[4795,4103],[7295,6703],[],[],[1042]]
def stripe7c115 : Array (List Nat) := #[[104],[],[],[],[4360],[],[],[],[],[],[],[4635,5671],[],[],[],[],[7840],[],[],[],[1582,523,2575,23,2077,1068]]
def stripe7c116 : Array (List Nat) := #[[],[1856],[5434],[6153],[4404],[],[],[],[631],[],[],[3653],[],[2720],[],[],[6166,7719],[],[],[],[1071]]
def stripe7c117 : Array (List Nat) := #[[6472,319],[8009,1586,3119,2368],[],[5446],[],[],[],[],[777],[],[],[],[],[1605],[],[],[6697]]
def stripe7c118 : Array (List Nat) := #[[6949],[6463],[6680],[],[4916],[],[],[],[803],[],[],[5385,3116,4138],[],[1233],[],[],[6837,7188],[],[5244]]
def stripe7c119 : Array (List Nat) := #[[4668,5841,208],[4652,5327,5901],[3912],[6471],[3247],[],[],[7237]]
def stripe7c120 : Array (List Nat) := #[[5441,5690,314],[1863,2745],[],[4422,825],[],[],[],[],[286],[],[],[5379],[],[1093]]
def stripe7c121 : Array (List Nat) := #[[196],[3904,6470],[6984,6458],[],[3337],[],[],[7805],[],[],[],[],[],[],[],[],[7860,6677]]
def stripe7c122 : Array (List Nat) := #[[6201],[],[5834],[285],[3764],[],[],[],[244],[],[],[],[],[2244],[],[],[],[],[3141,5140],[],[2587]]
def stripe7c123 : Array (List Nat) := #[[5413,285],[5674,4899],[],[],[4788],[],[],[],[],[],[],[5876,5146,4118],[],[2768],[],[],[],[],[3116,3709]]
def stripe7c124 : Array (List Nat) := #[[175],[6696],[],[],[],[],[],[7427],[],[],[],[],[],[],[],[],[],[6704,7210],[5701,4619],[],[1047,2580,2060]]
def stripe7c125 : Array (List Nat) := #[[207],[4304],[],[4292,3598],[3848],[],[],[7973],[],[],[],[],[],[],[],[],[7328,5164],[],[5189,4635]]
def stripe7c126 : Array (List Nat) := #[[291],[4388],[],[5642,3864],[3905],[],[],[],[],[],[],[4677,5687],[],[2741],[],[],[],[],[4221,5166]]
def stripe7c127 : Array (List Nat) := #[[],[2346],[271],[2854],[2828],[],[4132],[3713],[],[],[],[],[],[722,15],[],[2230],[4611],[],[2567],[2121]]
def stripe7c128 : Array (List Nat) := #[[5953,6712,264],[],[],[],[],[],[],[],[],[],[],[],[],[1232],[],[],[5812,6683,7689],[],[5245],[],[1083,2076,1596]]
def stripe7c129 : Array (List Nat) := #[[],[],[4424,7481],[4394,1206,268],[4256],[],[],[7459],[],[],[],[5364],[],[1738],[],[],[5655],[],[3176]]
def stripe7c130 : Array (List Nat) := #[[160],[],[],[],[],[],[],[],[124],[],[],[4124,3849],[],[],[],[],[],[],[5671],[],[1093,1543,2570,2050]]
def stripe7c131 : Array (List Nat) := #[[],[2340],[4810],[4376],[4768],[],[],[7966],[],[],[],[3828],[],[1732],[],[],[],[],[5224,4649,3122]]
def stripe7c132 : Array (List Nat) := #[[],[],[185],[],[],[],[4225],[6658],[],[],[],[2632],[4819],[],[],[],[1722],[6661],[],[2083,5159],[18,1594,525]]
def stripe7c133 : Array (List Nat) := #[[329],[],[4935,5899,6982,3614],[1864,3780],[3385],[],[],[7749],[],[],[],[],[],[1184]]
def stripe7c134 : Array (List Nat) := #[[6985,292],[5958],[5448],[5447,5927,3883],[3653],[],[],[],[],[],[],[],[],[1128]]
def stripe7c135 : Array (List Nat) := #[[265],[],[],[],[],[],[],[],[],[],[],[],[2107],[2257],[],[],[7749,6202,7208],[],[4200],[],[2617,2071]]
def stripe7c136 : Array (List Nat) := #[[],[3767,2852,5411],[],[4934],[4867],[],[],[],[792],[],[],[5130,4144],[],[1149],[],[],[5807],[],[],[5162]]
def stripe7c137 : Array (List Nat) := #[[],[],[4410,5147],[5428,313],[4340],[],[],[7784],[],[],[],[3607,5657,4655],[],[1696]]
def stripe7c138 : Array (List Nat) := #[[4936,5929,201],[5449,4907],[5322],[3911],[3141,2374],[],[],[],[636]]
def stripe7c139 : Array (List Nat) := #[[5329],[],[7191],[],[3892],[],[],[7412],[],[],[],[3613],[],[1225],[],[],[6213],[],[4215,3096],[2108]]
def stripe7c140 : Array (List Nat) := #[[],[],[],[7380,5304,3771],[2230],[],[],[6152,6869],[],[],[],[2314],[],[],[],[],[4681],[4224,7172],[1564],[2065]]
def stripe7c141 : Array (List Nat) := #[[5449],[6440,3792,6863],[],[328],[4361],[],[],[],[280],[],[],[],[],[2735],[],[],[],[],[5756,4665]]
def stripe7c142 : Array (List Nat) := #[[209],[1828],[4298],[],[3843],[],[],[7448],[],[],[],[],[],[],[],[],[5813,6192],[],[4727,5146,3086]]
def stripe7c143 : Array (List Nat) := #[[],[7497],[],[21,5131],[4410],[],[],[],[69],[],[],[],[],[2208],[],[],[],[],[3627,2067],[],[2057,2601]]
def stripe7c144 : Array (List Nat) := #[[6923,5901],[3630],[6430],[1350],[3253],[],[],[7433],[],[],[],[],[],[2761],[],[],[],[],[3196],[],[2103]]
def stripe7c145 : Array (List Nat) := #[[6977,286],[3364],[],[],[3252],[],[],[],[],[],[],[5701,4619,3633],[],[2152]]
def stripe7c146 : Array (List Nat) := #[[125],[1865,2608],[],[],[4852],[],[],[],[],[],[],[],[],[],[],[],[6831],[],[],[],[1054,2606,1573,2097]]
def stripe7c147 : Array (List Nat) := #[[244],[],[],[532],[],[],[],[],[],[],[],[],[],[2172,21],[],[],[5189,6156,7224],[],[],[],[2107,1539,1032]]
def stripe7c148 : Array (List Nat) := #[[69]]
def stripe7c149 : Array (List Nat) := #[[],[5961,2768],[8008],[5958,6438,7495],[4276],[],[],[7924],[],[],[],[],[],[2167],[],[],[],[],[],[],[1548]]
def stripe7page0 : Array (Array (List Nat)) := #[stripe7c0,stripe7c1,stripe7c2,stripe7c3,stripe7c4,stripe7c5,stripe7c6,stripe7c7]
def stripe7page1 : Array (Array (List Nat)) := #[stripe7c8,stripe7c9,stripe7c10,stripe7c11,stripe7c12,stripe7c13,stripe7c14,stripe7c15]
def stripe7page2 : Array (Array (List Nat)) := #[stripe7c16,stripe7c17,stripe7c18,stripe7c19,stripe7c20,stripe7c21,stripe7c22,stripe7c23]
def stripe7page3 : Array (Array (List Nat)) := #[stripe7c24,stripe7c25,stripe7c26,stripe7c27,stripe7c28,stripe7c29,stripe7c30,stripe7c31]
def stripe7page4 : Array (Array (List Nat)) := #[stripe7c32,stripe7c33,stripe7c34,stripe7c35,stripe7c36,stripe7c37,stripe7c38,stripe7c39]
def stripe7page5 : Array (Array (List Nat)) := #[stripe7c40,stripe7c41,stripe7c42,stripe7c43,stripe7c44,stripe7c45,stripe7c46,stripe7c47]
def stripe7page6 : Array (Array (List Nat)) := #[stripe7c48,stripe7c49,stripe7c50,stripe7c51,stripe7c52,stripe7c53,stripe7c54,stripe7c55]
def stripe7page7 : Array (Array (List Nat)) := #[stripe7c56,stripe7c57,stripe7c58,stripe7c59,stripe7c60,stripe7c61,stripe7c62,stripe7c63]
def stripe7page8 : Array (Array (List Nat)) := #[stripe7c64,stripe7c65,stripe7c66,stripe7c67,stripe7c68,stripe7c69,stripe7c70,stripe7c71]
def stripe7page9 : Array (Array (List Nat)) := #[stripe7c72,stripe7c73,stripe7c74,stripe7c75,stripe7c76,stripe7c77,stripe7c78,stripe7c79]
def stripe7page10 : Array (Array (List Nat)) := #[stripe7c80,stripe7c81,stripe7c82,stripe7c83,stripe7c84,stripe7c85,stripe7c86,stripe7c87]
def stripe7page11 : Array (Array (List Nat)) := #[stripe7c88,stripe7c89,stripe7c90,stripe7c91,stripe7c92,stripe7c93,stripe7c94,stripe7c95]
def stripe7page12 : Array (Array (List Nat)) := #[stripe7c96,stripe7c97,stripe7c98,stripe7c99,stripe7c100,stripe7c101,stripe7c102,stripe7c103]
def stripe7page13 : Array (Array (List Nat)) := #[stripe7c104,stripe7c105,stripe7c106,stripe7c107,stripe7c108,stripe7c109,stripe7c110,stripe7c111]
def stripe7page14 : Array (Array (List Nat)) := #[stripe7c112,stripe7c113,stripe7c114,stripe7c115,stripe7c116,stripe7c117,stripe7c118,stripe7c119]
def stripe7page15 : Array (Array (List Nat)) := #[stripe7c120,stripe7c121,stripe7c122,stripe7c123,stripe7c124,stripe7c125,stripe7c126,stripe7c127]
def stripe7page16 : Array (Array (List Nat)) := #[stripe7c128,stripe7c129,stripe7c130,stripe7c131,stripe7c132,stripe7c133,stripe7c134,stripe7c135]
def stripe7page17 : Array (Array (List Nat)) := #[stripe7c136,stripe7c137,stripe7c138,stripe7c139,stripe7c140,stripe7c141,stripe7c142,stripe7c143]
def stripe7page18 : Array (Array (List Nat)) := #[stripe7c144,stripe7c145,stripe7c146,stripe7c147,stripe7c148,stripe7c149]
def table7 (k : Nat) : Array (List Nat) := if k < 150 then (if k < 72 then (if k < 32 then (if k < 16 then (if k < 8 then (stripe7page0[k%8]?.getD #[]) else (stripe7page1[k%8]?.getD #[])) else (if k < 24 then (stripe7page2[k%8]?.getD #[]) else (stripe7page3[k%8]?.getD #[]))) else (if k < 48 then (if k < 40 then (stripe7page4[k%8]?.getD #[]) else (stripe7page5[k%8]?.getD #[])) else (if k < 56 then (stripe7page6[k%8]?.getD #[]) else (if k < 64 then (stripe7page7[k%8]?.getD #[]) else (stripe7page8[k%8]?.getD #[]))))) else (if k < 112 then (if k < 88 then (if k < 80 then (stripe7page9[k%8]?.getD #[]) else (stripe7page10[k%8]?.getD #[])) else (if k < 96 then (stripe7page11[k%8]?.getD #[]) else (if k < 104 then (stripe7page12[k%8]?.getD #[]) else (stripe7page13[k%8]?.getD #[])))) else (if k < 128 then (if k < 120 then (stripe7page14[k%8]?.getD #[]) else (stripe7page15[k%8]?.getD #[])) else (if k < 136 then (stripe7page16[k%8]?.getD #[]) else (if k < 144 then (stripe7page17[k%8]?.getD #[]) else (stripe7page18[k%8]?.getD #[])))))) else #[]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_0 : stripeOK dis X7 Y7 table7 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_1 : stripeOK dis X7 Y7 table7 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_2 : stripeOK dis X7 Y7 table7 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_3 : stripeOK dis X7 Y7 table7 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_4 : stripeOK dis X7 Y7 table7 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_5 : stripeOK dis X7 Y7 table7 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_6 : stripeOK dis X7 Y7 table7 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_7 : stripeOK dis X7 Y7 table7 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_8 : stripeOK dis X7 Y7 table7 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_9 : stripeOK dis X7 Y7 table7 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_10 : stripeOK dis X7 Y7 table7 10 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_11 : stripeOK dis X7 Y7 table7 11 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_12 : stripeOK dis X7 Y7 table7 12 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_13 : stripeOK dis X7 Y7 table7 13 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_14 : stripeOK dis X7 Y7 table7 14 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_15 : stripeOK dis X7 Y7 table7 15 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_16 : stripeOK dis X7 Y7 table7 16 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_17 : stripeOK dis X7 Y7 table7 17 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_18 : stripeOK dis X7 Y7 table7 18 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_19 : stripeOK dis X7 Y7 table7 19 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem strip7_20 : stripeOK dis X7 Y7 table7 20 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem stripAll7 (b : Fin 21) : stripeOK dis X7 Y7 table7 b = true := by
  fin_cases b
  · exact strip7_0
  · exact strip7_1
  · exact strip7_2
  · exact strip7_3
  · exact strip7_4
  · exact strip7_5
  · exact strip7_6
  · exact strip7_7
  · exact strip7_8
  · exact strip7_9
  · exact strip7_10
  · exact strip7_11
  · exact strip7_12
  · exact strip7_13
  · exact strip7_14
  · exact strip7_15
  · exact strip7_16
  · exact strip7_17
  · exact strip7_18
  · exact strip7_19
  · exact strip7_20
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_0 : classPiece forb table7 0 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_1 : classPiece forb table7 1 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_2 : classPiece forb table7 2 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_3 : classPiece forb table7 3 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_4 : classPiece forb table7 4 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_5 : classPiece forb table7 5 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_6 : classPiece forb table7 6 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_7 : classPiece forb table7 7 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_8 : classPiece forb table7 8 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem part7_9 : classPiece forb table7 9 = true := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem partAll7 (b : Fin 10) : classPiece forb table7 b = true := by
  fin_cases b
  · exact part7_0
  · exact part7_1
  · exact part7_2
  · exact part7_3
  · exact part7_4
  · exact part7_5
  · exact part7_6
  · exact part7_7
  · exact part7_8
  · exact part7_9
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem leaf7 : Cap dis forb X7 Y7 := stripeBound (stripesAreCliques forb table7 partAll7) stripAll7
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def G1 : Nat := (fromWords [0,1116753065379102720,4362316661637120,17874769586545491968,247])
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
theorem incOk2 : incOK true forb 148 X2 Y2 X3 Y3 := by unfold incOK bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem excOk2 : excOK true G2 X2 Y2 X4 Y4 := by unfold excOK bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def G5 : Nat := (fromWords [0,138542697151488,541182410748,567470887532494848])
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
    ((ps[i.val]?.getD []).all (fun a => weightAt weights a.1 == weightAt weights a.2) = true) ∧
    moveWord (ps[i.val]?.getD []) (word i) = word r

theorem transportProfile (rep : I → Wire) (word : I → Nat) (tag : Wire → I)
    (repEq : ∀ i, rep i = bits (word i)) (inj : Function.Injective rep)
    (hc4 : ∀i, (rep i).card = 4) (ht : ∀ w : Wire, w.card = 4 → rep (tag w) = w)
    (dis forb : MaskTable)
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
      exact invariantScore weights e _ (uniformWeight weights p (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp hp a ha)))
    constructor
    · intro h
      unfold bit at h ⊢
      rwa [(classifier (f j)).1,saved,← (classifier j).1]
    · intro h
      unfold bit at h ⊢
      rwa [(classifier (f j)).2,saved,← (classifier j).2]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem splitBy {dis forb : MaskTable}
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
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def weight1 : Array Nat := #[1,1,1,1,5,5,5,5,25,25,25]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def pPaths1 : Array (List (Ground × Ground)) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(1,0)],[(2,0)],[(3,0)],[],[],[],[],[],[],[(6,5)],[(1,0),(6,5)],[(2,0),(6,5)],[(3,0),(6,5)],[(6,4)],[(1,0),(6,4)],[(2,0),(6,4)],[(3,0),(6,4)],[],[],[],[],[],[],[],[(7,5)],[(1,0),(7,5)],[(2,0),(7,5)],[(3,0),(7,5)],[(7,4)],[(1,0),(7,4)],[(2,0),(7,4)],[(3,0),(7,4)],[],[(6,4),(7,5)],[(1,0),(6,4),(7,5)],[(2,0),(6,4),(7,5)],[(3,0),(6,4),(7,5)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(9,8)],[(1,0),(9,8)],[(2,0),(9,8)],[(3,0),(9,8)],[],[],[],[],[],[],[(6,5),(9,8)],[(1,0),(6,5),(9,8)],[(2,0),(6,5),(9,8)],[(3,0),(6,5),(9,8)],[(6,4),(9,8)],[(1,0),(6,4),(9,8)],[(2,0),(6,4),(9,8)],[(3,0),(6,4),(9,8)],[],[],[],[],[],[],[],[(7,5),(9,8)],[(1,0),(7,5),(9,8)],[(2,0),(7,5),(9,8)],[(3,0),(7,5),(9,8)],[(7,4),(9,8)],[(1,0),(7,4),(9,8)],[(2,0),(7,4),(9,8)],[(3,0),(7,4),(9,8)],[],[(6,4),(7,5),(9,8)],[(1,0),(6,4),(7,5),(9,8)],[(2,0),(6,4),(7,5),(9,8)],[(3,0),(6,4),(7,5),(9,8)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(10,8)],[(1,0),(10,8)],[(2,0),(10,8)],[(3,0),(10,8)],[],[],[],[],[],[],[(6,5),(10,8)],[(1,0),(6,5),(10,8)],[(2,0),(6,5),(10,8)],[(3,0),(6,5),(10,8)],[(6,4),(10,8)],[(1,0),(6,4),(10,8)],[(2,0),(6,4),(10,8)],[(3,0),(6,4),(10,8)],[],[],[],[],[],[],[],[(7,5),(10,8)],[(1,0),(7,5),(10,8)],[(2,0),(7,5),(10,8)],[(3,0),(7,5),(10,8)],[(7,4),(10,8)],[(1,0),(7,4),(10,8)],[(2,0),(7,4),(10,8)],[(3,0),(7,4),(10,8)],[],[(6,4),(7,5),(10,8)],[(1,0),(6,4),(7,5),(10,8)],[(2,0),(6,4),(7,5),(10,8)],[(3,0),(6,4),(7,5),(10,8)]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem classFacts1 : coordClassifier wr weight1 21 1946768 1973648 X1 Y1 := by unfold coordClassifier; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pathFacts1 : groundWitness word weight1 pPaths1 G1 86 := by unfold groundWitness bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pf1 : ∀i:I, bit G1 i → ∃ f : I → I, Law dis forb f ∧ f i = 86 ∧ WBox X1 Y1 f := transportProfile wr word tag (fun _=>rfl) geom_inj (fun i=>(geometry0 i).1) wr_tag dis forb geom_dis geom_forb classFacts1 pathFacts1
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def weight2 : Array Nat := #[1,5,5,5,25,25,125,125,625,3125,3125]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def pPaths2 : Array (List (Ground × Ground)) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(3,2)],[(3,1)],[],[],[],[],[],[],[],[],[],[],[],[(7,6)],[],[(3,2),(7,6)],[(3,1),(7,6)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(10,9)],[],[(3,2),(10,9)],[(3,1),(10,9)],[],[],[],[],[],[],[],[],[],[],[],[(7,6),(10,9)],[],[(3,2),(7,6),(10,9)],[(3,1),(7,6),(10,9)]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem classFacts2 : coordClassifier wr weight2 147 (fromWords [1239446488213168704,6937267461245288454,417826]) (fromWords [1234267845960139328,6918091977598845238,5120]) X2 Y2 := by unfold coordClassifier; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pathFacts2 : groundWitness word weight2 pPaths2 G2 148 := by unfold groundWitness bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pf2 : ∀i:I, bit G2 i → ∃ f : I → I, Law dis forb f ∧ f i = 148 ∧ WBox X2 Y2 f := transportProfile wr word tag (fun _=>rfl) geom_inj (fun i=>(geometry0 i).1) wr_tag dis forb geom_dis geom_forb classFacts2 pathFacts2
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def weight5 : Array Nat := #[1,1,1,1,5,5,5,5,25,25,25]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
def pPaths5 : Array (List (Ground × Ground)) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(2,1)],[(2,0)],[(3,1)],[(3,0)],[(2,0),(3,1)],[(5,4)],[(2,1),(5,4)],[(2,0),(5,4)],[(3,1),(5,4)],[(3,0),(5,4)],[(2,0),(3,1),(5,4)],[],[],[],[],[(6,4)],[(2,1),(6,4)],[(2,0),(6,4)],[(3,1),(6,4)],[(3,0),(6,4)],[(2,0),(3,1),(6,4)],[],[],[],[],[],[],[],[],[],[(7,4)],[(2,1),(7,4)],[(2,0),(7,4)],[(3,1),(7,4)],[(3,0),(7,4)],[(2,0),(3,1),(7,4)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(9,8)],[(2,1),(9,8)],[(2,0),(9,8)],[(3,1),(9,8)],[(3,0),(9,8)],[(2,0),(3,1),(9,8)],[(5,4),(9,8)],[(2,1),(5,4),(9,8)],[(2,0),(5,4),(9,8)],[(3,1),(5,4),(9,8)],[(3,0),(5,4),(9,8)],[(2,0),(3,1),(5,4),(9,8)],[],[],[],[],[(6,4),(9,8)],[(2,1),(6,4),(9,8)],[(2,0),(6,4),(9,8)],[(3,1),(6,4),(9,8)],[(3,0),(6,4),(9,8)],[(2,0),(3,1),(6,4),(9,8)],[],[],[],[],[],[],[],[],[],[(7,4),(9,8)],[(2,1),(7,4),(9,8)],[(2,0),(7,4),(9,8)],[(3,1),(7,4),(9,8)],[(3,0),(7,4),(9,8)],[(2,0),(3,1),(7,4),(9,8)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(10,8)],[(2,1),(10,8)],[(2,0),(10,8)],[(3,1),(10,8)],[(3,0),(10,8)],[(2,0),(3,1),(10,8)],[(5,4),(10,8)],[(2,1),(5,4),(10,8)],[(2,0),(5,4),(10,8)],[(3,1),(5,4),(10,8)],[(3,0),(5,4),(10,8)],[(2,0),(3,1),(5,4),(10,8)],[],[],[],[],[(6,4),(10,8)],[(2,1),(6,4),(10,8)],[(2,0),(6,4),(10,8)],[(3,1),(6,4),(10,8)],[(3,0),(6,4),(10,8)],[(2,0),(3,1),(6,4),(10,8)],[],[],[],[],[],[],[],[],[],[(7,4),(10,8)],[(2,1),(7,4),(10,8)],[(2,0),(7,4),(10,8)],[(3,1),(7,4),(10,8)],[(3,0),(7,4),(10,8)],[(2,0),(3,1),(7,4),(10,8)]]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem classFacts5 : coordClassifier wr weight5 21 1914000 1973648 X5 Y5 := by unfold coordClassifier; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pathFacts5 : groundWitness word weight5 pPaths5 G5 74 := by unfold groundWitness bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem pf5 : ∀i:I, bit G5 i → ∃ f : I → I, Law dis forb f ∧ f i = 74 ∧ WBox X5 Y5 f := transportProfile wr word tag (fun _=>rfl) geom_inj (fun i=>(geometry0 i).1) wr_tag dis forb geom_dis geom_forb classFacts5 pathFacts5
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem rowanchor : ∀ i:I, has forb i 69 = false → bit X1 i := by unfold bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem colanchor : ∀ i:I, has forb 0 i = false → bit Y1 i := by unfold bit; decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap7 : Cap dis forb X7 Y7 := leaf7
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap6 : Cap dis forb X6 Y6 := leaf6
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap5 : Cap dis forb X5 Y5 := splitBy true 74 G5 X5 Y5 X6 Y6 X7 Y7 pf5 incOk5 excOk5 cap6 cap7
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap4 : Cap dis forb X4 Y4 := leaf4
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap3 : Cap dis forb X3 Y3 := leaf3
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap2 : Cap dis forb X2 Y2 := splitBy true 148 G2 X2 Y2 X3 Y3 X4 Y4 pf2 incOk2 excOk2 cap3 cap4
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem cap1 : Cap dis forb X1 Y1 := splitBy false 86 G1 X1 Y1 X2 Y2 X5 Y5 pf1 incOk1 excOk1 cap2 cap5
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
