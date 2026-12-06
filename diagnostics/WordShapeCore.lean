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

def smallWord (t : Array Nat) (i : Nat) := t[i]?.getD 0
def pairWords (t : Array Nat) (u : Nat) :=
  (smallWord t (row u),smallWord t (col u))
def smallBits (n : Nat) : Finset (Fin 11) := Finset.univ.filter (fun z => n.testBit z.val)
def singletonTest (n : Nat) : Bool := n != 0 && (n &&& (n-1) == 0)
def crossTest (x y : Nat × Nat) := singletonTest (x.1 &&& y.2) || singletonTest (y.1 &&& x.2)
def validId (u : Nat) := decide (row u < 330 ∧ col u < 330)
def crossList : List (Nat × Nat) → Bool
  | [] => true
  | a::as => as.all (crossTest a) && crossList as
def cheapClass (t : Array Nat) (c : List Nat) := c.all validId && crossList (c.map (pairWords t))

theorem singleton_at (n : Nat) (hn : n < 2048) (h : singletonTest n = true) :
    (smallBits n).card = 1 := by
  have powers : ∀ k : Fin 2048, singletonTest k.val = true →
      ∃ z : Fin 11, k.val = 2^z.val := by decide
  obtain ⟨z,e⟩ := powers ⟨n,hn⟩ h
  have all_one : ∀ z : Fin 11, (smallBits (2^z.val)).card = 1 := by decide
  rw [e]
  exact all_one z

theorem crossClass_sound (t : Array Nat) (forb : MaskTable)
    (small : ∀ i : I, smallWord t i < 2048)
    (physical : ∀ i j : I, has forb i j =
      decide ((smallBits (smallWord t i) ∩ smallBits (smallWord t j)).card = 1))
    (c : List Nat) (h : cheapClass t c = true) : clique forb c = true := by
  have directed (i j : I) (hh : singletonTest (smallWord t i &&& smallWord t j) = true) :
      has forb i j = true := by
    have hl : smallWord t i &&& smallWord t j < 2048 :=
      lt_of_le_of_lt (Nat.and_le_left (n := smallWord t i) (m := smallWord t j)) (small i)
    have he : smallBits (smallWord t i &&& smallWord t j) =
        smallBits (smallWord t i) ∩ smallBits (smallWord t j) := by
      ext z
      simp [smallBits,Nat.testBit_and]
    have eq := singleton_at _ hl hh
    rw [he] at eq
    simp [physical,eq]
  have one {u v : Nat} (hu : validId u = true) (hv : validId v = true)
      (hh : crossTest (pairWords t u) (pairWords t v) = true) : conflict forb u v = true := by
    have h₁ : row u < 330 ∧ col u < 330 := of_decide_eq_true hu
    have h₂ : row v < 330 ∧ col v < 330 := of_decide_eq_true hv
    rcases Bool.or_eq_true_iff.mp hh with ha | hb
    · exact Bool.or_eq_true_iff.mpr (Or.inl (directed ⟨row u,h₁.1⟩ ⟨col v,h₂.2⟩ ha))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (directed ⟨row v,h₂.1⟩ ⟨col u,h₁.2⟩ hb))
  induction c with
  | nil => rfl
  | cons u us ih =>
    have h₁ := Bool.and_eq_true_iff.mp h
    have h₂ := Bool.and_eq_true_iff.mp (show validId u && us.all validId = true from h₁.1)
    have h₃ := Bool.and_eq_true_iff.mp
      (show ((us.map (pairWords t)).all (crossTest (pairWords t u)) &&
        crossList (us.map (pairWords t))) = true from h₁.2)
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, ih (Bool.and_eq_true_iff.mpr ⟨h₂.2,h₃.2⟩)⟩
    intro v hv
    exact one h₂.1 (List.all_eq_true.mp h₂.2 v hv)
      (List.all_eq_true.mp h₃.1 _ (List.mem_map_of_mem hv))

def slot (z : Nat) := z % 262144
def body (z : Nat) : Nat × Nat := (z / 262144 % 2048,z / 536870912)
def fits (t : Array Nat) (z : Nat) :=
  validId (slot z) && (body z == pairWords t (slot z))
def packedClass (t : Array Nat) (zs : List Nat) :=
  zs.all (fits t) && crossList (zs.map body)

theorem packed_sound (t : Array Nat) (zs : List Nat) (h : packedClass t zs = true) :
    cheapClass t (zs.map slot) = true := by
  obtain ⟨all,ok⟩ := Bool.and_eq_true_iff.mp h
  have he (z) (hz : z ∈ zs) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all z hz)
  have mp : (zs.map slot).map (pairWords t) = zs.map body := by
    rw [List.map_map]
    apply List.map_congr_left
    intro z hz
    exact (beq_iff_eq.mp (he z hz).2).symm
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro u hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact (he z hz).1
  · simpa only [mp] using ok

theorem packed_block (t : Array Nat) (forb : MaskTable) (codes : List (List Nat))
    (small : ∀ i : I, smallWord t i < 2048)
    (physical : ∀ i j : I, has forb i j =
      decide ((smallBits (smallWord t i) ∩ smallBits (smallWord t j)).card = 1))
    (ok : codes.all (packedClass t) = true) :
    (codes.map (List.map slot)).all (clique forb) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨zs,hz,rfl⟩ := List.mem_map.mp hc
  exact crossClass_sound t forb small physical _ (packed_sound t zs (List.all_eq_true.mp ok zs hz))

abbrev StripBank := Nat → Nat → List Nat

def entries (t : StripBank) (k b : Nat) : List Nat := t k b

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
abbrev WordTable := Nat → Nat → List Nat

def offsetsOf (t : WordTable) : StripBank := fun k b => (t k b).map (fun z => z % 8192)
def raiseSlot (b z : Nat) := (8192*b+z%8192) + 262144*(z/8192)
def wordSlots (t : WordTable) (k : Nat) :=
  (List.range 21).flatMap (fun b => (t k b).map (raiseSlot b))

theorem slot_bound {b : Nat} (hb : b < 21) (z : Nat) :
    slot (raiseSlot b z) = 8192*b+z%8192 := by
  have hz : z % 8192 < 8192 := Nat.mod_lt _ (by decide)
  unfold slot raiseSlot
  omega

theorem slot_projection (t : WordTable) (k : Nat) :
    (wordSlots t k).map slot = stripeClass (offsetsOf t) k := by
  have aux (bs : List Nat) (hb : ∀ b ∈ bs, b < 21) :
      (bs.flatMap (fun b => (t k b).map (raiseSlot b))).map slot =
      bs.flatMap (fun b => ((t k b).map (fun z => z % 8192)).map (fun u => 8192*b+u)) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons,List.map_append,List.map_map]
      apply congrArg₂ List.append
      · apply List.map_congr_left
        intro z _
        exact slot_bound (hb b (by simp)) z
      · exact ih (fun b he => hb b (List.mem_cons_of_mem _ he))
  exact aux (List.range 21) (fun _ hb => List.mem_range.mp hb)

def wordPiece (ws : Array Nat) (t : WordTable) (b : Nat) :=
  (List.range 15).all (fun j => packedClass ws (wordSlots t (15*b+j)))

theorem linkedPiece (ws : Array Nat) (forb : MaskTable) (t : WordTable) (b : Nat)
    (small : ∀ i : I, smallWord ws i < 2048)
    (physical : ∀ i j : I, has forb i j =
      decide ((smallBits (smallWord ws i) ∩ smallBits (smallWord ws j)).card = 1))
    (h : wordPiece ws t b = true) : classPiece forb (offsetsOf t) b = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hp := packed_sound ws _ (List.all_eq_true.mp h j hj)
  have hc := crossClass_sound ws forb small physical _ hp
  rw [slot_projection] at hc
  exact hc

end PEqualNP.Outside.L_clb_709_aux.Replay
