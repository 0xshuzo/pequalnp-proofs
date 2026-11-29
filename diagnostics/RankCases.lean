import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_119.ShortCut
def smear (s a : Nat) : Nat := a ^^^ (a >>> s)

def parity (a q : Nat) : Bool :=
  (smear 1 (smear 2 (smear 4 (smear 8 (a &&& q))))).testBit 0

theorem smear_xor (s a b : Nat) :
    smear s (a ^^^ b) = smear s a ^^^ smear s b := by
  simp only [smear, Nat.shiftRight_xor_distrib]
  ac_rfl

theorem parity_left (a b q : Nat) :
    parity (a ^^^ b) q = (parity a q ^^ parity b q) := by
  simp only [parity, Nat.and_xor_distrib_right, smear_xor, Nat.testBit_xor]

theorem parity_right (a b q : Nat) :
    parity q (a ^^^ b) = (parity q a ^^ parity q b) := by
  simp only [parity, Nat.and_xor_distrib_left, smear_xor, Nat.testBit_xor]

open PEqualNP.ProofComplexity
abbrev V := Fin 4 × Fin 3

def idx (v : V) : Nat := 3 * v.1.val + v.2.val
def assignment (a : Nat) (v : V) : Bool := a.testBit (idx v)
def formMask (S : Finset V) : Nat := S.fold (· ^^^ ·) 0 (fun v => 2 ^ idx v)

theorem idx_lt (v : V) : idx v < 12 := by
  have h₁ := v.1.isLt
  have h₂ := v.2.isLt
  unfold idx
  omega

theorem idx_inj : Function.Injective idx := by
  intro v w h
  have hv := v.2.isLt
  have hw := w.2.isLt
  unfold idx at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mask_insert (S : Finset V) {v : V} (h : v ∉ S) :
    formMask (insert v S) = 2 ^ idx v ^^^ formMask S := by
  simp [formMask, Finset.fold_insert h]

theorem mask_lt (S : Finset V) : formMask S < 4096 := by
  change formMask S < 2 ^ 12
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert v S h ih =>
    rw [mask_insert S h]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) (idx_lt v)) ih

theorem bit_mask (S : Finset V) (v : V) :
    (formMask S).testBit (idx v) = decide (v ∈ S) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask]
  | @insert w S h ih =>
    rw [mask_insert S h, Nat.testBit_xor, Nat.testBit_two_pow, ih]
    by_cases hw : v = w
    · subst w
      simp [h]
    · have hidx : idx w ≠ idx v := fun e => hw (idx_inj e.symm)
      simp [hidx, hw]

theorem mask_nz {S : Finset V} (h : S.Nonempty) : formMask S ≠ 0 := by
  obtain ⟨v,hv⟩ := h
  intro hz
  have h' := bit_mask S v
  simp [hz,hv] at h'

theorem parity_unit (a j : Nat) (hj : j < 12) : parity a (2 ^ j) = a.testBit j := by
  have hb : a &&& (2 ^ j) = if a.testBit j then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : j = i
    · subst i
      cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow]
    · cases ht : a.testBit j <;> simp [ht, Nat.testBit_two_pow, h]
  have hp : ∀ k : Fin 12, parity (2 ^ k.val) (2 ^ k.val) = true := by decide +kernel
  have hs := hp ⟨j,hj⟩
  unfold parity at hs ⊢
  rw [hb]
  cases ht : a.testBit j
  · simp [smear]
  · simpa only [ht, ite_true, Nat.and_self] using hs

theorem parity_form (a : Nat) (S : Finset V) :
    parity a (formMask S) = decide (Odd (S.filter (fun v => assignment a v = true)).card) := by
  induction S using Finset.induction_on with
  | empty => simp [formMask,parity,smear]
  | @insert v S h ih =>
    rw [mask_insert S h, parity_right, parity_unit _ _ (idx_lt v), ih]
    change (assignment a v ^^ _) = _
    cases hv : assignment a v with
    | false => simp [Finset.filter_insert,hv]
    | true =>
      have hv' : v ∉ S.filter (fun w => assignment a w = true) := by
        intro hh
        exact h (Finset.mem_filter.mp hh).1
      rw [Finset.filter_insert, if_pos hv, Finset.card_insert_of_notMem hv']
      cases hd : decide (Odd (S.filter (fun w => assignment a w = true)).card) with
      | false =>
        have ho : ¬ Odd (S.filter (fun w => assignment a w = true)).card := of_decide_eq_false hd
        have he : Odd ((S.filter (fun w => assignment a w = true)).card + 1) := by
          rw [Nat.odd_iff] at ho ⊢
          omega
        simp [he]
      | true =>
        have ho : Odd (S.filter (fun w => assignment a w = true)).card := of_decide_eq_true hd
        have he : ¬ Odd ((S.filter (fun w => assignment a w = true)).card + 1) := by
          rw [Nat.odd_iff] at ho ⊢
          omega
        simp [he]

theorem linEqSat_iff (a : Nat) (e : LinEq V) :
    LinEqSat (assignment a) e ↔ parity a (formMask e.1) = e.2 := by
  rw [parity_form]
  unfold LinEqSat
  cases he : e.2 <;> simp [he]
theorem flat_closed (D : LinClause V) (x y z : Nat)
    (hx : ¬ LinClauseSat (assignment x) D) (hy : ¬ LinClauseSat (assignment y) D)
    (hz : ¬ LinClauseSat (assignment z) D) :
    ¬ LinClauseSat (assignment (x ^^^ y ^^^ z)) D := by
  rintro ⟨e,he,sat⟩
  have no (a : Nat) (h : ¬ LinClauseSat (assignment a) D) :
      parity a (formMask e.1) ≠ e.2 := fun eq => h ⟨e,he,(linEqSat_iff _ _).2 eq⟩
  have nx := no x hx
  have ny := no y hy
  have nz := no z hz
  have val := (linEqSat_iff _ _).1 sat
  rw [parity_left,parity_left] at val
  cases heq : e.2 <;> cases h1 : parity x (formMask e.1) <;> cases h2 : parity y (formMask e.1) <;>
    cases h3 : parity z (formMask e.1) <;> simp_all

def rawForms : List (Nat × Bool) := [(7,false),(56,false),(448,false),(3584,false),(9,true),(65,true),(72,true),(513,true),(520,true),(576,true),(18,true),(130,true),(144,true),(1026,true),(1040,true),(1152,true),(36,true),(260,true),(288,true),(2052,true),(2080,true),(2304,true)]

def rawMask (x : Nat) := rawForms.foldr (fun (m,collide) acc =>
  let v := x &&& m
  (if (if collide then v == m else v == 0) then 1 else 0)+2*acc) 0
def localSeed (g x : Nat) := (rawMask x &&& g) == rawMask x
def pickSeeds : Nat → List Nat → List Nat
  | _,[] => []
  | f,x::xs => if f%2=1 then x::pickSeeds (f/2) xs else pickSeeds (f/2) xs
theorem picked {v f : Nat} {bs : List Nat} (h : v ∈ pickSeeds f bs) : v ∈ bs := by
  induction bs generalizing f with
  | nil => simp [pickSeeds] at h
  | cons b bs ih =>
    simp only [pickSeeds] at h
    split at h
    · rcases List.mem_cons.mp h with e|y
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons.mpr (Or.inr (ih y))
    · exact List.mem_cons.mpr (Or.inr (ih h))
def eval (p : Nat) : List Nat → Nat
  | [] => p
  | x::xs => eval p xs ^^^ p ^^^ x
def forced (c : Nat) := (List.range ((c / 16777216) % 4 + 1)).map
  (fun i => (c >>> (26+12*i)) % 4096)
def lhs (p : Nat) (bs : List Nat) (c : Nat) :=
  eval p (pickSeeds ((c/4096)%4096) bs ++ forced c)
def output (c : Nat) := c%4096
def record (g p : Nat) (bs cs : List Nat) : Bool :=
  localSeed g p && bs.all (localSeed g) && cs.all (fun c => lhs p bs c == output c)
theorem eval_false (D : LinClause V) (p : Nat) (hp : ¬ LinClauseSat (assignment p) D)
    (xs : List Nat) (hh : ∀ x ∈ xs, ¬ LinClauseSat (assignment x) D) :
    ¬ LinClauseSat (assignment (eval p xs)) D := by
  induction xs with
  | nil => exact hp
  | cons a as ih =>
    exact flat_closed D _ _ _ (ih (fun x hx => hh x (by simp [hx]))) hp
      (hh a (by simp))
theorem force_output (g p : Nat) (bs cs : List Nat) (c : Nat) (D : LinClause V)
    (valid : record g p bs cs = true) (mem : c ∈ cs)
    (owner : ∀ x, localSeed g x = true → ¬LinClauseSat (assignment x) D)
    (inputs : ∀ x ∈ forced c, ¬ LinClauseSat (assignment x) D) :
    ¬ LinClauseSat (assignment (output c)) D := by
  simp only [record,Bool.and_eq_true] at valid
  obtain ⟨⟨hp,hb⟩,hc⟩ := valid
  have eq : lhs p bs c = output c := beq_iff_eq.mp (List.all_eq_true.mp hc c mem)
  rw [←eq]
  apply eval_false D p (owner p hp)
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact owner x (List.all_eq_true.mp hb x (picked h))
  · exact inputs x h
theorem flat_normal (D : LinClause V)
    (pos : ∃ a, LinClauseSat a D) (neg : ∃ a, ¬ LinClauseSat a D) :
    ∃ v : Nat → Bool, (∀ x y, v (x ^^^ y)=Bool.xor (v x) (v y)) ∧ v 0=false ∧
    (∃ i<12, v (1 <<< i)=true) ∧
    ∀ x y, (¬ LinClauseSat (assignment x) D) → (¬ LinClauseSat (assignment y) D) → v x=v y := by
  obtain ⟨a,e,he,yes⟩ := pos
  obtain ⟨b,no⟩ := neg
  obtain ⟨k,hk⟩ : e.1.Nonempty := by
    by_contra void
    have q : e.1=∅ := Finset.not_nonempty_iff_eq_empty.mp void
    apply no
    exact ⟨e,he,by simpa [LinEqSat,q] using yes⟩
  let m := formMask e.1
  refine ⟨fun x => parity x m,fun x y => parity_left x y m,by simp [parity,smear],?_,?_⟩
  · refine ⟨idx k,idx_lt k,?_⟩
    have a : parity (1 <<< idx k) m = parity m (2 ^ idx k) := by
      simp [parity,Nat.shiftLeft_eq,Nat.and_comm]
    change parity (1 <<< idx k) m = true
    rw [a,parity_unit _ _ (idx_lt _)]
    simpa [m,bit_mask] using hk
  · intro x y hx hy
    have avoid (x : Nat) (h : ¬ LinClauseSat (assignment x) D) :
        parity x m ≠ e.2 := fun eq => h ⟨e,he,(linEqSat_iff x e).2 eq⟩
    have nx := avoid x hx
    have ny := avoid y hy
    cases eq : e.2 <;> cases h1 : parity x m <;> cases h2 : parity y m <;> simp_all


def directions (p : Nat) (supplies codes : List Nat) : Bool :=
  (List.range 12).all (fun i =>
    eval p (pickSeeds (codes.getD i 0) supplies) == (p ^^^ (1 <<< i)))
theorem spans_false (D : LinClause V) (p : Nat) (supplies codes : List Nat)
    (hp : ¬LinClauseSat (assignment p) D)
    (h : ∀ x ∈ supplies, ¬LinClauseSat (assignment x) D)
    (complete : directions p supplies codes = true) :
    ¬ ∃ a, LinClauseSat a D := by
  intro yes
  obtain ⟨v,add,_,⟨i,hi,unit⟩,same⟩ := flat_normal D yes ⟨assignment p,hp⟩
  have spec := List.all_eq_true.mp complete i (List.mem_range.mpr hi)
  have eq : eval p (pickSeeds (codes.getD i 0) supplies) = (p ^^^ (1 <<< i)) :=
    beq_iff_eq.mp spec
  have hn := eval_false D p hp (pickSeeds (codes.getD i 0) supplies) (fun x hx => h x (picked hx))
  rw [eq] at hn
  have e := same _ _ hp hn
  rw [add,unit] at e
  cases hval : v p <;> simp [hval] at e
def supply0 := ([546,1033,1036,1037,1057,1065,1289,2057,2058,2185,3081,1101] : List Nat)
set_option maxRecDepth 65536 in
theorem full0 : localSeed 20 532 = true ∧ (supply0.take 11).all (localSeed 20) = true ∧ directions 532 supply0 [12,396,10,48,421,34,2056,640,66,1297,1152,1026] = true := by decide +kernel
def supply1 := ([546,1033,1036,1037,1057,1065,1289,2057,2058,2185,3081,3145] : List Nat)
set_option maxRecDepth 65536 in
theorem full1 : localSeed 20 532 = true ∧ (supply1.take 11).all (localSeed 20) = true ∧ directions 532 supply1 [12,396,10,48,421,34,3072,640,66,1297,1152,1026] = true := by decide +kernel
def supply2 := ([1100,1101,1121,1129,1289,1353,2121,2122,2129,2185,3145,521] : List Nat)
set_option maxRecDepth 65536 in
theorem full2 : localSeed 112 1097 = true ∧ (supply2.take 11).all (localSeed 112) = true ∧ directions 1097 supply2 [3,195,2,12,332,8,48,624,32,3184,1088,1024] = true := by decide +kernel
def supply3 := ([1100,1101,1121,1129,1289,1353,2121,2122,2129,2185,3145,586] : List Nat)
set_option maxRecDepth 65536 in
theorem full3 : localSeed 112 1097 = true ∧ (supply3.take 11).all (localSeed 112) = true ∧ directions 1097 supply3 [3,195,2,12,332,8,48,624,32,3200,1088,1024] = true := by decide +kernel
def supply4 := ([1100,1101,1121,1129,1289,1353,2121,2122,2129,2185,3145,1545] : List Nat)
set_option maxRecDepth 65536 in
theorem full4 : localSeed 112 1097 = true ∧ (supply4.take 11).all (localSeed 112) = true ∧ directions 1097 supply4 [3,195,2,12,332,8,48,624,32,2096,1088,1024] = true := by decide +kernel
def supply5 := ([1100,1101,1121,1129,1289,1353,2121,2122,2129,2185,3145,1612] : List Nat)
set_option maxRecDepth 65536 in
theorem full5 : localSeed 112 1097 = true ∧ (supply5.take 11).all (localSeed 112) = true ∧ directions 1097 supply5 [3,195,2,12,332,8,48,624,32,2049,1088,1024] = true := by decide +kernel
def supply6 := ([74,75,76,81,89,97,137,201,265,1097,2121,590] : List Nat)
set_option maxRecDepth 65536 in
theorem full6 : localSeed 120 73 = true ∧ (supply6.take 11).all (localSeed 120) = true ∧ directions 73 supply6 [3,2,7,24,16,56,192,128,448,2054,512,1024] = true := by decide +kernel
def supply7 := ([74,75,76,81,89,97,137,201,265,1097,2121,597] : List Nat)
set_option maxRecDepth 65536 in
theorem full7 : localSeed 120 73 = true ∧ (supply7.take 11).all (localSeed 120) = true ∧ directions 73 supply7 [3,2,7,24,16,56,192,128,448,2063,512,1024] = true := by decide +kernel
def supply8 := ([784,786,1120,1288,1289,2128,77,96,105,136,160,329] : List Nat)
set_option maxRecDepth 65536 in
theorem full8 : localSeed 1041 672 = true ∧ (supply8.take 6).all (localSeed 1041) = true ∧ directions 672 supply8 [24,3,1752,408,1301,1944,2196,3092,3736,1024,132,557] = true := by decide +kernel
def supply9 := ([784,786,1120,1288,1289,2128,77,96,105,136,329,608] : List Nat)
set_option maxRecDepth 65536 in
theorem full9 : localSeed 1041 672 = true ∧ (supply9.take 6).all (localSeed 1041) = true ∧ directions 672 supply9 [24,3,2648,408,2453,2840,1172,3220,3608,2176,132,557] = true := by decide +kernel
def supply10 := ([784,786,1120,1288,1289,2128,80,86,96,114,160,338] : List Nat)
set_option maxRecDepth 65536 in
theorem full10 : localSeed 1041 672 = true ∧ (supply10.take 6).all (localSeed 1041) = true ∧ directions 672 supply10 [24,3,195,1550,771,579,3074,2306,2115,1024,260,96] = true := by decide +kernel
def supply11 := ([784,786,1120,1121,1288,2128,77,96,136,338,608,2137] : List Nat)
set_option maxRecDepth 65536 in
theorem full11 : localSeed 1057 672 = true ∧ (supply11.take 6).all (localSeed 1057) = true ∧ directions 672 supply11 [12,3,1356,2092,3129,3500,1666,642,790,1152,132,309] = true := by decide +kernel
def supply12 := ([784,786,1120,1121,1288,2128,85,96,113,136,225,608] : List Nat)
set_option maxRecDepth 65536 in
theorem full12 : localSeed 1057 672 = true ∧ (supply12.take 6).all (localSeed 1057) = true ∧ directions 672 supply12 [12,3,601,2457,396,793,3212,1164,1560,2176,132,565] = true := by decide +kernel
def supply13 := ([784,786,1120,1121,1288,2128,528,534,544,609,625,2641] : List Nat)
set_option maxRecDepth 65536 in
theorem full13 : localSeed 1057 672 = true ∧ (supply13.take 6).all (localSeed 1057) = true ∧ directions 672 supply13 [12,3,195,1049,1536,1856,780,256,65,2092,2596,2880] = true := by decide +kernel
def supply14 := ([784,786,1120,1121,1288,2128,544,597,609,625,1032,2641] : List Nat)
set_option maxRecDepth 65536 in
theorem full14 : localSeed 1057 672 = true ∧ (supply14.take 6).all (localSeed 1057) = true ∧ directions 672 supply14 [12,3,1489,537,768,1873,332,64,1040,2092,2340,3409] = true := by decide +kernel
def supply15 := ([770,786,1089,1092,1093,1121,1281,1345,2113,2114,3137,282] : List Nat)
set_option maxRecDepth 65536 in
theorem full15 : localSeed 1058 644 = true ∧ (supply15.take 11).all (localSeed 1058) = true ∧ directions 644 supply15 [24,792,20,3651,3,36,192,905,132,1601,1280,1028] = true := by decide +kernel
def supply16 := ([770,786,1089,1092,1093,1121,1281,1345,2113,2114,3137,1101] : List Nat)
set_option maxRecDepth 65536 in
theorem full16 : localSeed 1058 644 = true ∧ (supply16.take 11).all (localSeed 1058) = true ∧ directions 644 supply16 [24,792,20,2064,3,36,192,905,132,1601,1280,1028] = true := by decide +kernel
def supply17 := ([770,786,1089,1092,1093,1121,1281,1345,2113,2114,3137,2074] : List Nat)
set_option maxRecDepth 65536 in
theorem full17 : localSeed 1058 644 = true ∧ (supply17.take 11).all (localSeed 1058) = true ∧ directions 644 supply17 [24,792,20,2755,3,36,192,905,132,1601,1280,1028] = true := by decide +kernel
def supply18 := ([770,786,1089,1092,1093,1121,1281,1345,2113,2114,3137,2137] : List Nat)
set_option maxRecDepth 65536 in
theorem full18 : localSeed 1058 644 = true ∧ (supply18.take 11).all (localSeed 1058) = true ∧ directions 644 supply18 [24,792,20,2307,3,36,192,905,132,1601,1280,1028] = true := by decide +kernel
def supply19 := ([784,786,1120,1121,1288,2128,80,86,96,114,160,338] : List Nat)
set_option maxRecDepth 65536 in
theorem full19 : localSeed 1073 672 = true ∧ (supply19.take 6).all (localSeed 1073) = true ∧ directions 672 supply19 [12,3,195,1558,771,579,3074,2306,2115,1024,260,96] = true := by decide +kernel
def supply20 := ([532,534,546,562,786,1036,1057,1100,2058,2066,2578,914] : List Nat)
set_option maxRecDepth 65536 in
theorem full20 : localSeed 1124 530 = true ∧ (supply20.take 11).all (localSeed 1124) = true ∧ directions 530 supply20 [870,3,2,780,12,8,160,2064,16,1536,1313,1024] = true := by decide +kernel
def supply21 := ([594,596,608,624,672,736,784,1120,1288,1632,2128,275] : List Nat)
set_option maxRecDepth 65536 in
theorem full21 : localSeed 1537 592 = true ∧ (supply21.take 11).all (localSeed 1537) = true ∧ directions 592 supply21 [2753,1,2,456,12,8,48,36,112,640,516,1664] = true := by decide +kernel
def supply22 := ([594,596,608,624,672,736,784,1120,1288,1632,2128,611] : List Nat)
set_option maxRecDepth 65536 in
theorem full22 : localSeed 1537 592 = true ∧ (supply22.take 11).all (localSeed 1537) = true ∧ directions 592 supply22 [2053,1,2,456,12,8,48,36,112,640,516,1664] = true := by decide +kernel
def supply23 := ([594,596,608,624,672,736,784,1120,1288,1632,2128,625] : List Nat)
set_option maxRecDepth 65536 in
theorem full23 : localSeed 1537 592 = true ∧ (supply23.take 11).all (localSeed 1537) = true ∧ directions 592 supply23 [2056,1,2,456,12,8,48,36,112,640,516,1664] = true := by decide +kernel
def supply24 := ([594,595,596,609,625,673,737,785,1121,1633,2129,588] : List Nat)
set_option maxRecDepth 65536 in
theorem full24 : localSeed 1696 593 = true ∧ (supply24.take 11).all (localSeed 1696) = true ∧ directions 593 supply24 [3,2,7,2076,24,16,96,72,224,768,520,1792] = true := by decide +kernel
def supply25 := ([594,595,596,609,625,673,737,785,1121,1633,2129,600] : List Nat)
set_option maxRecDepth 65536 in
theorem full25 : localSeed 1696 593 = true ∧ (supply25.take 11).all (localSeed 1696) = true ∧ directions 593 supply25 [3,2,7,2051,24,16,96,72,224,768,520,1792] = true := by decide +kernel
def supply26 := ([594,595,596,609,625,673,737,785,1121,1633,2129,604] : List Nat)
set_option maxRecDepth 65536 in
theorem full26 : localSeed 1696 593 = true ∧ (supply26.take 11).all (localSeed 1696) = true ∧ directions 593 supply26 [3,2,7,2052,24,16,96,72,224,768,520,1792] = true := by decide +kernel
def supply27 := ([578,579,580,593,609,641,705,769,1089,1601,2113,282] : List Nat)
set_option maxRecDepth 65536 in
theorem full27 : localSeed 1698 577 = true ∧ (supply27.take 11).all (localSeed 1698) = true ∧ directions 577 supply27 [3,2,7,2953,8,16,96,64,224,768,512,1792] = true := by decide +kernel
def supply28 := ([578,579,580,593,609,641,705,769,1089,1601,2113,590] : List Nat)
set_option maxRecDepth 65536 in
theorem full28 : localSeed 1698 577 = true ∧ (supply28.take 11).all (localSeed 1698) = true ∧ directions 577 supply28 [3,2,7,2054,8,16,96,64,224,768,512,1792] = true := by decide +kernel
def supply29 := ([578,579,580,593,609,641,705,769,1089,1601,2113,604] : List Nat)
set_option maxRecDepth 65536 in
theorem full29 : localSeed 1698 577 = true ∧ (supply29.take 11).all (localSeed 1698) = true ∧ directions 577 supply29 [3,2,7,2060,8,16,96,64,224,768,512,1792] = true := by decide +kernel
def supply30 := ([674,784,1120,1121,1288,2128,80,85,264,281,337,776] : List Nat)
set_option maxRecDepth 65536 in
theorem full30 : localSeed 3121 672 = true ∧ (supply30.take 6).all (localSeed 3121) = true ∧ directions 672 supply30 [12,1,204,2830,780,600,3342,1306,1100,2304,272,96] = true := by decide +kernel
def supply31 := ([676,784,786,1120,1288,1289,2128,80,114,272,338,1296] : List Nat)
set_option maxRecDepth 65536 in
theorem full31 : localSeed 66577 672 = true ∧ (supply31.take 7).all (localSeed 66577) = true ∧ directions 672 supply31 [48,6,1,798,2830,390,1542,3596,1158,514,2560,192] = true := by decide +kernel
def supply32 := ([676,784,786,1120,1288,1289,2128,80,154,210,272,1104] : List Nat)
set_option maxRecDepth 65536 in
theorem full32 : localSeed 66577 672 = true ∧ (supply32.take 7).all (localSeed 66577) = true ∧ directions 672 supply32 [48,6,1,3340,412,2452,3596,646,2700,1026,2176,192] = true := by decide +kernel
def supply33 := ([676,784,786,1120,1288,1289,2128,80,282,338,592,1104] : List Nat)
set_option maxRecDepth 65536 in
theorem full33 : localSeed 66577 672 = true ∧ (supply33.take 7).all (localSeed 66577) = true ∧ directions 672 supply33 [48,6,1,1412,2454,414,1668,2700,646,1152,2176,192] = true := by decide +kernel
def supply34 := ([676,784,786,1120,1121,1288,2128,113,136,210,592,1160] : List Nat)
set_option maxRecDepth 65536 in
theorem full34 : localSeed 66593 672 = true ∧ (supply34.take 7).all (localSeed 66593) = true ∧ directions 672 supply34 [24,6,1,1432,2448,434,3854,812,2828,1322,2304,362] = true := by decide +kernel
def supply35 := ([676,784,786,1120,1121,1288,2128,113,136,225,264,608] : List Nat)
set_option maxRecDepth 65536 in
theorem full35 : localSeed 66593 672 = true ∧ (supply35.take 7).all (localSeed 66593) = true ∧ directions 672 supply35 [24,6,1,3226,1200,434,3632,1584,816,3112,1056,362] = true := by decide +kernel
def supply36 := ([676,784,786,1120,1121,1288,2128,113,136,228,264,608] : List Nat)
set_option maxRecDepth 65536 in
theorem full36 : localSeed 66593 672 = true ∧ (supply36.take 7).all (localSeed 66593) = true ∧ directions 672 supply36 [24,6,1,3226,1200,434,3625,1577,809,3112,1056,362] = true := by decide +kernel
def supply37 := ([676,784,786,1120,1121,1288,2128,113,136,337,592,1160] : List Nat)
set_option maxRecDepth 65536 in
theorem full37 : localSeed 66593 672 = true ∧ (supply37.take 7).all (localSeed 66593) = true ∧ directions 672 supply37 [24,6,1,1432,2448,434,1840,2834,818,1322,2304,362] = true := by decide +kernel
def supply38 := ([676,784,786,1120,1121,1288,2128,128,164,228,256,1280] : List Nat)
set_option maxRecDepth 65536 in
theorem full38 : localSeed 66593 672 = true ∧ (supply38.take 7).all (localSeed 66593) = true ∧ directions 672 supply38 [24,6,1,2080,1283,385,768,3593,2697,257,3072,2250] = true := by decide +kernel
def supply39 := ([676,784,786,1120,1121,1288,2128,136,228,264,776,1129] : List Nat)
set_option maxRecDepth 65536 in
theorem full39 : localSeed 66593 672 = true ∧ (supply39.take 7).all (localSeed 66593) = true ∧ directions 672 supply39 [24,6,1,2064,3090,3728,1793,809,425,1536,544,234] = true := by decide +kernel
def supply40 := ([676,784,786,1120,1121,1288,2128,593,625,1032,2056,2641] : List Nat)
set_option maxRecDepth 65536 in
theorem full40 : localSeed 66593 672 = true ∧ (supply40.take 7).all (localSeed 66593) = true ∧ directions 672 supply40 [24,6,1,306,1992,384,698,1130,544,2136,3712,2176] = true := by decide +kernel
def supply41 := ([676,784,786,1120,1121,1288,2128,1032,1042,1050,1554,2056] : List Nat)
set_option maxRecDepth 65536 in
theorem full41 : localSeed 66593 672 = true ∧ (supply41.take 7).all (localSeed 66593) = true ∧ directions 672 supply41 [24,6,1,768,646,2638,2502,2154,160,1280,1188,3108] = true := by decide +kernel
def supply42 := ([676,784,786,1120,1121,1288,2128,1032,1060,1068,1572,2056] : List Nat)
set_option maxRecDepth 65536 in
theorem full42 : localSeed 66593 672 = true ∧ (supply42.take 7).all (localSeed 66593) = true ∧ directions 672 supply42 [24,6,1,768,2633,641,265,2154,160,1280,3179,1259] = true := by decide +kernel
def supply43 := ([676,784,786,1120,1121,1288,2128,1093,1106,1280,1362,3154] : List Nat)
set_option maxRecDepth 65536 in
theorem full43 : localSeed 66593 672 = true ∧ (supply43.take 7).all (localSeed 66593) = true ∧ directions 672 supply43 [24,6,1,544,415,145,1945,1036,1280,3035,2118,2304] = true := by decide +kernel
def supply44 := ([676,784,786,1120,1121,1288,2128,1104,1298,1362,2176,3152] : List Nat)
set_option maxRecDepth 65536 in
theorem full44 : localSeed 66593 672 = true ∧ (supply44.take 7).all (localSeed 66593) = true ∧ directions 672 supply44 [24,6,1,1130,1356,1476,768,524,646,2372,2112,2176] = true := by decide +kernel
def supply45 := ([676,784,786,1120,1121,1288,2128,1106,1298,1362,2176,3154] : List Nat)
set_option maxRecDepth 65536 in
theorem full45 : localSeed 66593 672 = true ∧ (supply45.take 7).all (localSeed 66593) = true ∧ directions 672 supply45 [24,6,1,1130,1356,1474,768,524,640,2370,2118,2176] = true := by decide +kernel
def supply46 := ([676,770,786,1089,1092,1093,1281,1345,2113,2114,3137,172] : List Nat)
set_option maxRecDepth 65536 in
theorem full46 : localSeed 66594 644 = true ∧ (supply46.take 11).all (localSeed 66594) = true ∧ directions 644 supply46 [48,816,40,3651,6,1,192,914,136,1602,1280,1032] = true := by decide +kernel
def supply47 := ([676,770,786,1089,1092,1093,1281,1345,2113,2114,3137,1068] : List Nat)
set_option maxRecDepth 65536 in
theorem full47 : localSeed 66594 644 = true ∧ (supply47.take 11).all (localSeed 66594) = true ∧ directions 644 supply47 [48,816,40,2257,6,1,192,914,136,1602,1280,1032] = true := by decide +kernel
def supply48 := ([676,770,786,1089,1092,1093,1281,1345,2113,2114,3137,1101] : List Nat)
set_option maxRecDepth 65536 in
theorem full48 : localSeed 66594 644 = true ∧ (supply48.take 11).all (localSeed 66594) = true ∧ directions 644 supply48 [48,816,40,2080,6,1,192,914,136,1602,1280,1032] = true := by decide +kernel
def supply49 := ([676,770,786,1089,1092,1093,1281,1345,2113,2114,3137,1129] : List Nat)
set_option maxRecDepth 65536 in
theorem full49 : localSeed 66594 644 = true ∧ (supply49.take 11).all (localSeed 66594) = true ∧ directions 644 supply49 [48,816,40,2057,6,1,192,914,136,1602,1280,1032] = true := by decide +kernel
def supply50 := ([676,784,786,1120,1121,1288,2128,80,114,272,338,1296] : List Nat)
set_option maxRecDepth 65536 in
theorem full50 : localSeed 66609 672 = true ∧ (supply50.take 7).all (localSeed 66609) = true ∧ directions 672 supply50 [24,6,1,814,2830,390,1542,3596,1158,514,2560,192] = true := by decide +kernel
def supply51 := ([673,676,784,786,1120,1288,2128,128,136,256,274,338] : List Nat)
set_option maxRecDepth 65536 in
theorem full51 : localSeed 66721 672 = true ∧ (supply51.take 7).all (localSeed 66721) = true ∧ directions 672 supply51 [1,12,2,384,1548,1160,3072,3000,2360,1032,928,372] = true := by decide +kernel
def supply52 := ([673,676,784,786,1120,1288,2128,128,136,256,274,339] : List Nat)
set_option maxRecDepth 65536 in
theorem full52 : localSeed 66721 672 = true ∧ (supply52.take 7).all (localSeed 66721) = true ∧ directions 672 supply52 [1,12,2,384,1548,1160,3073,3001,2361,1032,928,372] = true := by decide +kernel
def supply53 := ([594,596,608,624,672,736,784,1120,1288,1632,2128,165] : List Nat)
set_option maxRecDepth 65536 in
theorem full53 : localSeed 67073 592 = true ∧ (supply53.take 11).all (localSeed 67073) = true ∧ directions 592 supply53 [2706,1,2,456,12,8,48,36,112,640,516,1664] = true := by decide +kernel
def supply54 := ([594,596,608,624,672,736,784,1120,1288,1632,2128,625] : List Nat)
set_option maxRecDepth 65536 in
theorem full54 : localSeed 67073 592 = true ∧ (supply54.take 11).all (localSeed 67073) = true ∧ directions 592 supply54 [2056,1,2,456,12,8,48,36,112,640,516,1664] = true := by decide +kernel
def supply55 := ([594,596,608,624,672,736,784,1120,1288,1632,2128,741] : List Nat)
set_option maxRecDepth 65536 in
theorem full55 : localSeed 67073 592 = true ∧ (supply55.take 11).all (localSeed 67073) = true ∧ directions 592 supply55 [2082,1,2,456,12,8,48,36,112,640,516,1664] = true := by decide +kernel
def supply56 := ([594,595,596,609,625,673,737,785,1121,1633,2129,172] : List Nat)
set_option maxRecDepth 65536 in
theorem full56 : localSeed 67232 593 = true ∧ (supply56.take 11).all (localSeed 67232) = true ∧ directions 593 supply56 [3,2,7,2852,24,16,96,72,224,768,520,1792] = true := by decide +kernel
def supply57 := ([594,595,596,609,625,673,737,785,1121,1633,2129,684] : List Nat)
set_option maxRecDepth 65536 in
theorem full57 : localSeed 67232 593 = true ∧ (supply57.take 11).all (localSeed 67232) = true ∧ directions 593 supply57 [3,2,7,2084,24,16,96,72,224,768,520,1792] = true := by decide +kernel
def supply58 := ([578,579,580,593,609,641,705,769,1089,1601,2113,172] : List Nat)
set_option maxRecDepth 65536 in
theorem full58 : localSeed 67234 577 = true ∧ (supply58.take 11).all (localSeed 67234) = true ∧ directions 577 supply58 [3,2,7,2868,8,16,96,64,224,768,512,1792] = true := by decide +kernel
def supply59 := ([578,579,580,593,609,641,705,769,1089,1601,2113,590] : List Nat)
set_option maxRecDepth 65536 in
theorem full59 : localSeed 67234 577 = true ∧ (supply59.take 11).all (localSeed 67234) = true ∧ directions 577 supply59 [3,2,7,2054,8,16,96,64,224,768,512,1792] = true := by decide +kernel
def supply60 := ([674,676,784,1120,1121,1288,2128,80,170,226,272,1184] : List Nat)
set_option maxRecDepth 65536 in
theorem full60 : localSeed 67633 672 = true ∧ (supply60.take 7).all (localSeed 67633) = true ∧ directions 672 supply60 [24,1,2,1285,3361,429,1541,3597,645,1028,3076,192] = true := by decide +kernel
def supply61 := ([676,678,1100,1124,1132,2122,2186,2250,74,124,167,458] : List Nat)
set_option maxRecDepth 65536 in
theorem full61 : localSeed 67648 674 = true ∧ (supply61.take 8).all (localSeed 67648) = true ∧ directions 674 supply61 [1390,3,2,24,789,20,192,160,2464,364,261,288] = true := by decide +kernel
def supply62 := ([674,676,784,1096,1120,1128,1288,1352,2120,2128,3144,75] : List Nat)
set_option maxRecDepth 65536 in
theorem full62 : localSeed 67649 672 = true ∧ (supply62.take 11).all (localSeed 67649) = true ∧ directions 672 supply62 [3337,1,2,48,816,40,192,916,136,1604,1280,1032] = true := by decide +kernel
def supply63 := ([674,676,784,1096,1120,1128,1288,1352,2120,2128,3144,163] : List Nat)
set_option maxRecDepth 65536 in
theorem full63 : localSeed 67649 672 = true ∧ (supply63.take 11).all (localSeed 67649) = true ∧ directions 672 supply63 [3653,1,2,48,816,40,192,916,136,1604,1280,1032] = true := by decide +kernel
def supply64 := ([674,676,784,1096,1120,1128,1288,1352,2120,2128,3144,1061] : List Nat)
set_option maxRecDepth 65536 in
theorem full64 : localSeed 67649 672 = true ∧ (supply64.take 11).all (localSeed 67649) = true ∧ directions 672 supply64 [2258,1,2,48,816,40,192,916,136,1604,1280,1032] = true := by decide +kernel
def supply65 := ([674,676,784,1096,1120,1128,1288,1352,2120,2128,3144,1101] : List Nat)
set_option maxRecDepth 65536 in
theorem full65 : localSeed 67649 672 = true ∧ (supply65.take 11).all (localSeed 67649) = true ∧ directions 672 supply65 [2058,1,2,48,816,40,192,916,136,1604,1280,1032] = true := by decide +kernel
def supply66 := ([644,646,674,770,898,1092,1100,1281,2114,2178,2690,658] : List Nat)
set_option maxRecDepth 65536 in
theorem full66 : localSeed 67666 642 = true ∧ (supply66.take 11).all (localSeed 67666) = true ∧ directions 642 supply66 [938,3,2,96,2048,4,792,24,16,1536,1313,1024] = true := by decide +kernel
def supply67 := ([673,674,676,784,1120,1288,2128,8,32,138,170,1032] : List Nat)
set_option maxRecDepth 65536 in
theorem full67 : localSeed 67713 672 = true ∧ (supply67.take 7).all (localSeed 67713) = true ∧ directions 672 supply67 [1,2,4,1920,3242,1536,2448,642,2080,898,2176,634] = true := by decide +kernel
def supply68 := ([673,674,676,784,1120,1288,2128,8,32,162,170,288] : List Nat)
set_option maxRecDepth 65536 in
theorem full68 : localSeed 67713 672 = true ∧ (supply68.take 7).all (localSeed 67713) = true ∧ directions 672 supply68 [1,2,4,1536,3466,1920,2224,770,2304,514,2464,1018] = true := by decide +kernel
def supply69 := ([673,674,676,784,1120,1288,2128,8,32,162,170,2064] : List Nat)
set_option maxRecDepth 65536 in
theorem full69 : localSeed 67713 672 = true ∧ (supply69.take 7).all (localSeed 67713) = true ∧ directions 672 supply69 [1,2,4,1536,3450,1920,2112,770,2544,514,2384,1018] = true := by decide +kernel
def supply70 := ([673,674,676,784,1120,1288,2128,8,138,170,528,592] : List Nat)
set_option maxRecDepth 65536 in
theorem full70 : localSeed 67713 672 = true ∧ (supply70.take 7).all (localSeed 67713) = true ∧ directions 672 supply70 [1,2,4,2872,1666,768,3072,386,1032,2362,1192,378] = true := by decide +kernel
def supply71 := ([673,674,676,784,1120,1288,2128,8,138,170,1032,2064] : List Nat)
set_option maxRecDepth 65536 in
theorem full71 : localSeed 67713 672 = true ∧ (supply71.take 7).all (localSeed 67713) = true ∧ directions 672 supply71 [1,2,4,3920,1706,768,2112,386,1056,3410,1152,378] = true := by decide +kernel
def supply72 := ([673,674,676,784,1120,1288,2128,32,96,162,170,288] : List Nat)
set_option maxRecDepth 65536 in
theorem full72 : localSeed 67713 672 = true ∧ (supply72.take 7).all (localSeed 67713) = true ∧ directions 672 supply72 [1,2,4,1536,1338,3888,384,642,2176,514,272,2890] = true := by decide +kernel
def supply73 := ([673,674,676,784,1120,1288,2128,80,96,162,170,226] : List Nat)
set_option maxRecDepth 65536 in
theorem full73 : localSeed 67713 672 = true ∧ (supply73.take 7).all (localSeed 67713) = true ∧ directions 672 supply73 [1,2,4,1536,1338,1210,2560,2306,2186,514,272,192] = true := by decide +kernel
def supply74 := ([673,674,676,784,1120,1288,2128,80,96,228,690,2194] : List Nat)
set_option maxRecDepth 65536 in
theorem full74 : localSeed 67713 672 = true ∧ (supply74.take 7).all (localSeed 67713) = true ∧ directions 672 supply74 [1,2,4,3192,1026,1410,2886,772,652,2370,272,192] = true := by decide +kernel
def supply75 := ([673,674,676,784,1120,1288,2128,80,96,593,625,737] : List Nat)
set_option maxRecDepth 65536 in
theorem full75 : localSeed 67713 672 = true ∧ (supply75.take 7).all (localSeed 67713) = true ∧ directions 672 supply75 [1,2,4,1081,1920,1536,2049,2944,2568,641,272,192] = true := by decide +kernel
def supply76 := ([673,674,676,784,1120,1288,2128,80,96,649,681,905] : List Nat)
set_option maxRecDepth 65536 in
theorem full76 : localSeed 67713 672 = true ∧ (supply76.take 7).all (localSeed 67713) = true ∧ directions 672 supply76 [1,2,4,1025,1920,1536,2097,2952,2560,697,272,192] = true := by decide +kernel
def supply77 := ([673,674,676,784,1120,1288,2128,80,116,164,228,264] : List Nat)
set_option maxRecDepth 65536 in
theorem full77 : localSeed 67713 672 = true ∧ (supply77.take 7).all (localSeed 67713) = true ∧ directions 672 supply77 [1,2,4,824,2356,388,1536,3124,1164,516,2080,192] = true := by decide +kernel
def supply78 := ([673,674,676,784,1120,1288,2128,80,228,690,1104,2194] : List Nat)
set_option maxRecDepth 65536 in
theorem full78 : localSeed 67713 672 = true ∧ (supply78.take 7).all (localSeed 67713) = true ∧ directions 672 supply78 [1,2,4,2680,514,1554,3542,1428,396,3282,1152,192] = true := by decide +kernel
def supply79 := ([673,674,676,784,1120,1288,2128,80,264,593,625,737] : List Nat)
set_option maxRecDepth 65536 in
theorem full79 : localSeed 67713 672 = true ∧ (supply79.take 7).all (localSeed 67713) = true ∧ directions 672 supply79 [1,2,4,1081,1968,1536,2049,2992,2568,641,288,192] = true := by decide +kernel
def supply80 := ([673,674,676,784,1120,1288,2128,80,264,609,625,737] : List Nat)
set_option maxRecDepth 65536 in
theorem full80 : localSeed 67713 672 = true ∧ (supply80.take 7).all (localSeed 67713) = true ∧ directions 672 supply80 [1,2,4,1081,1536,1968,2049,2560,3000,817,288,192] = true := by decide +kernel
def supply81 := ([673,674,676,784,1120,1288,2128,96,116,164,228,2144] : List Nat)
set_option maxRecDepth 65536 in
theorem full81 : localSeed 67713 672 = true ∧ (supply81.take 7).all (localSeed 67713) = true ∧ directions 672 supply81 [1,2,4,824,388,2500,1536,1156,3276,516,144,2176] = true := by decide +kernel
def supply82 := ([673,674,676,784,1120,1288,2128,96,170,932,1316,2144] : List Nat)
set_option maxRecDepth 65536 in
theorem full82 : localSeed 67713 672 = true ∧ (supply82.take 7).all (localSeed 67713) = true ∧ directions 672 supply82 [1,2,4,3550,442,2554,1552,2636,516,3292,144,2176] = true := by decide +kernel
def supply83 := ([673,674,676,784,1120,1288,2128,96,609,625,737,2144] : List Nat)
set_option maxRecDepth 65536 in
theorem full83 : localSeed 67713 672 = true ∧ (supply83.take 7).all (localSeed 67713) = true ∧ directions 672 supply83 [1,2,4,569,768,2880,1025,1280,3400,385,144,2176] = true := by decide +kernel
def supply84 := ([673,674,676,784,1120,1288,2128,96,681,777,905,2144] : List Nat)
set_option maxRecDepth 65536 in
theorem full84 : localSeed 67713 672 = true ∧ (supply84.take 7).all (localSeed 67713) = true ∧ directions 672 supply84 [1,2,4,257,776,2888,1073,1536,3656,689,144,2176] = true := by decide +kernel
def supply85 := ([673,674,676,784,1120,1288,2128,512,2048,2112,2178,2690] : List Nat)
set_option maxRecDepth 65536 in
theorem full85 : localSeed 67729 672 = true ∧ (supply85.take 7).all (localSeed 67729) = true ∧ directions 672 supply85 [1,2,4,1146,576,1410,768,1282,712,3072,2578,3456] = true := by decide +kernel
def supply86 := ([673,674,676,784,1120,1288,2128,512,2048,2112,2178,2691] : List Nat)
set_option maxRecDepth 65536 in
theorem full86 : localSeed 67729 672 = true ∧ (supply86.take 7).all (localSeed 67729) = true ∧ directions 672 supply86 [1,2,4,1146,576,1410,768,1282,712,3073,2579,3457] = true := by decide +kernel
def supply87 := ([673,674,676,784,1120,1288,2128,528,548,564,1572,2064] : List Nat)
set_option maxRecDepth 65536 in
theorem full87 : localSeed 67729 672 = true ∧ (supply87.take 7).all (localSeed 67729) = true ∧ directions 672 supply87 [1,2,4,2684,768,644,2112,260,136,3156,1280,1236] = true := by decide +kernel
def supply88 := ([650,652,672,680,776,784,904,1120,1288,1800,2128,163] : List Nat)
set_option maxRecDepth 65536 in
theorem full88 : localSeed 67841 648 = true ∧ (supply88.take 11).all (localSeed 67841) = true ∧ directions 648 supply88 [2821,1,2,12,60,8,452,80,64,768,528,1700] = true := by decide +kernel
def supply89 := ([650,652,672,680,776,784,904,1120,1288,1800,2128,651] : List Nat)
set_option maxRecDepth 65536 in
theorem full89 : localSeed 67841 648 = true ∧ (supply89.take 11).all (localSeed 67841) = true ∧ directions 648 supply89 [2049,1,2,12,60,8,452,80,64,768,528,1700] = true := by decide +kernel
def supply90 := ([650,652,672,680,776,784,904,1120,1288,1800,2128,653] : List Nat)
set_option maxRecDepth 65536 in
theorem full90 : localSeed 67841 648 = true ∧ (supply90.take 11).all (localSeed 67841) = true ∧ directions 648 supply90 [2050,1,2,12,60,8,452,80,64,768,528,1700] = true := by decide +kernel
def supply91 := ([650,652,672,680,776,784,904,1120,1288,1800,2128,1061] : List Nat)
set_option maxRecDepth 65536 in
theorem full91 : localSeed 67841 648 = true ∧ (supply91.take 11).all (localSeed 67841) = true ∧ directions 648 supply91 [2374,1,2,12,60,8,452,80,64,768,528,1700] = true := by decide +kernel
def supply92 := ([650,652,672,680,776,784,904,1120,1288,1800,2128,2179] : List Nat)
set_option maxRecDepth 65536 in
theorem full92 : localSeed 67841 648 = true ∧ (supply92.take 11).all (localSeed 67841) = true ∧ directions 648 supply92 [3497,1,2,12,60,8,452,80,64,768,528,1700] = true := by decide +kernel
def supply93 := ([588,590,596,604,610,650,714,778,1100,1612,2122,167] : List Nat)
set_option maxRecDepth 65536 in
theorem full93 : localSeed 68416 586 = true ∧ (supply93.take 11).all (localSeed 68416) = true ∧ directions 586 supply93 [2866,3,2,12,9,28,96,64,224,768,513,1792] = true := by decide +kernel
def supply94 := ([588,590,596,604,610,650,714,778,1100,1612,2122,593] : List Nat)
set_option maxRecDepth 65536 in
theorem full94 : localSeed 68416 586 = true ∧ (supply94.take 11).all (localSeed 68416) = true ∧ directions 586 supply94 [2054,3,2,12,9,28,96,64,224,768,513,1792] = true := by decide +kernel
def supply95 := ([588,590,596,604,610,650,714,778,1100,1612,2122,597] : List Nat)
set_option maxRecDepth 65536 in
theorem full95 : localSeed 68416 586 = true ∧ (supply95.take 11).all (localSeed 68416) = true ∧ directions 586 supply95 [2052,3,2,12,9,28,96,64,224,768,513,1792] = true := by decide +kernel
def supply96 := ([588,590,596,604,610,650,714,778,1100,1612,2122,1061] : List Nat)
set_option maxRecDepth 65536 in
theorem full96 : localSeed 68416 586 = true ∧ (supply96.take 11).all (localSeed 68416) = true ∧ directions 586 supply96 [2416,3,2,12,9,28,96,64,224,768,513,1792] = true := by decide +kernel
def supply97 := ([586,588,592,600,608,648,712,776,1096,1608,2120,163] : List Nat)
set_option maxRecDepth 65536 in
theorem full97 : localSeed 68417 584 = true ∧ (supply97.take 11).all (localSeed 68417) = true ∧ directions 584 supply97 [2865,1,2,12,8,28,96,64,224,768,512,1792] = true := by decide +kernel
def supply98 := ([586,588,592,600,608,648,712,776,1096,1608,2120,597] : List Nat)
set_option maxRecDepth 65536 in
theorem full98 : localSeed 68417 584 = true ∧ (supply98.take 11).all (localSeed 68417) = true ∧ directions 584 supply98 [2054,1,2,12,8,28,96,64,224,768,512,1792] = true := by decide +kernel
def supply99 := ([586,588,592,600,608,648,712,776,1096,1608,2120,1061] : List Nat)
set_option maxRecDepth 65536 in
theorem full99 : localSeed 68417 584 = true ∧ (supply99.take 11).all (localSeed 68417) = true ∧ directions 584 supply99 [2418,1,2,12,8,28,96,64,224,768,512,1792] = true := by decide +kernel
def supply100 := ([674,676,784,1120,1121,1288,2128,96,172,228,608,2144] : List Nat)
set_option maxRecDepth 65536 in
theorem full100 : localSeed 68657 672 = true ∧ (supply100.take 7).all (localSeed 68657) = true ∧ directions 672 supply100 [24,1,2,1410,430,2542,1666,642,2758,1152,136,2176] = true := by decide +kernel
def supply101 := ([546,548,550,564,596,660,1036,1057,1060,1572,2058,1380] : List Nat)
set_option maxRecDepth 65536 in
theorem full101 : localSeed 72196 532 = true ∧ (supply101.take 11).all (localSeed 72196) = true ∧ directions 532 supply101 [389,6,5,328,10,8,16,32,2320,768,514,1601] = true := by decide +kernel
def supply102 := ([673,674,676,784,1120,1288,2128,64,72,80,100,228] : List Nat)
set_option maxRecDepth 65536 in
theorem full102 : localSeed 75937 672 = true ∧ (supply102.take 7).all (localSeed 75937) = true ∧ directions 672 supply102 [1,2,4,384,640,1156,3896,3072,2572,1852,1044,576] = true := by decide +kernel
def supply103 := ([673,674,676,784,1120,1288,2128,64,100,228,768,776] : List Nat)
set_option maxRecDepth 65536 in
theorem full103 : localSeed 75937 672 = true ∧ (supply103.take 7).all (localSeed 75937) = true ∧ directions 672 supply103 [1,2,4,3072,1032,388,2864,768,1668,2356,276,1224] = true := by decide +kernel
def supply104 := ([673,674,676,784,1120,1288,2128,641,2112,2120,2241,2689] : List Nat)
set_option maxRecDepth 65536 in
theorem full104 : localSeed 75937 672 = true ∧ (supply104.take 7).all (localSeed 75937) = true ∧ directions 672 supply104 [1,2,4,768,320,129,1913,1281,1224,2937,2321,2176] = true := by decide +kernel
def supply105 := ([674,676,784,1120,1121,1288,2128,80,113,225,592,1104] : List Nat)
set_option maxRecDepth 65536 in
theorem full105 : localSeed 199729 672 = true ∧ (supply105.take 7).all (localSeed 199729) = true ∧ directions 672 supply105 [24,1,2,1460,2448,408,1688,2704,668,1152,2176,192] = true := by decide +kernel
end PEqualNP.Outside.L_pcx_119.ShortCut
