import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_121.Deck73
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
def sample : Fin 70 → Nat := ![259,196,526,2273,1361,906,1045,610,1441,980,2496,86,2081,900,149,272,1102,2376,100,290,1165,72,2181,1346,2322,392,160,513,576,0,520,144,1152,1040,288,2304,2080,32,64,96,128,8,136,256,264,1024,1088,1280,672,644,532,84,1289,1121,673,1100,652,596,786,674,1122,660,1108,1164,676,788,2132,802,2146,2314]
def sig : Fin 73 → BitVec 70 := ![562949787911168,819450647421955,1163499795386436,2286866714642435,4503599628419072,9007199254741016,18014398643699712,36028797021257728,72057595111669796,144115188344291968,288230376168491008,576460752303423520,1152921504615301120,2305843011361194496,4611686027017322576,9223372041150791936,18446744073709813760,36893488147419111936,73786976294842400768,147573952606856806656,295147905248072306696,590295810393082299392,180143985365549696,11529215052511986432,737869762999939106048,4611932321925300304,295147905952514838536,4614194294905948243,149585146709265,295147916157898200075,1106025399562,184984795648065,186090821046593,72081784403132452,295147906004257473674,72654905778642983,737869789388234957857,295147908411183861892,1033017697799385256069,4794152447236966930,11601841094095036962,4795315740865529924,16397156834927003718,4503599632634177,13510798887375193,31525197531074905,1033305898503903905925,1033882359256207329445,1035035280760822630565,34843787367013500998,71737275514432612934,145524251809275013702,32088147313726744,1035067368908136289721,1180591620717411303423,4758123650215840274,4650037258892675090,4614008461871548434,295147906004255245450,295147906003989038090,295147906003986809866,1103877899530,1101730432010,1099582931978,9295998082733842466,2378469052944245282,72626041583050786,149567966315537,149550770192657,149533589798929,590295836781378151457,147573978995169435681,26388312629281]
abbrev O := Fin 73
abbrev J := Fin 70
abbrev G := Fin 58
abbrev miss (i : O) (j : J) := (sig i).getLsbD j.val
def Matches (c : LinClause V) (i : O) := ∀ j : J, (¬LinClauseSat (assignment (sample j)) c) ↔ miss i j=true
def row (p : Fin 4) := Finset.univ.image fun h : Fin 3=>((p,h),true)
def collision (p q : Fin 4) (h : Fin 3) : PEqualNP.ProofComplexity.Clause V := {((p,h),false),((q,h),false)}
def rawSet : Set (LinClause V) := (fun c => linOfClause c) '' (PHP 4 3)
def yesB (c : LinClause V) (j : J) : Bool := decide (∃q∈c,parity (sample j) (formMask q.1)=q.2)
theorem yesB_ok (c : LinClause V) (j : J) : yesB c j=true ↔ LinClauseSat (assignment (sample j)) c := by
  simp only [yesB,decide_eq_true_eq,LinClauseSat,linEqSat_iff]
theorem liftMatch {c : LinClause V} {a : O} (eq : ∀j : J,yesB c j= !miss a j) : Matches c a := by
  intro j
  rw [←yesB_ok,eq]
  cases miss a j <;> decide
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def c0 : LinClause V := {(({(0,2)} : Finset V),false),(({(3,2)} : Finset V),false)}
def t0 : List (LinClause V) := c0::[]
theorem p0 : IsLinDerivation rawSet t0 := by
  exact IsLinDerivation.ax IsLinDerivation.nil ⟨collision 0 3 2,Or.inr ⟨0,3,2,by decide,rfl⟩,by decide +kernel⟩
def c1 : LinClause V := {(({(0,2)} : Finset V),false),(({(2,2)} : Finset V),false)}
def t1 : List (LinClause V) := c1::t0
theorem p1 : IsLinDerivation rawSet t1 := by
  exact IsLinDerivation.ax p0 ⟨collision 0 2 2,Or.inr ⟨0,2,2,by decide,rfl⟩,by decide +kernel⟩
def c2 : LinClause V := {(({(0,2)} : Finset V),false),(({(1,2)} : Finset V),false)}
def t2 : List (LinClause V) := c2::t1
theorem p2 : IsLinDerivation rawSet t2 := by
  exact IsLinDerivation.ax p1 ⟨collision 0 1 2,Or.inr ⟨0,1,2,by decide,rfl⟩,by decide +kernel⟩
def c3 : LinClause V := {(({(1,1)} : Finset V),false),(({(2,1)} : Finset V),false)}
def t3 : List (LinClause V) := c3::t2
theorem p3 : IsLinDerivation rawSet t3 := by
  exact IsLinDerivation.ax p2 ⟨collision 1 2 1,Or.inr ⟨1,2,1,by decide,rfl⟩,by decide +kernel⟩
def c4 : LinClause V := {(({(2,1)} : Finset V),false),(({(3,1)} : Finset V),false)}
def t4 : List (LinClause V) := c4::t3
theorem p4 : IsLinDerivation rawSet t4 := by
  exact IsLinDerivation.ax p3 ⟨collision 2 3 1,Or.inr ⟨2,3,1,by decide,rfl⟩,by decide +kernel⟩
def c5 : LinClause V := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),true),(({(1,2)} : Finset V),true)}
def t5 : List (LinClause V) := c5::t4
theorem p5 : IsLinDerivation rawSet t5 := by
  exact IsLinDerivation.ax p4 ⟨row 1,Or.inl ⟨1,rfl⟩,by decide +kernel⟩
def c6 : LinClause V := {(({(3,0)} : Finset V),true),(({(3,1)} : Finset V),true),(({(3,2)} : Finset V),true)}
def t6 : List (LinClause V) := c6::t5
theorem p6 : IsLinDerivation rawSet t6 := by
  exact IsLinDerivation.ax p5 ⟨row 3,Or.inl ⟨3,rfl⟩,by decide +kernel⟩
def c7 : LinClause V := {(({(1,0)} : Finset V),false),(({(3,0)} : Finset V),false)}
def t7 : List (LinClause V) := c7::t6
theorem p7 : IsLinDerivation rawSet t7 := by
  exact IsLinDerivation.ax p6 ⟨collision 1 3 0,Or.inr ⟨1,3,0,by decide,rfl⟩,by decide +kernel⟩
def c8 : LinClause V := {(({(1,0)} : Finset V),false),(({(3,1)} : Finset V),true),(({(3,2)} : Finset V),true)}
def t8 : List (LinClause V) := c8::t7
theorem p8 : IsLinDerivation rawSet t8 := by
  exact IsLinDerivation.res p7 (show c7∈t7 by decide +kernel) (show c6∈t7 by decide +kernel) (show IsLinResolvent c7 c6 c8 from ⟨({(3,0)} : Finset V),by decide,by decide,by decide⟩)
def c9 : LinClause V := {(({(1,1)} : Finset V),true),(({(1,2)} : Finset V),true),(({(3,1)} : Finset V),true),(({(3,2)} : Finset V),true)}
def t9 : List (LinClause V) := c9::t8
theorem p9 : IsLinDerivation rawSet t9 := by
  exact IsLinDerivation.res p8 (show c8∈t8 by decide +kernel) (show c5∈t8 by decide +kernel) (show IsLinResolvent c8 c5 c9 from ⟨({(1,0)} : Finset V),by decide,by decide,by decide⟩)
def c10 : LinClause V := {(({(1,1)} : Finset V),true),(({(1,2)} : Finset V),true),(({(2,1)} : Finset V),false),(({(3,2)} : Finset V),true)}
def t10 : List (LinClause V) := c10::t9
theorem p10 : IsLinDerivation rawSet t10 := by
  exact IsLinDerivation.res p9 (show c4∈t9 by decide +kernel) (show c9∈t9 by decide +kernel) (show IsLinResolvent c4 c9 c10 from ⟨({(3,1)} : Finset V),by decide,by decide,by decide⟩)
def c11 : LinClause V := {(({(1,2)} : Finset V),true),(({(2,1)} : Finset V),false),(({(3,2)} : Finset V),true)}
def t11 : List (LinClause V) := c11::t10
theorem p11 : IsLinDerivation rawSet t11 := by
  exact IsLinDerivation.res p10 (show c3∈t10 by decide +kernel) (show c10∈t10 by decide +kernel) (show IsLinResolvent c3 c10 c11 from ⟨({(1,1)} : Finset V),by decide,by decide,by decide⟩)
def c12 : LinClause V := {(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),true),(({(2,2)} : Finset V),true)}
def t12 : List (LinClause V) := c12::t11
theorem p12 : IsLinDerivation rawSet t12 := by
  exact IsLinDerivation.ax p11 ⟨row 2,Or.inl ⟨2,rfl⟩,by decide +kernel⟩
def c13 : LinClause V := {(({(1,0)} : Finset V),false),(({(2,0)} : Finset V),false)}
def t13 : List (LinClause V) := c13::t12
theorem p13 : IsLinDerivation rawSet t13 := by
  exact IsLinDerivation.ax p12 ⟨collision 1 2 0,Or.inr ⟨1,2,0,by decide,rfl⟩,by decide +kernel⟩
def c14 : LinClause V := {(({(2,0)} : Finset V),false),(({(3,0)} : Finset V),false)}
def t14 : List (LinClause V) := c14::t13
theorem p14 : IsLinDerivation rawSet t14 := by
  exact IsLinDerivation.ax p13 ⟨collision 2 3 0,Or.inr ⟨2,3,0,by decide,rfl⟩,by decide +kernel⟩
def c15 : LinClause V := {(({(1,1)} : Finset V),false),(({(3,1)} : Finset V),false)}
def t15 : List (LinClause V) := c15::t14
theorem p15 : IsLinDerivation rawSet t15 := by
  exact IsLinDerivation.ax p14 ⟨collision 1 3 1,Or.inr ⟨1,3,1,by decide,rfl⟩,by decide +kernel⟩
def c16 : LinClause V := {(({(1,0)} : Finset V),true),(({(1,2)} : Finset V),true),(({(3,1)} : Finset V),false)}
def t16 : List (LinClause V) := c16::t15
theorem p16 : IsLinDerivation rawSet t16 := by
  exact IsLinDerivation.res p15 (show c15∈t15 by decide +kernel) (show c5∈t15 by decide +kernel) (show IsLinResolvent c15 c5 c16 from ⟨({(1,1)} : Finset V),by decide,by decide,by decide⟩)
def c17 : LinClause V := {(({(1,0)} : Finset V),true),(({(1,2)} : Finset V),true),(({(3,0)} : Finset V),true),(({(3,2)} : Finset V),true)}
def t17 : List (LinClause V) := c17::t16
theorem p17 : IsLinDerivation rawSet t17 := by
  exact IsLinDerivation.res p16 (show c16∈t16 by decide +kernel) (show c6∈t16 by decide +kernel) (show IsLinResolvent c16 c6 c17 from ⟨({(3,1)} : Finset V),by decide,by decide,by decide⟩)
def c18 : LinClause V := {(({(1,0)} : Finset V),true),(({(1,2)} : Finset V),true),(({(2,0)} : Finset V),false),(({(3,2)} : Finset V),true)}
def t18 : List (LinClause V) := c18::t17
theorem p18 : IsLinDerivation rawSet t18 := by
  exact IsLinDerivation.res p17 (show c14∈t17 by decide +kernel) (show c17∈t17 by decide +kernel) (show IsLinResolvent c14 c17 c18 from ⟨({(3,0)} : Finset V),by decide,by decide,by decide⟩)
def c19 : LinClause V := {(({(1,2)} : Finset V),true),(({(2,0)} : Finset V),false),(({(3,2)} : Finset V),true)}
def t19 : List (LinClause V) := c19::t18
theorem p19 : IsLinDerivation rawSet t19 := by
  exact IsLinDerivation.res p18 (show c13∈t18 by decide +kernel) (show c18∈t18 by decide +kernel) (show IsLinResolvent c13 c18 c19 from ⟨({(1,0)} : Finset V),by decide,by decide,by decide⟩)
def c20 : LinClause V := {(({(1,2)} : Finset V),true),(({(2,1)} : Finset V),true),(({(2,2)} : Finset V),true),(({(3,2)} : Finset V),true)}
def t20 : List (LinClause V) := c20::t19
theorem p20 : IsLinDerivation rawSet t20 := by
  exact IsLinDerivation.res p19 (show c19∈t19 by decide +kernel) (show c12∈t19 by decide +kernel) (show IsLinResolvent c19 c12 c20 from ⟨({(2,0)} : Finset V),by decide,by decide,by decide⟩)
def c21 : LinClause V := {(({(1,2)} : Finset V),true),(({(2,2)} : Finset V),true),(({(3,2)} : Finset V),true)}
def t21 : List (LinClause V) := c21::t20
theorem p21 : IsLinDerivation rawSet t21 := by
  exact IsLinDerivation.res p20 (show c11∈t20 by decide +kernel) (show c20∈t20 by decide +kernel) (show IsLinResolvent c11 c20 c21 from ⟨({(2,1)} : Finset V),by decide,by decide,by decide⟩)
def c22 : LinClause V := {(({(0,2)} : Finset V),false),(({(2,2)} : Finset V),true),(({(3,2)} : Finset V),true)}
def t22 : List (LinClause V) := c22::t21
theorem p22 : IsLinDerivation rawSet t22 := by
  exact IsLinDerivation.res p21 (show c2∈t21 by decide +kernel) (show c21∈t21 by decide +kernel) (show IsLinResolvent c2 c21 c22 from ⟨({(1,2)} : Finset V),by decide,by decide,by decide⟩)
def c23 : LinClause V := {(({(0,2)} : Finset V),false),(({(3,2)} : Finset V),true)}
def t23 : List (LinClause V) := c23::t22
theorem p23 : IsLinDerivation rawSet t23 := by
  exact IsLinDerivation.res p22 (show c1∈t22 by decide +kernel) (show c22∈t22 by decide +kernel) (show IsLinResolvent c1 c22 c23 from ⟨({(2,2)} : Finset V),by decide,by decide,by decide⟩)
def c24 : LinClause V := {(({(0,2)} : Finset V),false)}
def t24 : List (LinClause V) := c24::t23
theorem p24 : IsLinDerivation rawSet t24 := by
  exact IsLinDerivation.res p23 (show c0∈t23 by decide +kernel) (show c23∈t23 by decide +kernel) (show IsLinResolvent c0 c23 c24 from ⟨({(3,2)} : Finset V),by decide,by decide,by decide⟩)
def c25 : LinClause V := {(({(0,1)} : Finset V),false),(({(3,1)} : Finset V),false)}
def t25 : List (LinClause V) := c25::t24
theorem p25 : IsLinDerivation rawSet t25 := by
  exact IsLinDerivation.ax p24 ⟨collision 0 3 1,Or.inr ⟨0,3,1,by decide,rfl⟩,by decide +kernel⟩
def c26 : LinClause V := {(({(0,1)} : Finset V),false),(({(2,1)} : Finset V),false)}
def t26 : List (LinClause V) := c26::t25
theorem p26 : IsLinDerivation rawSet t26 := by
  exact IsLinDerivation.ax p25 ⟨collision 0 2 1,Or.inr ⟨0,2,1,by decide,rfl⟩,by decide +kernel⟩
def c27 : LinClause V := {(({(0,1)} : Finset V),false),(({(1,1)} : Finset V),false)}
def t27 : List (LinClause V) := c27::t26
theorem p27 : IsLinDerivation rawSet t27 := by
  exact IsLinDerivation.ax p26 ⟨collision 0 1 1,Or.inr ⟨0,1,1,by decide,rfl⟩,by decide +kernel⟩
def c28 : LinClause V := {(({(1,2)} : Finset V),false),(({(2,2)} : Finset V),false)}
def t28 : List (LinClause V) := c28::t27
theorem p28 : IsLinDerivation rawSet t28 := by
  exact IsLinDerivation.ax p27 ⟨collision 1 2 2,Or.inr ⟨1,2,2,by decide,rfl⟩,by decide +kernel⟩
def c29 : LinClause V := {(({(2,2)} : Finset V),false),(({(3,2)} : Finset V),false)}
def t29 : List (LinClause V) := c29::t28
theorem p29 : IsLinDerivation rawSet t29 := by
  exact IsLinDerivation.ax p28 ⟨collision 2 3 2,Or.inr ⟨2,3,2,by decide,rfl⟩,by decide +kernel⟩
def c30 : LinClause V := {(({(1,1)} : Finset V),true),(({(1,2)} : Finset V),true),(({(2,2)} : Finset V),false),(({(3,1)} : Finset V),true)}
def t30 : List (LinClause V) := c30::t29
theorem p30 : IsLinDerivation rawSet t30 := by
  exact IsLinDerivation.res p29 (show c29∈t29 by decide +kernel) (show c9∈t29 by decide +kernel) (show IsLinResolvent c29 c9 c30 from ⟨({(3,2)} : Finset V),by decide,by decide,by decide⟩)
def c31 : LinClause V := {(({(1,1)} : Finset V),true),(({(2,2)} : Finset V),false),(({(3,1)} : Finset V),true)}
def t31 : List (LinClause V) := c31::t30
theorem p31 : IsLinDerivation rawSet t31 := by
  exact IsLinDerivation.res p30 (show c28∈t30 by decide +kernel) (show c30∈t30 by decide +kernel) (show IsLinResolvent c28 c30 c31 from ⟨({(1,2)} : Finset V),by decide,by decide,by decide⟩)
def c32 : LinClause V := {(({(1,2)} : Finset V),false),(({(3,2)} : Finset V),false)}
def t32 : List (LinClause V) := c32::t31
theorem p32 : IsLinDerivation rawSet t32 := by
  exact IsLinDerivation.ax p31 ⟨collision 1 3 2,Or.inr ⟨1,3,2,by decide,rfl⟩,by decide +kernel⟩
def c33 : LinClause V := {(({(1,2)} : Finset V),false),(({(3,0)} : Finset V),true),(({(3,1)} : Finset V),true)}
def t33 : List (LinClause V) := c33::t32
theorem p33 : IsLinDerivation rawSet t33 := by
  exact IsLinDerivation.res p32 (show c32∈t32 by decide +kernel) (show c6∈t32 by decide +kernel) (show IsLinResolvent c32 c6 c33 from ⟨({(3,2)} : Finset V),by decide,by decide,by decide⟩)
def c34 : LinClause V := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),true),(({(3,0)} : Finset V),true),(({(3,1)} : Finset V),true)}
def t34 : List (LinClause V) := c34::t33
theorem p34 : IsLinDerivation rawSet t34 := by
  exact IsLinDerivation.res p33 (show c33∈t33 by decide +kernel) (show c5∈t33 by decide +kernel) (show IsLinResolvent c33 c5 c34 from ⟨({(1,2)} : Finset V),by decide,by decide,by decide⟩)
def c35 : LinClause V := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),true),(({(2,0)} : Finset V),false),(({(3,1)} : Finset V),true)}
def t35 : List (LinClause V) := c35::t34
theorem p35 : IsLinDerivation rawSet t35 := by
  exact IsLinDerivation.res p34 (show c14∈t34 by decide +kernel) (show c34∈t34 by decide +kernel) (show IsLinResolvent c14 c34 c35 from ⟨({(3,0)} : Finset V),by decide,by decide,by decide⟩)
def c36 : LinClause V := {(({(1,1)} : Finset V),true),(({(2,0)} : Finset V),false),(({(3,1)} : Finset V),true)}
def t36 : List (LinClause V) := c36::t35
theorem p36 : IsLinDerivation rawSet t36 := by
  exact IsLinDerivation.res p35 (show c13∈t35 by decide +kernel) (show c35∈t35 by decide +kernel) (show IsLinResolvent c13 c35 c36 from ⟨({(1,0)} : Finset V),by decide,by decide,by decide⟩)
def c37 : LinClause V := {(({(1,1)} : Finset V),true),(({(2,1)} : Finset V),true),(({(2,2)} : Finset V),true),(({(3,1)} : Finset V),true)}
def t37 : List (LinClause V) := c37::t36
theorem p37 : IsLinDerivation rawSet t37 := by
  exact IsLinDerivation.res p36 (show c36∈t36 by decide +kernel) (show c12∈t36 by decide +kernel) (show IsLinResolvent c36 c12 c37 from ⟨({(2,0)} : Finset V),by decide,by decide,by decide⟩)
def c38 : LinClause V := {(({(1,1)} : Finset V),true),(({(2,1)} : Finset V),true),(({(3,1)} : Finset V),true)}
def t38 : List (LinClause V) := c38::t37
theorem p38 : IsLinDerivation rawSet t38 := by
  exact IsLinDerivation.res p37 (show c31∈t37 by decide +kernel) (show c37∈t37 by decide +kernel) (show IsLinResolvent c31 c37 c38 from ⟨({(2,2)} : Finset V),by decide,by decide,by decide⟩)
def c39 : LinClause V := {(({(0,1)} : Finset V),false),(({(2,1)} : Finset V),true),(({(3,1)} : Finset V),true)}
def t39 : List (LinClause V) := c39::t38
theorem p39 : IsLinDerivation rawSet t39 := by
  exact IsLinDerivation.res p38 (show c27∈t38 by decide +kernel) (show c38∈t38 by decide +kernel) (show IsLinResolvent c27 c38 c39 from ⟨({(1,1)} : Finset V),by decide,by decide,by decide⟩)
def c40 : LinClause V := {(({(0,1)} : Finset V),false),(({(3,1)} : Finset V),true)}
def t40 : List (LinClause V) := c40::t39
theorem p40 : IsLinDerivation rawSet t40 := by
  exact IsLinDerivation.res p39 (show c26∈t39 by decide +kernel) (show c39∈t39 by decide +kernel) (show IsLinResolvent c26 c39 c40 from ⟨({(2,1)} : Finset V),by decide,by decide,by decide⟩)
def c41 : LinClause V := {(({(0,1)} : Finset V),false)}
def t41 : List (LinClause V) := c41::t40
theorem p41 : IsLinDerivation rawSet t41 := by
  exact IsLinDerivation.res p40 (show c25∈t40 by decide +kernel) (show c40∈t40 by decide +kernel) (show IsLinResolvent c25 c40 c41 from ⟨({(3,1)} : Finset V),by decide,by decide,by decide⟩)
def c42 : LinClause V := {(({(0,0)} : Finset V),true),(({(0,1)} : Finset V),true),(({(0,2)} : Finset V),true)}
def t42 : List (LinClause V) := c42::t41
theorem p42 : IsLinDerivation rawSet t42 := by
  exact IsLinDerivation.ax p41 ⟨row 0,Or.inl ⟨0,rfl⟩,by decide +kernel⟩
def c43 : LinClause V := {(({(0,0)} : Finset V),false),(({(3,0)} : Finset V),false)}
def t43 : List (LinClause V) := c43::t42
theorem p43 : IsLinDerivation rawSet t43 := by
  exact IsLinDerivation.ax p42 ⟨collision 0 3 0,Or.inr ⟨0,3,0,by decide,rfl⟩,by decide +kernel⟩
def c44 : LinClause V := {(({(0,0)} : Finset V),false),(({(2,0)} : Finset V),false)}
def t44 : List (LinClause V) := c44::t43
theorem p44 : IsLinDerivation rawSet t44 := by
  exact IsLinDerivation.ax p43 ⟨collision 0 2 0,Or.inr ⟨0,2,0,by decide,rfl⟩,by decide +kernel⟩
def c45 : LinClause V := {(({(0,0)} : Finset V),false),(({(1,0)} : Finset V),false)}
def t45 : List (LinClause V) := c45::t44
theorem p45 : IsLinDerivation rawSet t45 := by
  exact IsLinDerivation.ax p44 ⟨collision 0 1 0,Or.inr ⟨0,1,0,by decide,rfl⟩,by decide +kernel⟩
def c46 : LinClause V := {(({(1,0)} : Finset V),true),(({(1,1)} : Finset V),true),(({(2,1)} : Finset V),false),(({(3,0)} : Finset V),true)}
def t46 : List (LinClause V) := c46::t45
theorem p46 : IsLinDerivation rawSet t46 := by
  exact IsLinDerivation.res p45 (show c4∈t45 by decide +kernel) (show c34∈t45 by decide +kernel) (show IsLinResolvent c4 c34 c46 from ⟨({(3,1)} : Finset V),by decide,by decide,by decide⟩)
def c47 : LinClause V := {(({(1,0)} : Finset V),true),(({(2,1)} : Finset V),false),(({(3,0)} : Finset V),true)}
def t47 : List (LinClause V) := c47::t46
theorem p47 : IsLinDerivation rawSet t47 := by
  exact IsLinDerivation.res p46 (show c3∈t46 by decide +kernel) (show c46∈t46 by decide +kernel) (show IsLinResolvent c3 c46 c47 from ⟨({(1,1)} : Finset V),by decide,by decide,by decide⟩)
def c48 : LinClause V := {(({(1,0)} : Finset V),true),(({(1,2)} : Finset V),true),(({(2,2)} : Finset V),false),(({(3,0)} : Finset V),true)}
def t48 : List (LinClause V) := c48::t47
theorem p48 : IsLinDerivation rawSet t48 := by
  exact IsLinDerivation.res p47 (show c29∈t47 by decide +kernel) (show c17∈t47 by decide +kernel) (show IsLinResolvent c29 c17 c48 from ⟨({(3,2)} : Finset V),by decide,by decide,by decide⟩)
def c49 : LinClause V := {(({(1,0)} : Finset V),true),(({(2,2)} : Finset V),false),(({(3,0)} : Finset V),true)}
def t49 : List (LinClause V) := c49::t48
theorem p49 : IsLinDerivation rawSet t49 := by
  exact IsLinDerivation.res p48 (show c28∈t48 by decide +kernel) (show c48∈t48 by decide +kernel) (show IsLinResolvent c28 c48 c49 from ⟨({(1,2)} : Finset V),by decide,by decide,by decide⟩)
def c50 : LinClause V := {(({(1,0)} : Finset V),true),(({(2,0)} : Finset V),true),(({(2,1)} : Finset V),true),(({(3,0)} : Finset V),true)}
def t50 : List (LinClause V) := c50::t49
theorem p50 : IsLinDerivation rawSet t50 := by
  exact IsLinDerivation.res p49 (show c49∈t49 by decide +kernel) (show c12∈t49 by decide +kernel) (show IsLinResolvent c49 c12 c50 from ⟨({(2,2)} : Finset V),by decide,by decide,by decide⟩)
def c51 : LinClause V := {(({(1,0)} : Finset V),true),(({(2,0)} : Finset V),true),(({(3,0)} : Finset V),true)}
def t51 : List (LinClause V) := c51::t50
theorem p51 : IsLinDerivation rawSet t51 := by
  exact IsLinDerivation.res p50 (show c47∈t50 by decide +kernel) (show c50∈t50 by decide +kernel) (show IsLinResolvent c47 c50 c51 from ⟨({(2,1)} : Finset V),by decide,by decide,by decide⟩)
def c52 : LinClause V := {(({(0,0)} : Finset V),false),(({(2,0)} : Finset V),true),(({(3,0)} : Finset V),true)}
def t52 : List (LinClause V) := c52::t51
theorem p52 : IsLinDerivation rawSet t52 := by
  exact IsLinDerivation.res p51 (show c45∈t51 by decide +kernel) (show c51∈t51 by decide +kernel) (show IsLinResolvent c45 c51 c52 from ⟨({(1,0)} : Finset V),by decide,by decide,by decide⟩)
def c53 : LinClause V := {(({(0,0)} : Finset V),false),(({(3,0)} : Finset V),true)}
def t53 : List (LinClause V) := c53::t52
theorem p53 : IsLinDerivation rawSet t53 := by
  exact IsLinDerivation.res p52 (show c44∈t52 by decide +kernel) (show c52∈t52 by decide +kernel) (show IsLinResolvent c44 c52 c53 from ⟨({(2,0)} : Finset V),by decide,by decide,by decide⟩)
def c54 : LinClause V := {(({(0,0)} : Finset V),false)}
def t54 : List (LinClause V) := c54::t53
theorem p54 : IsLinDerivation rawSet t54 := by
  exact IsLinDerivation.res p53 (show c43∈t53 by decide +kernel) (show c53∈t53 by decide +kernel) (show IsLinResolvent c43 c53 c54 from ⟨({(3,0)} : Finset V),by decide,by decide,by decide⟩)
def c55 : LinClause V := {(({(0,1)} : Finset V),true),(({(0,2)} : Finset V),true)}
def t55 : List (LinClause V) := c55::t54
theorem p55 : IsLinDerivation rawSet t55 := by
  exact IsLinDerivation.res p54 (show c54∈t54 by decide +kernel) (show c42∈t54 by decide +kernel) (show IsLinResolvent c54 c42 c55 from ⟨({(0,0)} : Finset V),by decide,by decide,by decide⟩)
def c56 : LinClause V := {(({(0,2)} : Finset V),true)}
def t56 : List (LinClause V) := c56::t55
theorem p56 : IsLinDerivation rawSet t56 := by
  exact IsLinDerivation.res p55 (show c41∈t55 by decide +kernel) (show c55∈t55 by decide +kernel) (show IsLinResolvent c41 c55 c56 from ⟨({(0,1)} : Finset V),by decide,by decide,by decide⟩)
def c57 : LinClause V := ∅
def t57 : List (LinClause V) := c57::t56
theorem p57 : IsLinDerivation rawSet t57 := by
  exact IsLinDerivation.res p56 (show c24∈t56 by decide +kernel) (show c56∈t56 by decide +kernel) (show IsLinResolvent c24 c56 c57 from ⟨({(0,2)} : Finset V),by decide,by decide,by decide⟩)
def listing : List (LinClause V × O) := [(c57,54),(c56,53),(c55,52),(c54,45),(c53,44),(c52,43),(c51,32),(c50,31),(c49,28),(c48,67),(c47,30),(c46,61),(c45,4),(c44,5),(c43,6),(c42,0),(c41,48),(c40,47),(c39,46),(c38,38),(c37,37),(c36,34),(c35,58),(c34,29),(c33,26),(c32,20),(c31,36),(c30,70),(c29,21),(c28,19),(c27,10),(c26,11),(c25,12),(c24,51),(c23,50),(c22,49),(c21,42),(c20,41),(c19,39),(c18,55),(c17,27),(c16,25),(c15,14),(c14,9),(c13,7),(c12,2),(c11,40),(c10,64),(c9,35),(c8,33),(c7,8),(c6,3),(c5,1),(c4,15),(c3,13),(c2,16),(c1,17),(c0,18)]
theorem audit : listing.all (fun p=>(List.finRange 70).all (fun j=>yesB p.1 j == !miss p.2 j))=true := by decide +kernel
theorem physical_restricted_control : ∃ t : List (LinClause V),IsLinRefutation (PHP 4 3) t ∧ t.length=58 ∧ ∀c∈t,∃ i : O,Matches c i := by
  refine ⟨t57,⟨p57,by decide +kernel⟩,by decide +kernel,?_⟩
  intro c hc
  change c∈listing.map Prod.fst at hc
  obtain ⟨⟨u,i⟩,mem,eq⟩:=List.mem_map.mp hc
  change u=c at eq
  subst c
  refine ⟨i,liftMatch ?_⟩
  intro j
  have hh:=List.all_eq_true.mp audit _ mem
  exact beq_iff_eq.mp (List.all_eq_true.mp hh j (by simp))
end PEqualNP.Outside.L_pcx_121.Deck73
