import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27690

def neg (l : ℕ) : ℕ :=
  if l % 2 == 0 then l + 1 else l - 1

def setBit (T u : ℕ) : ℕ := Nat.lor T (Nat.shiftLeft 1 u)

def subMask (C F : ℕ) : Bool := Nat.beq (Nat.land C F) C

def litVal (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) == (l % 2 == 0)

private def ClauseSat (a : ℕ → Bool) (C : ℕ) : Prop :=
  ∃ l, C.testBit l = true ∧ litVal a l = true

private def AllFalse (a : ℕ → Bool) (F : ℕ) : Prop :=
  ∀ l, F.testBit l = true → litVal a l = false

private theorem setBit_testBit (T u l : ℕ) :
    (setBit T u).testBit l = (T.testBit l || decide (u = l)) := by
  change (T ||| (1 <<< u)).testBit l = _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

private theorem litVal_neg (a : ℕ → Bool) (l : ℕ) : litVal a (neg l) = !litVal a l := by
  unfold neg litVal
  by_cases h : l % 2 = 0
  · have h1 : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    simp [h, h1, h2]
  · have h1 : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    simp [h1, h2, h3]

def asgn (f : ℕ → Fin 3) (x : ℕ) : Bool := decide ((f (x / 3)).val = x % 3)

def aloMask (v : ℕ) : ℕ :=
  (List.range 3).foldl (fun acc c => setBit acc (2 * (v * 3 + c))) 0

def edgeMask (u w c : ℕ) : ℕ :=
  setBit (setBit 0 (2 * (u * 3 + c) + 1)) (2 * (w * 3 + c) + 1)

def unitMask (v c : ℕ) : ℕ := setBit 0 (2 * (v * 3 + c))

private theorem foldl_setBit_mem (v : ℕ) :
    ∀ (cs : List ℕ) (acc : ℕ) (c : ℕ),
      (acc.testBit (2 * (v * 3 + c)) = true ∨ c ∈ cs) →
      (cs.foldl (fun a x => setBit a (2 * (v * 3 + x))) acc).testBit (2 * (v * 3 + c)) = true := by
  intro cs
  induction cs with
  | nil =>
    intro acc c h
    rcases h with h | h
    · exact h
    · cases h
  | cons x xs ih =>
    intro acc c h
    apply ih
    rcases h with h | h
    · left; rw [setBit_testBit, h]; rfl
    · simp only [List.mem_cons] at h
      rcases h with rfl | hx
      · left; rw [setBit_testBit]; simp
      · right; exact hx

private theorem alo_sat (f : ℕ → Fin 3) (v : ℕ) : ClauseSat (asgn f) (aloMask v) := by
  refine ⟨2 * (v * 3 + (f v).val), ?_, ?_⟩
  · exact foldl_setBit_mem v (List.range 3) 0 (f v).val (Or.inr (List.mem_range.2 (f v).isLt))
  · unfold litVal asgn
    have hdiv : (2 * (v * 3 + (f v).val)) / 2 = v * 3 + (f v).val := by omega
    have hmod : (2 * (v * 3 + (f v).val)) % 2 = 0 := by omega
    have hlt : (f v).val < 3 := (f v).isLt
    have hq : (v * 3 + (f v).val) / 3 = v := by omega
    have hr : (v * 3 + (f v).val) % 3 = (f v).val := by omega
    simp [hdiv, hmod, hq, hr]

private theorem edge_sat (f : ℕ → Fin 3) {u w : ℕ} (hne : f u ≠ f w) (c : ℕ) (hc : c < 3) :
    ClauseSat (asgn f) (edgeMask u w c) := by
  by_cases hu : (f u).val = c
  · have hw : (f w).val ≠ c := fun h => hne (Fin.ext (hu.trans h.symm))
    refine ⟨2 * (w * 3 + c) + 1, ?_, ?_⟩
    · unfold edgeMask; rw [setBit_testBit]; simp
    · unfold litVal asgn
      have hdiv : (2 * (w * 3 + c) + 1) / 2 = w * 3 + c := by omega
      have hmod : (2 * (w * 3 + c) + 1) % 2 = 1 := by omega
      have hq : (w * 3 + c) / 3 = w := by omega
      have hr : (w * 3 + c) % 3 = c := by omega
      simp [hdiv, hmod, hq, hr, hw]
  · refine ⟨2 * (u * 3 + c) + 1, ?_, ?_⟩
    · unfold edgeMask; rw [setBit_testBit, setBit_testBit]; simp
    · unfold litVal asgn
      have hdiv : (2 * (u * 3 + c) + 1) / 2 = u * 3 + c := by omega
      have hmod : (2 * (u * 3 + c) + 1) % 2 = 1 := by omega
      have hq : (u * 3 + c) / 3 = u := by omega
      have hr : (u * 3 + c) % 3 = c := by omega
      simp [hdiv, hmod, hq, hr, hu]

private theorem unit_sat (f : ℕ → Fin 3) {v c : ℕ} (hc : c < 3) (h : (f v).val = c) :
    ClauseSat (asgn f) (unitMask v c) := by
  refine ⟨2 * (v * 3 + c), ?_, ?_⟩
  · unfold unitMask; rw [setBit_testBit]; simp
  · unfold litVal asgn
    have hdiv : (2 * (v * 3 + c)) / 2 = v * 3 + c := by omega
    have hmod : (2 * (v * 3 + c)) % 2 = 0 := by omega
    have hq : (v * 3 + c) / 3 = v := by omega
    have hr : (v * 3 + c) % 3 = c := by omega
    simp [hdiv, hmod, hq, hr, h]

def origClauses (E : List (ℕ × ℕ)) : List ℕ :=
  (List.range 58).map aloMask ++
  E.flatMap (fun e => (List.range 3).map (fun c => edgeMask e.1 e.2 c)) ++
  [unitMask 4 0, unitMask 13 1]

private theorem orig_sat (f : ℕ → Fin 3) (E : List (ℕ × ℕ))
    (hE : ∀ e ∈ E, f e.1 ≠ f e.2)
    (ha : (f 4).val = 0) (hb : (f 13).val = 1) :
    ∀ C ∈ origClauses E, ClauseSat (asgn f) C := by
  intro C hC
  simp only [origClauses, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with (⟨v, _, rfl⟩ | ⟨e, he, c, hc, rfl⟩) | (rfl | rfl)
  · exact alo_sat f v
  · exact edge_sat f (hE e he) c hc
  · exact unit_sat f (by decide) ha
  · exact unit_sat f (by decide) hb

def swap (x y z : Fin 3) : Fin 3 :=
  if z = x then y else if z = y then x else z

private theorem swap_invol (x y z : Fin 3) : swap x y (swap x y z) = z := by
  unfold swap
  by_cases h1 : z = x
  · simp [h1]
  · by_cases h2 : z = y
    · simp [h2]
    · simp [h1, h2]

private theorem swap_ne {x y a b : Fin 3} (h : a ≠ b) : swap x y a ≠ swap x y b := by
  intro he
  have := congrArg (swap x y) he
  rw [swap_invol, swap_invol] at this
  exact h this

def E0 : List (ℕ × ℕ) := [(0, 9), (0, 12), (0, 31), (0, 44), (1, 9), (1, 21), (1, 27), (1, 53), (2, 9), (2, 25), (2, 31), (2, 53), (3, 14), (3, 18), (3, 30), (3, 35), (4, 13), (4, 37), (4, 39), (5, 12), (5, 34), (5, 44), (6, 9), (6, 12), (6, 21), (6, 57), (7, 11), (7, 25), (7, 29), (7, 56), (8, 17), (8, 28), (8, 32), (8, 37), (10, 13), (10, 38), (10, 48), (11, 16), (11, 21), (11, 57), (12, 20), (13, 17), (13, 23), (13, 26), (13, 28), (13, 40), (13, 41), (13, 47), (13, 51), (13, 55), (14, 27), (14, 49), (14, 53), (15, 23), (15, 33), (15, 38), (15, 40), (16, 29), (16, 45), (16, 50), (17, 24), (18, 26), (18, 36), (18, 43), (18, 47), (18, 49), (19, 25), (19, 31), (19, 42), (19, 56), (20, 34), (20, 57), (21, 56), (22, 38), (22, 40), (22, 41), (22, 48), (23, 36), (24, 37), (24, 39), (24, 51), (25, 35), (26, 38), (27, 42), (27, 56), (28, 48), (29, 30), (29, 35), (30, 33), (30, 50), (31, 52), (32, 41), (32, 48), (32, 55), (33, 34), (34, 43), (34, 45), (34, 50), (34, 54), (35, 53), (36, 39), (36, 51), (37, 55), (39, 47), (42, 49), (42, 52), (43, 46), (44, 52), (44, 54), (45, 57), (46, 49), (46, 52), (46, 54)]

private theorem listSet_getD {α : Type} (xs : List α) (i j : ℕ) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD j d = if i = j then v else xs.getD j d := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simp
    | succ i =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [List.set_cons_succ, List.getD_cons_succ]
        have hi' : i < xs.length := by simpa using hi
        simpa [Nat.succ_inj] using ih i j hi'

def dbGet (db : List (List ℕ)) (i : ℕ) : ℕ :=
  (db.getD (i / 64) []).getD (i % 64) 0

def dbSet (db : List (List ℕ)) (i v : ℕ) : List (List ℕ) :=
  let b := i / 64
  db.set b ((db.getD b []).set (i % 64) v)

private def dbOk (db : List (List ℕ)) : Prop :=
  db.length = 21 ∧ ∀ k < 21, (db.getD k []).length = 64

private theorem dbSet_ok {db : List (List ℕ)} {i v : ℕ}
    (hok : dbOk db) (hi : i < 1344) : dbOk (dbSet db i v) := by
  have hb : i / 64 < db.length := by rw [hok.1]; omega
  refine ⟨by simp [dbSet, hok.1], fun k hk => ?_⟩
  unfold dbSet
  rw [listSet_getD db (i / 64) k _ [] hb]
  by_cases heq : i / 64 = k
  · rw [if_pos heq, List.length_set]
    exact hok.2 (i / 64) (by omega)
  · rw [if_neg heq]
    exact hok.2 k hk

private theorem dbGet_dbSet {db : List (List ℕ)} {i j v : ℕ}
    (hok : dbOk db) (hi : i < 1344) :
    dbGet (dbSet db i v) j = if j = i then v else dbGet db j := by
  have hb : i / 64 < db.length := by rw [hok.1]; omega
  have hblen : (db.getD (i / 64) []).length = 64 := hok.2 (i / 64) (by omega)
  have hm : i % 64 < (db.getD (i / 64) []).length := by rw [hblen]; omega
  unfold dbGet dbSet
  rw [listSet_getD db (i / 64) (j / 64) _ [] hb]
  by_cases hbq : i / 64 = j / 64
  · rw [if_pos hbq, listSet_getD _ (i % 64) (j % 64) v 0 hm, ← hbq]
    by_cases hmq : i % 64 = j % 64
    · have hij : j = i := by omega
      simp [hmq, hij]
    · have hij : j ≠ i := by omega
      simp [hmq, hij]
  · have hij : j ≠ i := by omega
    simp [hbq, hij]

def evenMask : ℕ := 0x555555555555555555555555555555555555555555555555555555555555555555555555555555555555555

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem evenMask_bit : ∀ u < 348, evenMask.testBit u = decide (u % 2 = 0) := by
  decide +kernel

def unitNegMask (P : ℕ) : ℕ :=
  if Nat.beq (Nat.land P evenMask) 0 then Nat.shiftRight P 1 else Nat.shiftLeft P 1

private theorem pow2_unique : ∀ (u P l : ℕ),
    Nat.land P (Nat.sub P 1) = 0 → P.testBit u = true → P.testBit l = true → l = u := by
  intro u
  induction u with
  | zero =>
    intro P l hpow hu hl
    cases l with
    | zero => rfl
    | succ l' =>
      have hP0 : P % 2 = 1 := by
        have := hu; rw [Nat.testBit_zero] at this; simpa using this
      have hsub : P - 1 = 2 * (P / 2) := by omega
      have hpow' : P &&& (P - 1) = 0 := hpow
      have htb : (P &&& (P - 1)).testBit (l' + 1) = false := by rw [hpow']; simp
      rw [Nat.testBit_and, hl, Bool.true_and, hsub, Nat.testBit_succ, Nat.mul_div_right _ (by decide)] at htb
      have hdiv : P.testBit (l' + 1) = (P / 2).testBit l' := Nat.testBit_succ P l'
      rw [hdiv] at hl
      rw [hl] at htb
      exact absurd htb (by simp)
  | succ u' ih =>
    intro P l hpow hu hl
    by_cases hP0 : P % 2 = 1
    · have hsub : P - 1 = 2 * (P / 2) := by omega
      have hpow' : P &&& (P - 1) = 0 := hpow
      have htb : (P &&& (P - 1)).testBit (u' + 1) = false := by rw [hpow']; simp
      rw [Nat.testBit_and, hu, Bool.true_and, hsub, Nat.testBit_succ, Nat.mul_div_right _ (by decide)] at htb
      have hdiv : P.testBit (u' + 1) = (P / 2).testBit u' := Nat.testBit_succ P u'
      rw [hdiv] at hu; rw [hu] at htb; exact absurd htb (by simp)
    · have hPeven : P % 2 = 0 := by omega
      have hPpos : 0 < P := by
        by_contra h0
        have : P = 0 := by omega
        subst this; simp at hu
      have hdivpos : 0 < P / 2 := by omega
      have hpow' : Nat.land (P / 2) (Nat.sub (P / 2) 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have h1 : (P / 2).testBit k = P.testBit (k + 1) := (Nat.testBit_succ P k).symm
        have hsub : (P - 1) / 2 = P / 2 - 1 := by omega
        have h2 : (P / 2 - 1).testBit k = (P - 1).testBit (k + 1) := by
          rw [← hsub]; exact (Nat.testBit_succ (P - 1) k).symm
        change ((P / 2) &&& (P / 2 - 1)).testBit k = (0 : ℕ).testBit k
        rw [Nat.testBit_and, h1, h2, ← Nat.testBit_and]
        change (Nat.land P (Nat.sub P 1)).testBit (k + 1) = (0 : ℕ).testBit k
        rw [hpow]; simp
      cases l with
      | zero =>
        rw [Nat.testBit_zero] at hl
        simp [hPeven] at hl
      | succ l' =>
        have hu' : (P / 2).testBit u' = true := by rw [← Nat.testBit_succ]; exact hu
        have hl' : (P / 2).testBit l' = true := by rw [← Nat.testBit_succ]; exact hl
        exact congrArg Nat.succ (ih (P / 2) l' hpow' hu' hl')

private theorem lt_bound_of_testBit {P u : ℕ} (hB : P < Nat.shiftLeft 1 348) (hu : P.testBit u = true) :
    u < 348 := by
  by_contra hge
  have hle : 348 ≤ u := Nat.le_of_not_lt hge
  have hpow : Nat.shiftLeft 1 348 ≤ 2 ^ u := by
    change 1 <<< 348 ≤ 2 ^ u
    rw [Nat.one_shiftLeft]
    exact Nat.pow_le_pow_right (by decide) hle
  have hPlt : P < 2 ^ u := Nat.lt_of_lt_of_le hB hpow
  have : P.testBit u = false := Nat.testBit_lt_two_pow hPlt
  rw [hu] at this; exact absurd this (by simp)

private theorem witness_U {a : ℕ → Bool} {F D : ℕ} (hF : AllFalse a F) (hD : ClauseSat a D) :
    ∃ u, (Nat.xor D (Nat.land D F)).testBit u = true ∧ litVal a u = true := by
  obtain ⟨u, huD, huv⟩ := hD
  have huF : F.testBit u = false := by
    cases hb : F.testBit u
    · rfl
    · rw [hF u hb] at huv; exact absurd huv (by simp)
  refine ⟨u, ?_, huv⟩
  change (D ^^^ (D &&& F)).testBit u = true
  rw [Nat.testBit_xor, Nat.testBit_and, huD, huF]; rfl

private theorem unitNegMask_sound {a : ℕ → Bool} {F D : ℕ}
    (hF : AllFalse a F) (hD : ClauseSat a D)
    (hpow : Nat.land (Nat.xor D (Nat.land D F)) (Nat.sub (Nat.xor D (Nat.land D F)) 1) = 0)
    (hB : Nat.xor D (Nat.land D F) < Nat.shiftLeft 1 348) :
    AllFalse a (Nat.lor F (unitNegMask (Nat.xor D (Nat.land D F)))) := by
  set P := Nat.xor D (Nat.land D F)
  obtain ⟨u, huP, huv⟩ := witness_U hF hD
  have huB : u < 348 := lt_bound_of_testBit hB huP
  have huniq : ∀ l, P.testBit l = true → l = u := fun l hl => pow2_unique u P l hpow huP hl
  intro l hl
  change (F ||| unitNegMask P).testBit l = true at hl
  rw [Nat.testBit_or, Bool.or_eq_true] at hl
  rcases hl with hlF | hlN
  · exact hF l hlF
  · unfold unitNegMask at hlN
    by_cases hzero : Nat.beq (Nat.land P evenMask) 0 = true
    · rw [if_pos hzero] at hlN
      have hland0 : P &&& evenMask = 0 := Nat.eq_of_beq_eq_true hzero
      have htb0 : (P &&& evenMask).testBit u = false := by rw [hland0]; simp
      rw [Nat.testBit_and, huP, Bool.true_and, evenMask_bit u huB] at htb0
      have hodd : u % 2 ≠ 0 := by simpa using htb0
      change (P >>> 1).testBit l = true at hlN
      rw [Nat.testBit_shiftRight] at hlN
      have hlu : l + 1 = u := huniq (l + 1) (by simpa [Nat.add_comm] using hlN)
      have hneg : neg u = l := by unfold neg; simp [hodd]; omega
      rw [← hneg, litVal_neg, huv]; rfl
    · rw [if_neg hzero] at hlN
      have hne0 : Nat.land P evenMask ≠ 0 := fun h => hzero (h ▸ Nat.beq_refl 0)
      have htb_u : (P &&& evenMask).testBit u = true := by
        by_contra hfalse
        have hfalse' : (P &&& evenMask).testBit u = false := Bool.eq_false_iff.mpr hfalse
        apply hne0
        apply Nat.eq_of_testBit_eq
        intro k
        change (P &&& evenMask).testBit k = (0 : ℕ).testBit k
        by_cases hPk : P.testBit k = true
        · have hku := huniq k hPk
          subst hku
          simpa using hfalse'
        · have hPkf : P.testBit k = false := Bool.eq_false_iff.mpr hPk
          rw [Nat.testBit_and, hPkf]; simp
      rw [Nat.testBit_and, huP, Bool.true_and, evenMask_bit u huB, decide_eq_true_eq] at htb_u
      change (P <<< 1).testBit l = true at hlN
      rw [Nat.testBit_shiftLeft] at hlN
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlN
      have hlu : l - 1 = u := huniq (l - 1) hlN.2
      have hneg : neg u = l := by unfold neg; simp [htb_u]; omega
      rw [← hneg, litVal_neg, huv]; rfl

abbrev Cont := List (List ℕ) → ℕ → Bool → ℕ → ℕ → Bool

def stop : Cont := fun _ _ _ _ _ => false

def stepHint (k : Cont) (db : List (List ℕ)) (id : ℕ) (C F : ℕ) (x : ℕ) : Bool :=
  let h := Nat.sub x 1
  if Nat.beq x 0 then false
  else if Nat.ble id h then false
  else
    let D := dbGet db h
    let P := Nat.xor D (Nat.land D F)
    if Nat.beq P 0 then
      if Nat.beq C 0 then true
      else if Nat.ble 1344 id then false
      else k (dbSet db id C) (Nat.add id 1) false 0 0
    else
      if Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 348) then
        k db id true C (Nat.lor F (unitNegMask P))
      else false

def tokenStep (k : Cont) (x : ℕ) : Cont := fun db id mode C F =>
  if mode then stepHint k db id C F x
  else if Nat.beq x 0 then k db id true C C
  else k db id false (setBit C (Nat.sub x 1)) F

def runWord (W M : ℕ) (k : Cont) : ℕ → ℕ → Cont
  | 0, _ => k
  | fuel + 1, w => fun db id mode C F =>
    if Nat.beq w 1 then k db id mode C F
    else tokenStep (runWord W M k fuel (Nat.shiftRight w W)) (Nat.land w M) db id mode C F

def runWords (W M fuelW : ℕ) (k : Cont) : List ℕ → Cont
  | [] => k
  | w :: ws => runWord W M (runWords W M fuelW k ws) fuelW w

private def Good (a : ℕ → Bool) (k : Cont) : Prop :=
  ∀ db id mode C F, dbOk db → (∀ i < id, ClauseSat a (dbGet db i)) →
    (mode = true → (∀ l, C.testBit l = true → litVal a l = false) → AllFalse a F) →
    k db id mode C F = true → False

private theorem stop_good (a : ℕ → Bool) : Good a stop := by
  intro _ _ _ _ _ _ _ _ h
  simp [stop] at h

private theorem tokenStep_good (a : ℕ → Bool) {k : Cont} (hk : Good a k) (x : ℕ) :
    Good a (tokenStep k x) := by
  intro db id mode C F hok hdb hinv h
  cases mode with
  | false =>
    unfold tokenStep at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hx : Nat.beq x 0 = true
    · rw [if_pos hx] at h
      exact hk db id true C C hok hdb (fun _ hC => hC) h
    · rw [if_neg hx] at h
      exact hk db id false (setBit C (Nat.sub x 1)) F hok hdb (by simp) h
  | true =>
    unfold tokenStep stepHint at h
    simp only [↓reduceIte] at h
    by_cases hx0 : Nat.beq x 0 = true
    · rw [if_pos hx0] at h; simp at h
    · rw [if_neg hx0] at h
      by_cases hid : Nat.ble id (Nat.sub x 1) = true
      · rw [if_pos hid] at h; simp at h
      · rw [if_neg hid] at h
        have hlt : Nat.sub x 1 < id := by
          by_contra hge
          exact hid (Nat.ble_eq.mpr (Nat.le_of_not_lt hge))
        have hD : ClauseSat a (dbGet db (Nat.sub x 1)) := hdb _ hlt
        set D := dbGet db (Nat.sub x 1)
        set P := Nat.xor D (Nat.land D F)
        by_cases hP0 : Nat.beq P 0 = true
        · rw [if_pos hP0] at h
          have hPe : P = 0 := Nat.eq_of_beq_eq_true hP0
          have hCsat : ClauseSat a C := by
            by_contra hnot
            have hCfalse : ∀ l, C.testBit l = true → litVal a l = false := by
              intro l hl
              cases hv : litVal a l with
              | false => rfl
              | true => exact absurd ⟨l, hl, hv⟩ hnot
            have hF := hinv rfl hCfalse
            obtain ⟨u, huP, _⟩ := witness_U hF hD
            change P.testBit u = true at huP
            rw [hPe] at huP; simp at huP
          by_cases hC0 : Nat.beq C 0 = true
          · have hCe : C = 0 := Nat.eq_of_beq_eq_true hC0
            obtain ⟨l, hl, _⟩ := hCsat
            rw [hCe] at hl; simp at hl
          · rw [if_neg hC0] at h
            by_cases hcap : Nat.ble 1344 id = true
            · rw [if_pos hcap] at h; simp at h
            · rw [if_neg hcap] at h
              have hidcap : id < 1344 := by
                by_contra hge
                exact hcap (Nat.ble_eq.mpr (Nat.le_of_not_lt hge))
              have hok' := dbSet_ok (v := C) hok hidcap
              have hdb' : ∀ i < Nat.add id 1, ClauseSat a (dbGet (dbSet db id C) i) := by
                intro i hi
                change i < id + 1 at hi
                rw [dbGet_dbSet hok hidcap]
                by_cases hieq : i = id
                · rw [if_pos hieq]; exact hCsat
                · rw [if_neg hieq]; exact hdb i (by omega)
              exact hk (dbSet db id C) (Nat.add id 1) false 0 0 hok' hdb' (by simp) h
        · rw [if_neg hP0] at h
          by_cases hunit : (Nat.beq (Nat.land P (Nat.sub P 1)) 0 && Nat.ble (Nat.add P 1) (Nat.shiftLeft 1 348)) = true
          · rw [if_pos hunit] at h
            simp only [Bool.and_eq_true] at hunit
            have hpow : Nat.land P (Nat.sub P 1) = 0 := Nat.eq_of_beq_eq_true hunit.1
            have hB : P < Nat.shiftLeft 1 348 := by
              have hle := Nat.ble_eq.mp hunit.2
              change P + 1 ≤ Nat.shiftLeft 1 348 at hle
              omega
            refine hk db id true C (Nat.lor F (unitNegMask P)) hok hdb (fun _ hC => ?_) h
            exact unitNegMask_sound (hinv rfl hC) hD hpow hB
          · rw [if_neg hunit] at h; simp at h

private theorem runWord_good (a : ℕ → Bool) (W M : ℕ) {k : Cont} (hk : Good a k) :
    ∀ fuel w, Good a (runWord W M k fuel w)
  | 0, _ => hk
  | fuel + 1, w => by
    intro db id mode C F hok hdb hinv h
    unfold runWord at h
    by_cases hw : Nat.beq w 1 = true
    · rw [if_pos hw] at h
      exact hk db id mode C F hok hdb hinv h
    · rw [if_neg hw] at h
      exact tokenStep_good a (runWord_good a W M hk fuel (Nat.shiftRight w W)) (Nat.land w M)
        db id mode C F hok hdb hinv h

private theorem runWords_good (a : ℕ → Bool) (W M fuelW : ℕ) {k : Cont} (hk : Good a k) :
    ∀ ws, Good a (runWords W M fuelW k ws)
  | [] => hk
  | w :: ws => runWord_good a W M (runWords_good a W M fuelW hk ws) fuelW w

def initDb (cs : List ℕ) : List (List ℕ) :=
  (List.range 21).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))

private theorem initDb_ok (cs : List ℕ) : dbOk (initDb cs) := by
  refine ⟨by simp [initDb], fun k hk => ?_⟩
  unfold initDb
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp

private theorem initDb_get (cs : List ℕ) {i : ℕ} (hi : i < 1344) :
    dbGet (initDb cs) i = cs.getD i 0 := by
  have hb : i / 64 < 21 := by omega
  have hm : i % 64 < 64 := by omega
  unfold dbGet initDb
  have h1 : ((List.range 21).map (fun b => (List.range 64).map (fun j => cs.getD (b * 64 + j) 0))).getD (i / 64) [] =
      (List.range 64).map (fun j => cs.getD ((i / 64) * 64 + j) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]
    rfl
  rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  simp [Nat.mul_comm, Nat.div_add_mod]

private theorem checkWords_sound (a : ℕ → Bool) (cs : List ℕ) (ws : List ℕ)
    (hdb : ∀ i < cs.length, ClauseSat a (cs.getD i 0))
    (hlen : cs.length ≤ 1344)
    (hchk : runWords 11 2047 64 stop ws (initDb cs) cs.length false 0 0 = true) : False :=
  runWords_good a 11 2047 64 (stop_good a) ws (initDb cs) cs.length false 0 0
    (initDb_ok cs) (fun i hi => by rw [initDb_get cs (by omega)]; exact hdb i hi) (by simp) hchk

set_option maxRecDepth 16384 in
def proofWords : List ℕ := [
0x10565d4190d401e3642f0002884ec948ff17a15c1b80319e63c0014e19863c0013619263c0011e18c63c000fa18663c000f418063c000ac17a63c000a017463c0008e16e63c0006a14463c000400e2638000ec0dc638000e0,
0x103c010a106a0484b80d1650b00d8018d70be1500780a2003581e8320025cc2c841056080bc14b11a2404f92632e648cb193334644cc99500050c9f1292463fc710c917a15c1b82e0060282a03d0060042c84104052c1a976,
0x1334654001231c4350648b10da05c141682540940c96a256644001341ba24c149191ca05c081171c209c5200b2422a41893a03a268048950243c40c92b0685b012968050374b91330440c00d9451f63d47901f0264f433063,
0x11922f42b83705c0240505409200c0105c0a0000a00370220241491b1c605c081171c209c5300b23e29c1893c03a260048970243bc0c92d0686786f93104406ca18f71e807c0993f0cc18c0f0042801a04f92632e648cb193,
0x10ec0fc030010f41100010a0920840286133e03c7f0d40004a0918e21a8324588570344c02b0240065942e83634067c3080f1fc350191750b60ac101762920d4ce99c30c5f42282f05a62cbf88d120000a31232324347f8e2,
0x12e44cc1801b1f63d47909f24c65cc9196326668ca191332654001231c41b8191862ea0bc159882ec0d4be82d34668812130034158019650ba0d8d014b0b610c3e88000050c9191921a3fc710c91802c44c85704c0840480d,
0x111a000a1939246464868ff1c43245e8700ae0b81302101a0d4ce97d08a000a193925248c860ff1c43245e85706e0b8149191ca05c081171c209c5200b2422a41893a03a268048950243c40c92b1b40d00c16c248094b4028,
0x12e60d41918930c0bcbc82c2003e8099a7292164101a411a240d280028648c8c90d20a3fc710c917a15c17026042024121650d40d8020d70be03c6b03230a4b81781a3121601a80333a1501e00a07a68c169a61fe18c3e880,
0x1026190d48d40be03cb30d90bc6a0ac9560f008cc69812c6200481a5000528918ff1c43345e85705c0980484505a004d183d014150018590821f44000021a2f0130210221a41200433e694001231c435c648b102e04c15978,
0x10ba000a10d31320440d1300ac090019650ba0d86c80f344350468900004fc941231c43242b82e0220d4c497e2ec0bcd082b30e5d4c580028c4b0918ff1c43245e85706e0b80497d05a0d4d194b086080d51760565d4190ff,
0x106a5f4c502d342118009490820f01000a0b6154d79ac2fe0dcb1156000524918ff1c43405e85706e0b80485f35203cb30d906c6b8cf8640263fc191ad340234481a50004ac918e219215c1b82e0220240d1300ac09001965,
0x124641c7f8e21922f42b82e04c08c0497905e0b0c60f906e04cd61872006940014925848c838ff1c43245e85706e0b8049a13140dc1a9802fa0b43d0060ea034230400fa2000014927248c7f8e21922f42b82e04c08c04806,
0x10c635c2f81301e4006b03230c5cc1782b316628bc03706a600be82d0f40183a80d08c100009490824b81e0200340282f05b0b01543e8800005247f8bd1321b42b826046048d88012921041e02001416c2a9af3641f400149,
0x10be0009f8990ae050088040d217c1200f2cc3641b1ae2800789f86703e6d4d01b42886ccb015a0f208cd81ab34a1f44689000048c7f8e219a2f43085705c098048111da3a01981e28c4f40013116c2c4308240d459402036,
0x10c2010db9a00fa000949151fe2f44c85704c0840a8110121ec169aa0405fcbf14b06e0d4c61892ec0bc159872ea0c86a00f0c2010db9793400b0da1632b41e43e8002524147f8d217a2643685704c054048361b26b807868,
0x1056614b98002724a08c8ff0485943503600835c2f80f1ac0c8b982b2f00d4be82d2924b83e0200346d02f05b0b06e4c597f06e000a49472523fc5e8990da15c1302102a024d50202fc52c1a9892ec0bc159872ea0c86a00f,
0x112e0a80494c136084a812036c4984f8262de5504008d32a650cd197326660c80002a03fc668bd0c215c17026012090b286a06c0106b85f01e358191bb2924b81001a0bc16c2c0002524647f8bd13215c0a81206a624bc02f,
0x119a2f44b0610ae0b8130093461e01682330258c0014a216334248052fa0b41a9a329610c101883546e4de18d3026e8b10780466e07f8f90c604c7901b26609c708101b4060920f733c0d07292d0520648c9161de05c0911e,
0x11a42f44c8710da15c1300935c5001b01e1b24fc0781f1a819819004200190481b711a0009f92916a1c82b82e0220a0b91680600947d8f5322664000dd0dc0844e9500126d84f89504c048938f12a40e0de99032666c000ff,
0x127e4a46e8cd0c21802b82e02209c8b8a602e02c8f8a7324000910e51120244e098042074a893c32c000930c106a040718e105209c8d91832e0007288a0be064959290680a0b6169334644000de12a6e07c863026000948ff,
0x1320654cd8002924a47f8cd17a1842b82e04c0440482a29c470108172a0480cc000248304449ba2c41e01186338404c001492523fc668bd1321c43685704c024119562c0088da94338204c7b0252440606f8dc120700ca000,
0x11fe334600bd0c215c170260125981b02435c0009f8d51a6264088a038a098189b6392718a903837a640cd8001fe394668bd1121842b82e04c024501c504c0c4db1c938c7109881b1e8720e388d2a40e0de9c03866fcd007d,
0x13401f44008d120700e19bf082164ca8001fe3345e8bc0c215c17026022024119562c0088da94303e4fc0f14039837ce21cb2621a43301b0083d0320131fe728df17d36e0d4d014b0b610c3e88011a240e01c337e65400139,
0x10da15c1301206a5f4c502d05e5fcbc837058588ac8230f26d00014927245c869071fe3345e8990da15c13012046558b002236a50c0f93f1be078e2140396730988690cc06c020f40c804c7f9ca37c1140083d014150db803,
0x1026744230010780282a9ce082080e687d11a700e19bf0004e47f8cd17a1842b82e04c024c51bb06a0c8c49863a04007d0002724347f8cd17a2643906d0ae0980902c2f25641782331a58ce780027245c869071fe3345e899,
0x131070ce71d33a46fc4008d0003fc668bd0c215c17026022024119562c0088da94303e4fc6f81e388500e59cc2621a43301b0083d03209036e6803e85b040524e908d32a0007f8cd17a1c83085705c0980498d3787207f863,
0x10c215c1b82e022024501c504c0c4d79c9320000959211923044485706e0b8088090243bc4b8190124984f8262de0e0a909b326640cd800184254078d40c20c8020ff0c6000958700ae04c3d9be3727207f86302610ce0020,
0x134a27c4a826024368938f10304cce192403670079197330640c999432a0003719e24c0d01312d24e758eb9c638837c11156046580da94303e4fc0f1403984c4348660360107b8f40c8240db9a011a668c81950004ac66872,
0x114e1dc3082e04c044048133b0754ed1b711a6803e9d9000334538770c215c170260220240a10720a0acea135038344079751ac000960cd14e1dc3085705c098088090203947082904e4648b01723c0a8a602113a54090009,
0x12fe1e81698d2fa6ec1a8322f05d4159340ea070068d51a4118201d2002524208202104140a1010780680505b0b0154ee04b11a0580413922a4304a07d10020c0015619a1841582600414826836038360691db3401f4000cd,
0x12c41e0119de1f204cc39000645d8b982b210414401d90004a4808cd0ec0980882f3166241b8353025f8001472724648707b05a6a81017f2fc52c1b8353186241797905858cad000272464828d217a098088232c41e41b806,
0x13145f81a977056614b98323c26f8228012921041e8200141682a0030ac068831030287803e8800004a4808cd1321cc130113be6a8b10780467787c81330e400a49d90004b0668bd1780980897d05a0d4d194b086080d51df,
0x132e650cd1900003084485d2127880a101034000948cd1362643a8260220e49b9140380582784c0005545287f0180082804806c0282f0553c44d82781c26e4281c89311a1f4690d51b0000aa8cd0b00b8130373185fc1782d,
0x104e05c521190160a4548e51c40c40813a1b40740c09a248024cf095068048968f13927984f92632465ccb19433464c000e212c2242e80b1522901882724045c0b919052394710101b40609219e24c0d01312d24e758a7992,
0x11c60a81492123c46cf4997330650c999032c0006d85d1b80400c0e024471812831386714938a004c7a0e49e6328640000db112174e30e0062040e28dc12e060091221de0940c9c33ce498e49e632864c000e21b62242e917,
0x10041702807d3c820c001552804a4668a5136098f50de04455c1195f066518a18ee1ec07c0881327c39c3386403c010a00683b20006a0cd1661840a8312a04e81081d13a2680489f12a098091271e270c129220303700814c,
0x13aa730db92e34006827102038050ba9362124289b9d90005488109b0ae0dc0881c26e4d81c9e0216794978242cc1781b1ec3d6244470083c63606a8d20c0774000cd0c2160158260384dc9b0393c042cf285700615405048,
0x105862cbc82f3145f81a976056618ba0002764a88390119a124018640267bc7f92e3c4068ec80027e4046689b1321cc2b8260220706984e01e6806b80028028c2b8370221a4021cc36e0009f8d313215c0b8110c801009869,
0x11002384890a26e7640015219a1842b83004c0447d0133e43fcec8002764a8808cd09200c020630be04c079001ac7640012c0ae05c0e1351a60ac079731a80009410114615c068750800180087a0880b4c00372c61e411959,
0x120a4080a1782127cc2d83c0141543e9d90004a0668a30e615c13012048594f58360c635c3501301e7d0800d63b2000a192c19a2cc308573d60903186a0267d0800323ea7cca50420404182c8140064bc810573e27c0f707d,
0x13ea4240a1f91f404cc31741fe0c8fc1f70780282f05b0aa7d89b90a0fa200489d9000548668610ae0c0130463a2004a48410404148105b0780282a87d3b20007f8cd0ec1c82b826024740c497b08c0d4dd80129210410108,
0x10ea0b406846080004208201f45f4a50133ea618ea8320be7cc079361a6070268020900f0fb80a0bc16c2a9d9000334598a50c215c2483702402c1798d2f20dc161622b208c3c8062fe1e83a82d01a11820001082080be94a,
0x120c050fe9740fa2000012a19a2944d8750ae0980880b06c3642880f0043442685c03800c9b057056068839010003fc5289b0e815c0880b0141501e803002164208001780dc0880305e634bc837058588ac8230f2018bf87a,
0x11321cc2b82609a0080e05106c3646980f1a80c8ff92f3d8794ff1fb3c84e0858393f42444707d10020c0015519a1842b83004c7ac120630d404cfa1003b2000960d519a2cc308573ea528210200b200c2b9f13e04d015909,
0x1120764000cd16628c398610ae0b81314a3a67d484848078050051f90aa1f4401740263fcec800254334398610ae0b8130120bc788fb9750640009492719a2cc4c8730c215c130361b27c0d700f3f03503e80025034c668a3,
0x1046580da94303e198988040366dc7b8f40c87c009a031fe1f44689027e5090219a320654ec800254334518730c215c1702614071413031352724c800024235c648c11622240b8133de7c1018640263fd012012800783e88d,
0x10004fc5285a0160d86b96501e0906b12e064068fc05e0b081d031424084dc85039126234042003da774000cd0c20ac1304e0387709b1093c42340012919a28c3986105c0980899e24c0d01312d24e759029c638837c11156,
0x141020c000cd0c211c1300f1a8824191ec3fc828fd9ff0fa200a081e11e42c9c0391248200015519a2cc3085704c02c1597426c0c80e0d41a203d0496420e0900a130206000958d514a2703a8570160082884d06c0706c8d3,
0x104c0d8f6166260090a081e27e07c340650083606a8d20c0000aa8cd16e2bc2c02602e378111ea2863d80f8130ce190ec8001962dc0c0363d8598980243d63606a8604164e0a083903c454260e802c044570ab01824847889,
0x12141341c8020ba4e09a84e06c8243e8803e8364ec8002aa4fc698cd1361682b82604605c059f529410810106028164811ee0067bc850002a44fc950d319a26c2b84906e05c0880f3dc7ccfc07d214000a912819a28c4d857,
0x104c08c0590b0727f89b8553d80700504e09000828211260090a081e27e34c0f80f0d01942f87d41c000aa8cd16e2bc1302302e050058060f41d41680d08c100008410405f4a51f52120f00a00a3f216c2aa100263fc1920f,
0x10f41d41680d08c100008410405f4a51f52120f00a00a3f216c2a87d1005d00012a19a1cc3905704c08c090060f41d41680d08c100008410405f4a51f526c070268020900f00505b0aa7f89c10b0fa200001542543344d857,
0x1164610ec8002b8334132093d8000aa92919a2944d85a04c02d051382160e44900811c000aa92b1aa2702b82d0167d4a50420404182c8140064082b9f13e07b90a1372140e50987d100000aa92a19a26c3905704c08c05806,
0x1002154f700a08e0082704c0387cc0b1372261f8420d301e3500015225026c2b82841e1341c8022701390b80f1a80c90aa160261a4ea8044247d10720d28e0ccb01570f24542602302c5705708a05c030760e91cc2a906083,
0x10ea12c1c82302408c3c16300c86c3d000276454850cd046080a484206a004bf0460004ec870bf0020bcc618a06e0d4bf97c0005249d9152140183d87405a034be0460800d40094a084080820142f04240010217e1d425823,
0x110203c6a0002aa4a06689b0ae0a01180d0e8100030010f611416a1d4385dc2082b040424830142020682d0572e66140012819a26c3a84b046040068740800180087b08a0b50ea1c2ee0ad0d03b01416c2a97330a000940cd,
0x128e3b07481f0224fc7406503c010a08690485901b05d0068845580c11e224041381262c8c207e00e860440d9000570aa0d719a168178170221250480a0b814c000a50b40e4070494120282e05300687d0f1382160e50c87e,
0x14406dc1b0320083646b0610005549f92919a1682b8280460540880b3b011c550020181382608a038058041372262481ca222602382c2201a603c6a0322001905908400e860440002b8554948cd0e415c118232c05701982e,
0x101e890280470044d4270631f22488504c02c44c420002aa5489491319a2983805705008c0895a0460b03c17900c8743d000276428828cd0460b43d1df00c5883c0232b40b0bc82f3125f40013c272464828cd04685846965,
0x10ac0009f93b2522ec4c8980e615c1b811006244ff80825e2340012c19a2683085705608cab95c41a0b89f0e903c7aca00910480209788d03440c2b0140064142d0203f811416a262fc52c1aa252ec0acc39750d47540205f,
0x100c62017a253120009e11920a33411814210418158202ec524ef82d08a10800147232424808730080d4bb14b0560808410502840c0d2290820ec0080027e4ec949011321cc2b81100a00c0a10820c670100360b46b80192e,
0x11d23980422811a8a91722d44c8b0c380406435c2f9f301e4d86981c44e4dc8509210218c7c8002aa5489491319a1c02b828046044c403505e5f8c602d4561140013b232424808730080183d87405a0342304000042425823,
0x11127fd140e905c57011a30280090351d500817c07a210064bc2b8b23081f803a1811018c0015c19a2944d0700ae0b40880c156224088081d83a04883303c51c9f20d2c055c000d215e11c168182ae8341193e2b807817091,
0x12020c80d22011c0211922d1d21e8170062c45703c0b210218c7ca3127024c1ca2f00e8604418402688cec8002b8554948d019a15c118112820900f1eb1d0044980ab0340304788c112000668990c211c16015156044060e8,
0x111e0209808e46808d19a3127024c1ca2f16461003a1811018c7c8134467640015c2aa4a4668570460451522d45c8986ba2c01e61cba8d62020c80d220102000aa92920a3344d8990ae0a01181145435d15a2c01e61cba8d6,
0x1072038039020348782c0002503344b84b07208c0901521c2cc1180d0f21d8000cd0fa12c120450020b516a1c44c8b0c38320768800505b0b01551a8f902688c3f08100e860441d9000570aa92919a15c1180f0be88802230,
0x10102ac4500c15a1280b1151288d8591840fc2111b88100e86044112000570948cd0ae090b213006c0682e8570068e51c0d901e350191ff282078740110004a4668af12e18c308570960e4118070041242700a44214c0005a,
0x106608ca395c03e0b89f8651d83a40f0044645043488f0480209808e1646100015c1a63344e09905a05c0f93f0ca078021410d2090b213006c0682e8570068e46c80f470350191473e80cd18160046570170ec1d28e84788c,
0x1038138011150980591e9640a00d82e85710801d0c0882e8190098ff47634c6c9d90005706685a0ae0440802b2684240e01427042c1c8940104044601a4782280611315a2c8ba0640263fcec8002b84a8698cd14e26440160,
0x10944e0270360148e51085c0b21582980347c3645907e10801d0c08820004c7fa3b3b2000ae0cd0b415c0883e3ea004a50420404180a1023dc068850002a44a8668bb13625c2b837022014fe81447842c499090720ac9b934,
0x1154078060901144c40d8f43ac9047b866280090348040c8654000d719a1c82382e0264e01c81c12413c0421611c000aa92b1aa28c4e05705a6789303404c4b49399a3200006e896154030ec08a42c8fc1c91502c5942483d,
0x10480acb313606c0702884e2e8400348040c804c7f9d90005549f92a19a28c2b84707204c0880a0041382501c02c4e48a8002ac28c4080b006174298360141482480027e0e40880c40a718e20df0445581196036a50c0f93f,
0x102202c0282020c051239363fa070ba0002543345d8a514626c3a85702202c0292e0347bc0013f1362642b8170220f8fa8012941080012a2023345f00507c7d40094a0840f41000a20c164298140064082b81a4844b883a43,
0x10ac12c2382300e00521a422609281e80a08e009232454881a4020d71a217c07a401641f842007430220321000263fd1d9d9000570668570224e01ca4947e1642b00320415d240640263fcec8002aa4fc950cd14626c2b837,
0x12680ac0e21a27042c001541fe2fc5384b046004159074340508101a118020860940005587f8bf13612c168230020ac83a1a0284080d08c0104304a08a0720309c11315a0700b04f098008288361ae344001431fe2fc4d881,
0x1010228060ad02c4544200743022059094000570ab0cd1320305688a02c9348a83949e9386980f49811c1d80a0bc16c2c0554965d11d8b20fc2111b88100e86044112000570668570041382601c02c4dc898002a429c40807,
0x13081f84223710201d0c0882241806a8d84a0000ae15619a8b5130011f210809977040401268320b61610f0030a60ec82014218764001562523343a84b0720e01682301e1a11e00446008cae02e1d28c80d1840c09404608f,
0x125234c6689a0960e41180c156224088081d0244f58e905c57011a30008500340b2308181280002b83506682d1d07ac088e905c57011a300081a01216606c17001855014948979020ae94447808156228060ad02c4544a0b2,
0x12aa4a4668810e612c1c82302401c00a2d45c899160f902661c800324348782d83b014154ec8002523343a8730960e4118120021151682d44c871160f902661c8003b0640290f05b0aa00c2e0362cc090979020ae76400141,
0x14302200015c19a27016841040004a5a2d06a8b91322c1f204cc39000645d8b982b26c93c1c90b210764001552523345e8810ec1cc2582300e00516a2e44c8b07c81330e400191730564d9278392164212b03b014154ec800,
0x10b4764001552523345289b1021cc2583904604000a2d45c899160f902661c8003221287c2082020c0502d1d90004a46689b0ea1cc25823020570170231d28c11908f0108f0470b23081812aa541b0355282372242043f007,
0x1000554a092919a2043984b07208c0905006c95c2f0034b64042b01a4b29552a07e1088dc40807430220890d21aa361282530005706682d04052cfe03545c899160f902661c800322ec5cc159360aa0700504d08e9608425a,
0x10384dc850391262352e2531b03546925046e2104087e00e860441123b2000ae0cd04052cfe03545c899160f902661c800322ec5cc2382b4b04200a1034b6168ec8002aa4a4808cd14a2043984b07208c088100a00d92b85e,
0x1044378a29ea03e3d8a381336a0cc800ee064044b98aa056030840901140500410311c2c8aa95e1d40b8ada5f3087640015c2524044e0730563e51601330e400190352ec5cca582b040420828142060682c8560069792e936,
0x100a4d80e26026e2481c90b02840c0d2611a41812f8560b2000ae15525242c6b8730b00380282f3186201b8352f6604bf02c05a3e422013002190a504200808034106048050979022b0584ec80021635c670bb1341cc0a805,
0x12164044083b004044740aa03c0304808a0102481c9402160900a130206238590ea05c56d2f984000570aa8d51381cc1c90b12405130103034984318132ea400190d401e988b30d94be1582c9d9000570aa94425242c3980e,
0x100c044770e6066078a393e03e514a1022048378340653d47547b1552bc3a81715b4be6106c165000570a112b0e07cc2683200461c2602f02c630c408306e0d4039812fc1f81680a0880ec441614be1446c0002b85089d929,
0x14cc5612f9d9000570a112b25242c3c02d30086c1b98d05e5e8160fa026998c28322ee5d06b02b01e4d06881c2700e52784f00411c050840fc01c4000d08c1001e8882b05845a01521a97c891092181446c1d9000570a1078,
0x100616410042078005349762680acba2681104188490c0a2175338002b85089590b0f00d4bf14a05a080220410004e4858bf0048713282d2281250d839004634bb93709a0bc159f330a5cc19106212430288d82f40b07d013,
0x10029b06880f30e3593526b4ce3602e8511105852f906218000ae1420f06301b82f30262016a69088000a29192162fc0100d0ec0f8030010f61143b8b402a4352f912000570860050724e12781c10813c038020fa11c05055,
0x106c5902f0240064bc2b81a118020a10910005045a09b05a034199471dc07c0893d1cc5787502e2b697cc20002b82e45800f1ae3481b01c0a413c001411461640603927093c0e08409e01c0107d08e0282a8030b20802103c,
0x124c3bc1301214025cc81930002541b0040d41941201f2824f80f26f28a0886f1ea1ec18caaa5f000570698b30e00305508a0229c0740b21d40b8ada5f30840d368002b82d03c00d0061782b836034590970002823504d80d,
0x10140e42a9384ec0706980f0a035c0015528028c2b8390520bcc518506a0c8bb9740004e495917200211278070721f49c1f00381406980f1ae000aa94014615c14811062724e31310363d0e2a743ac9047b99500022439019,
0x101a1182003d1105605a01521a97c89103212431369d90005708587800c15d240030bc0d93c0d50645cc9a02b4ee5e8161001f419009a734e49c4a48590401081e0882b097c81906212431369d90005703c00400e2103ea4f,
0x10760053d0882b05852f90320c4248626d4f27640015c2161e01206825e0100d0600ac03c019661b2178001441361540b80f0ae9200185e06c9e06a8322e64d015a772f40b0800fa0c804d39a724e214c0507e00e5f04002d,
0x10c804d39a724e214c0507e00e2000698d0800f41ba6b3009f13690c21240c441582c22d00a90d4be448ec8002b81e0419e400e0083f0480141540185c0a00d93d8641a804c190f92e84d41602b0b461cbd9760409b134841,
0x14fa1482f0d92cc190800002b85109507248a9085708a0189f8470b21d40b8ada5f308000ae12b1aa2bc5189c0ae02c0f0e8120044040aa112000578630880bc2ba480061781b2782680ac6aa77064620c282f2f40b0800fa,
0x12aa97d3e8521b2598ca8002b85103900c15a2280b00822a250258390044dc2681c26c0ac859080003f45287608e0ac0580c15c9f9228940724e0fe90a0284092427f280090348041ae3442f80f2e8354590ea05c56d2f984,
0x12961081a8012f81101698106e630c480028a460858bb00a0082684b0380589c91515a0e4060931140204701a2144040a28111e078a092f27e0900f8680ca0106906001e5cc6a032500510110df3884c40da752003d0320b2,
0x1224000ae03700c01c4007e01a0282003d50841c2c85302800c810571102d00a90d4be4493e85e026a08ec8002b85104d0010849b01014b06a5dc15975064620c282f5069acb08ff2f60b07c9584be000ae0fd1761c002820,
0x120e9f4ba8322e63fc09a823b2000ae1441fc27122a6326841d4226b50c2b80627e11c0682c8560a62c87502e2b6610290ff4de514110de3d43d809a822aa97d429d9000570a200e00e2003f00d0141001e88816805486a5f,
0x1292410001292323f45e0770182293f2701229cd388b21d40b8ad9844de514110de3d43d809a822aa97c2e80350e178ec8002b85104da4515c0e4060924fc980470b21d40b8ad9840a49bca28221bc7a87b1554be4d085814,
0x10344042c0140064142d05308e08143043508a28bd82c1fe3e4ac25f4fa000ae0fd0e09cd38271000570a089b0e00b4068435080814528851216801a872f60b07f8f9026a082f1584be9f4ec8002b8510ba8320566ec84014,
0x10fa11c1d8882c29f48017a0583e809a8d2b097cec8002b83f45f89b0700b40482b2f09dc1a98851c870001452764ac8b8fd17e004169804360dcc682f0005149d91722a4340e1351a20ac0784f2ea358012661b01454608d,
0x109a0e4011150980594890a02852882820106104038010fc0f13580a50ca40288881649f42a85b000570a10fd1360b4090081282241c80c2282b80015110411c168081282301c81a2164080a10404052947a4f10813c03802,
0x10560800d10b210414810145261401b2921109f54585b0005707e89b05a0480b08309801c0107e0900281da8f294a441010a208220591612005e8160fa026a34ac25f0aa16cec8002b83f43a02d02401cba2650564d80e138,
0x114e2042382b00e4541c81649e2100387d08ea549b041056080841050284045681a01824c4688a52816c2a8881649f40015c1fa26c0903c002029430002b80ec1b8010020f1432785203482581c49e4dc1c8940104d82088c,
0x152c2205927d51640009a8d3b2000ae0fd13601c4187e02c9102600027e204148110181f4039a010812d4b93605642c840140a0404460360341742b8881649f545a960005707e89b0200305688a02c0208a89407293c00153,
0x10005707e8810041454c836110a2c0015c27e204088072800913f9651b0a641b05009a22145900026a342c1305347640015c1fa204040321a85d0079fd4124e01ca4509a0094ca912140506c0512042341b01a0b815801a98,
0x101801c57084096a7447058534220590ea05c56d2f984516000ae0fd4c04286a83901e4e49b0d352e24c0408f03c4fc0f865008504348242c835d4e29b164190a20221be7109881b1e89d409a8d2aa97c2c08e260a68ec995,
0x10fa030038ae10812c440b21d40b8ada5f3085cc8101420ea793e9d90005704126952a16c2a97653c9ad430002b80dc0908e4fc068a012e1d40b8ada5f3084080a10753c9f40015c1a8110b29cc11a0d8a00083409f84487d,
0x1038354691342e642c0a10753c9f42e0365167640015c2821601690006404c6aa7301e3a06981152e2a8448b21d40b8ada5f3085cc8581420ea793eaa13b2000ae0d30aa110038d53de6801906454040009a7353e3a0088aa,
0x11be4fc329c403c010989410d206c122751e84c00981a1fe23c460320103583089401e9e15188a018a882a0031ae1702803635c220591554bea2c9a17320405083a9e4fa654ec8002b834c08a60518248098392004e49b032,
0x10e618c25839024228062a35449e06b8360a20089c84f0fca5c0392e1181f42381a54016152aa12164080a13420ea7945a7d1642200015c4c8914b2a9906c068b212e5482214593420405083a9e4faa840015c0225101101f,
0x10241e411a5d000554a092919e334408730960e4090794ba08caf15c0660b8770eb0223980f14727c000aa94125243c5c0b31021cc3184b072048088ec1d60cc1715f2b808c3ca5d2aa088a4145000554a092921e3245d081,
0x10141382405506c1783514254c000aa9411b028c4087308e0a40900a07244c498160102bc458002aa2042402b2f4a3c161612b0aa4bb82b2e60c8800fa0263d8f51561bc16c1d80a0aa764001552824a4808ca1021cc25839,
0x1074218ecaa60004ac7f8b31462643085704c048989c40369d47a1950001c82f93852e07027802558aac280360bc230808002aa5046c0a31302041481203ea9d540ab018aa8c10b00741944388100801c9b0d50c01f40e278,
0x155e4d4690d60389b8278070042b84204b55a508280360bc2300d058000554a08d814626414812028414849bc3e65ec1902c1fe3e409aae1be088a206603e5209e83303c3b4738111d60b8af15b2b05550408c2020682c183,
0x126a3486b901034160ec8002aa500698b114c28c4c82902a048de1052f6050161092b07cd008321fe3e48081a0b0000958ff1a628c4c8700ae0980a8121ccabc0f0002563fc598b11462642b8260240204808b03c030730aa,
0x101e0089b0d309e071599410d2091580550a01706b8360bc2308081a0b0a980015528234c51899052048e894a2ec7d41587c2128500a0323f283caa8221beab809ab228807c9fab10ca200020071ac1843f03c07203d3c138,
0x100034c5b0b302a740ec80027245c869071fe3345e8990ae098091c83b2000a49291fe3345e8990e215c13009074a98001592ae04cec8000e21bc0f93d55007953a70156228061821600e95508710201c3eaab01435425848,
0x10141200105006c17827855156440c12b6162000a09291742a039846024044760eb0660b8af95c1566095b0b10004c46804654eaa89b13909012c0105006c178278002824a4878ba1501cc3184b024090a086a03c0109e865,
0x103eaf15c982220ad9380b1156228060ad02caac258480041401b0d81aa1802c05e09e4e42b08c2024b8000a813020c2c0122ee0ad479732f40c8161001f4ad47b1ea1bc088b09582aa08d5d90f02a2d15d14828a16c9b03b,
0x11d20f0050550004e48b91020e2cc5285706e0480581521e2cc119fb2b60b8c19111d6ad8088b0154030458082ac39c4802203c50c9e8001962d8598a50ae1141b82b02402caf023066aec7710f022054730b403caa0a393e,
0x10240b8c18eb56c044580aa018b040010f16618c2282b03c398480110102b04580016618c2402b0223b07583305c57cae00026243c6806305a5fcbe83706a634c502f2f20b0b115904643c230150024445983e56c7ecc115b,
0x10580f8b11593f608caf15d1cc0cc1701e1da3a873ac257e5200fabe2ec37c15aae1f4618ba2b5064198318ae0787d0020160145083504a08e090011650a20d86b85f3e603d5e92e1181542f04f1a64d80e00014a28c4c083,
0x10ccad4c31740087541905f3e87cc078d80780d80505008e0082581615a0303508b048020a013d11e078768ea1ce2ac2a85e09e34c9b01c11a4bc0d2c30b0000598a514620c320610240b4bf97d06e0d4c698a05e118bc801,
0x11f40ad5a9862e87541905f3e87cc078d806c14023802096059610ad1120302f04f1a64d80e000166294518830c611c228170240b4bf97d06e0d4c698a05e118bc8010580f8b11593f608cae95e05c0cd5f9482ec07c7d02b,
0x102a95487879046000a09291a633c6689a0f20e45a01543c43c3c8232c2a3cbb82b2e60c96385b0760282a80025245c8390119e1e43a8390240b0bc8f905ead4c39000004b08b9070565cd3b8320004e49592922e4055f976,
0x1022b10278d326c0709781a586160000b314a28c418610245e8162c81f4ad47b1ea1bc088a281f28e0ccaf1582aab255c8d50c003cb20d706c144240022201295b0165762c45705e204000989011662684185908c048058b4,
0x1106048c1ab605c440aeac9046000a092921e34c678cd1340e449039584450570002aa43c598820c6128010160a24501b0392c824812008284244001552863545a08305a02cf58632b60915aac20d419044ac5018b28770ac,
0x11bc07cf52b91ec18c000d318e2dc598702f40b1640fa56a3d8f50de044560aa90d59cb00a414503eae46a86001e5906b8360a21200104a02cb349f0e703c3a4732cb5984bc8108d034b0c9c9361a613c0e0580bc000528a3,
0x121e408690bf0ea134160fa2f4ad568ad02c2560aa8770004ac810d319c2fc5b8b30ea13527acd072000aa95321e2cc5386300e0183a87c01aa381f18851e0d4a502020e4100a178212000a292b22e4085f87509a07c11145,
0x15aa4f80f1f42841a8120e61d2408978002a63fc698bf13420c318620ae1340b11359a0e4001552a643c598830c6ab86fab5044754a186503e521601560004ac878d016e18c2b83e4340345a015220ad8c182e2ba43c3c800,
0x1072248040915b01a16b90211a3a4001531fe2fc4d0830c61882b84d2f4b44160fa2c25603bab5046b54eaad42ea0ac838142184f96b01e1cc3a4810685ae000a98ff17e2cc4d0830c61882b84d046b516982b20e050862d6,
0x15a210c00ada2f01dcb080025645c810ce176134018470040292200027e0ec1c811012621470352fa0b43e0060ea0342203e0ee5840013d22e338268022f4b44161612b01dc11ad50cc0107d06456a7556a17505641c0a10c,
0x127c0800f9092921a03282b3767549c1351a45cc0012b2504645f8b914c1c00f14211e0900412f11a000698b11340bd6d00129610c1010502841c15adc0b200c2a03c5b61389a87f1040009f92b22e3385307705404482820,
0x10bc1480014407603c03ad430408d5b2bb162030770ac000408668bf0ea19826843046b51601821dcad8088b11560307308b03cb78a102425e000810d319a2fc5889a0ea1342185c0066dc2c01a5bc2501c90a2020508285a,
0x10344040a10900050c959021a62fc5989b0ea13421ae327cb81708002864ac810d319a2fc4d07509a10cb20360481a80206503e360301485aab0011ad41d2044a08e700050c9590219a2fc5b8b20ea1942680a0a612001802,
0x103c51c9f2d056a3e81617a5ce578ac1550004ec959151fa34c670bf1661342182d5b46294782f2c20009d92b22e4547e8ce17e134060ab116044040e611e000580650860b45580c0223b8458e6066b780f14727cb4caf2e4,
0x1022000a193115e268328610aa0bc00a2d08a2d01681544c43c3c910046ad95d8b10004ec9890d20a334230010020f01f21e45a0345a01544c43c3c910046ad95d8b10183b8560002764a0828cd0ea198268430243b973033,
0x115e1942a84d0860bc1681245a2d00081508a4415b18305a0b91315d21e1e41195f0663b074aeb0342300408b018ba90e0580bcb980013b262414668bf0ca1542182d0240043080f0083603303603e5903413f5bc6d40f0e7,
0x11fa2fc3b2ed5cc0009d93120a3343285509a10c1782d024b3c9b9350720ac861090284040d09311a160000fd1061d41701256c60c8802e02a574878232be0cc760e95d62d00d00d1180f8042ec0b016c2f0002764c4828cd,
0x11180682a858098214579152e80acb98002504044c88405a0486c2b43e62148a92e0341600012820228c4c8840243615a1f32124dc0a03925c4048a885034bb84988d0b05cc001280ea0b8090352f0524158202104140013b,
0x113418c2b84d0860e416aae56a37d6802228607d542a75545901b05e000554a092921e404598810e618c25839024ab95a8df5a0088a181f550a9c5580c3042c15b2aa10e2040387d014144242910044dc26af212202097101,
0x12824ec9492821e34c5f8b3134134230430720b55a9005a0ba0aaace5765200fab90c0bd4b9985156000a093b2524a0878d317e2dc5989a09a1182183905ab396aae83e85ccc286a0484bc001412764a49410f1a62fc5b8b3,
0x1250404420125ee100008420404117a0ab018608582b610e20403a702c81f42983b06c028288485220089b84d0aa1602d85e098214579152e85dd79af12100acb980025040452084024579670335763b97301e28e4f97b000,
0x1022a5d6088c08e068050580aa2ac570002a62cc5389908c0e409042040004820405e8bdc5580c3042c15b08710201c3e83b01412c242700045902e05006c360f9af85e6bc4bb9742100ac2a8580b6178b984c10a2bc8a800,
0x10660b0af1582aaba80013b262434828d31661180090b028bec84901034000810b31362642302d022078a088f0480209808e00034c5989c05a3480e1ee09a11c1ca97128b040408c0342ac5713600054c810b31362642302d,
0x102a0449f01e03eb98a40ee0004c85a8b30860b4ac02c0463e96a9f456a1816806a57250c1201f2824f80f2e62c0520772fe2f40bcc50354385dc159852e62ac5818256c2c400139250404698bf166118168015a0ad4a38fa,
0x15fa0ad809760784182d835002870bf046304bf15d95e066c015c866160ad8589471280204781e27c2280013b21c34c5c0b308c0042f80401e1a9108d804800d6712f0ae068808142e84d48400021e400698cf19a26c3b839,
0x11280204781e27c1e4ad0b402a43c1195e06651d5db005721985808a220ad85883c08a104a48200840009d8d317e2e0598460080b4be04506a004a58430004ec868c00027f46c13806c0e522166214170120140064bc81057,
0x10be010322b51fe3549a2c60562acc12b6162000aa93925645c808ff19a2fc5989b0961181c82302a0052505507a02828047098b496b24e1a603c2f8041aa4d13b864064a3d63ab55fe5fcbd0f92f00b57f0356042acc12fc,
0x10760e411815002be97e90249c8689b30558e624bbb0429210410042078bf04a00811e0789f0792b42d00a90f04657819947576c015c866160228882b6162000698bf1702cc230044941541e80a0a011c262d25ac9386980f,
0x11661180084f004938252d602c2140387e090c1c1e801292105638203125dca50ab15c218c12b6162000aa93c20e3345f8b313612c2302302a00d6924e08e4d8053051566095b0b10005549c92b22e3fc668bf16626c25846,
0x11a62fc5c0b308c9396b0d310a03c0385f0fc0106ab074ee190192c756a614bd0f943a5f17f22d07ac08008ab10c60984306168054879102b41e411abb1280204781e27c57819b005722c15b0b128e1997e08a00034c5f8b8,
0x113615c1b81101602002a4a064135101ff004360288362cc0909781a0b8158018550920283f0070b42091682001a1102083e076c24432fc1cc2500408f03c4f83c8b402a43c1195e06651d5db005721985808a220ad858800,
0x156c2c44517530e3e55c86356a4000012c1a63345989b08c044009fd0284e085ad261634c0785f0081915a8ff0648805598256c2c42480a0fc000aa92b1fe3345989b0ee15c2303705008c0a81100a9282804d000554950cd,
0x10005549f8450720ac128110960596d8850fe01c43ab61602b40013f0880e4128111b00d8fa1660d41701200325e15c0012c1a626808b010560f0bb10600277d0e22d3182d17522658e0551615a21e1e411abb600608880b0,
0x10004a46689b1321e02182a02201c192ff61a03155a7022824c461ae25c424861490404182d0030ac068001542523344d8990f010c088010647cc6b0d24dc7909b913212430001522824a43c00c0fe01d6d884096aac0630f,
0x10021d41f80d16605488ab63040b8ae90f0f208d8a17d31a0d4dd80027a4e4941111fe3342680101a1d01f8060021f02302d2fe0dcb1078000524858d009a0042580202cc4489839624430d712e10a0ec0507f0a800c2b01a,
0x10649e06b0611a49b8f224412444c9b8392164b82a0030ac2b0001552824a4668980ec1200880c002ad8c111105c054ae90f046c50c08b305a0342283f00210c1017c292c54829080004f49411119a1d82680105a1e823006,
0x1004c600408b0182b82589207242c2a0030ac000aa9412523344d8981041d8218113dc780f1b100a011c49039216000aa92919a26c3b0450720b8088080ca07c021470d20cc121601d85089f823022b04ae0ea62c5e0f9882,
0x10ac068001552824a46689b1321d80883545852c3b02001a3e42083e56ac34c3900064204bb17300e0ac432fd56c9c05888a10a0300b2ab632414840922260e48585625c068001552824a46689b1321d8218110760298b849,
0x1252408698ce14619000845002a0c2182f5bea28bd82c1f2560b097330a0c80012b2523385c8a60ee1c00097862c7cc190d61a49b8f20020960ec0b00a10a2083f8070a060c43b0f56c820580aa6342488993707242c2a003,
0x1014140238024dc35819173056c74088eb16a0b80a983222ad8580aa21a56c001412523fc698ce1461101c811012004121420d20780213d0ca07ca20221beab95ab1c0c203c6a0d2064070ba936212554739480663b4af000,
0x163e780ba8ff56a4000012c0ec12c1301103ec295ca7011440c8300028234c5c87808c0540686a0487d0b28d8000508960d30182c057ab602c21c420000fe114140152222d55b00d10c200000790960981f80d0022001eb0f,
0x11f2ad4801052ec0ac841750004b03b03a04a0458db25600ae44888e01022988245648c3c318ff204000a093f1a628c3b0700720ac128110160cca3ad02bc554001311a6338598700fe01d6d8840960009f8820720940890d,
0x11240e52284b004141943270c63fd5a90020442d37134056420ba8d6642000960d30ec0940883912491593324216000a093f1a628c3b0700720940880b4581f16d02d3125f42203500252c21820104164038030fc1501e187,
0x1378ca89a02b2104148117530e18c7fab5200c840012c1a61d8c4ada06a004a58430ec080031fc0ea0fc3bb233c01f5948ff56a40082976056420ba80025834c3b011600c955cb1b122238040b0114ad99008700e2140b113,
0x10a00d82f0002aa504949011662104087305204855af4018608582b610e20403a700fa234052b409612057885004b3d370550b05d47fab52001402e0d201e35c1b3210bc35886014656000960d31461cc092b422a215678d2,
0x10b80d99085e0004b0698bc0242b0062ec5fcc95800f91ae870bb82b2685d42d8415729c04983926ecb086014208cac2c05c06cc842f06356a4000012c1a62f021812156bd006182160ad84388100e1f4050480042bc26055,
0x1660348078d71ac1401b3210bc1555c86356a4000012c1a62cc3f82d024028038850fa0580504b090008f2087128ad8040b015a224000a50880ec1680765a2140b0ad65c9c08a0930724dd9610c0284102c1756563fd5a900,
0x11cebac4101e034bbc4788c158021488841284dc0b1e44dc130013310b03e4a502065e16d92b00660348078d71ac1401b3210bc1555c86356a4000012c1a62cc3f82d024bf80621c15e0ec0b00a0961207c94a040cbc2db00,
0x12f4b01778e90220009d9312564a4808cd0ca18c2a84d0860bc16812006bbd8015557235d680f90c00d95a9f46424002f13e5bc1a8a102425e068460080b00009d92c1a61942684305e0b40902e3065755b02310cb0074807,
0x11fa3385f84d0c0b555c8236005819a2e830a344192cf2e84d415ae56663a40894227c39c122de0b61788112f034230040580004ec7e8d31061942684305e0b4090030020f91680d168054882b63060b8be15d21e1e563023,
0x120a0802f05b0b01548488616060800158256408668bb02400c0507e07601c008820800002703b04a00c5a8155b84340012b22e408670bb0f600c1c938218b3c0a13420e000a88fe1061d4092773100ad738002764ac8b901,
0x100e2c04307e000560aa92920225c3f83a0220344083e00e0043f83d0001341e025006b88268360383606900027e29c2c03b01e4fc0f81e286b8c110661be0115706456a7546c15606c500119640d0b856a2e467206880814,
0x11160900412f11a0688181467c42849039228058428070c05983f0b156ccf42f0d5000554a210112e1fc2c03a04a5cc1902b64e420001292021d81d0250225cc1902b64e4200a1030342340410a12422c1c80c2282b80b085,
0x168020c5898356c218001551ae25c3a82603c500488240104bc468001ae2c44d02b2b6b35040e71540780614012222c1200825e2340d103028428490392282c55b0860005546b8971041d41315b59a7ac738aa03c030a0091,
0x104a038c4ada16a0d4008152ec52c2190d056080f010820ad082b0033f85982f0360a0008888540900f15b00a10c1f46a8d809e4d89c8001501601d8260724284981401040c4701a68239c088eb05c56d040aa11203057816,
0x12ba43c1195604450c0f93f03c198748e61be0105a1d855c19006ab55b40f87f9b700220993b3e67e1201e007620c80c48901140d40414b0862381001a0b81642b0530bc408829760564209b0922260e48593900051054076,
0x108c10c168100c87bd5aa761fe3541932b4e2214470160102b8453450ba15001b44226248b99340720ac859082041789b1390005105407604a12c0b00210a14003b106401482f0002aa5103f8450720ac12ab630644017015,
0x119c2ec4d03c04a054bb8350566208382f2969854182008a108b08002324046b8ce1762680a805008c955ab0d2000c86a9ef5fe19d80149082c895c8200d24181201425c4042b01a0ba1682b85e2cc000a213f2022cc4d875,
0x10d05001212f0004046b8cf1762682383c05a0940a82b2ee41d818143024198a02007c1142100d6782d40a90e000404680bb0f21d42583c04a5dc1a82b31052c8382f4d89854187b00c1d99e0016905843b83d000464808d7,
0x1272d1987b240bc000a213f1500e41682b04a0183d8764d2cf0008420404180a17620e1dc15a4a2e80c8800d41a2ad4078630c01482f0d926c4e5a303d0005109f8bb15026c1e03704a058bd82c692560118f956a8c032004,
0x12c0574ab80021e3485782d0304015aa0a0d218c3000014a2703a8160165ec163492b03e55a8640081a01212f0004046b8ce1762681e02502a205a50076961fda601a0141642b053006d1c882b612223858808556c40b3136,
0x121e3506902d02a0cca38ec03e0449f8e80004c45a8b40c66201a82f296a0c10045084005a880028a4ec8c8bb09607c0298806a0bca5a834d81ec0307601a0f8001452764645d84b03e014010ec0220cc751471580b906a30,
0x103cb084808a6aad4c7514305c088b015d2ae08da5182220218ba8de3d43d95a9000aa000ac12c19a2ec4b8750960f00d2fc61cd5031b531d40b8ae94304455c6f1ea1ecad4801600004b0878d212e0b408b5000850034000,
0x15560582580229211c1d8200144188185d0b415c2a0140064b8808562105d0279362721fc428002002a04c02b0540440608b660020000a508a0ec1682b00ebb97797a3123449a000262460668a41061d43284d0860bc0908f,
0x167ed0c6c1f3064d685500c15c058250020900282e05300615c0d09111c22c27936272000948a814625c4183b0600456695b1ce7ac0f063280ad587100000554960b313420830811200ad4192d05fec2938155114c4c060ad,
0x11d4bf00202e6a8d40b015d11e0204700021e3484e02d02a2d40ab1421c000a490b1a01e40097b6a40b0b09580ee0009d90519c2ec258050284288183903424c468086b6d65678850fe420ba1390384d4001001460ac15036,
0x16be608882b610e204820142060009d9011381d41c82d0500940a81103e4fca22fc0441a0328df008ab8322b51f2d74aa8236bc114c080160610c1005a00614c1d881220d7cc12b610e0009d8bb1380e01682802a045a9865,
0x106e0a80591502cd08418001ae25c4087504c0c8ba9850560bcbba836ba1141f8010860802d0030a60ecb090420e3fcbd82c1f2560000ce0e81c01c01103e4fca22fc0441a0328df008ab8322b51f2d74aa8236940f405360,
0x101068024036014148248002820dc0880c28807c110651be0115706400031c5c87202a0c8c297505e0acc49776ba0f4050810fc01db23622f60b07f8f92b04108380019c2043a07004a044058020941200b00a10a1fc00081,
0x10ee1c02580530a0bc191892ead7415a8a2689141c9136d242c840142062387f97b0583e4ac0810003384e0810e61c01400b00a2481c80822a2280b32000054c4087f05e0a04900807222922b2009a128001531020bc1400b,
0x12c84b8a186504807c348660c04006faae27e50846890010244000cd1682043902b02c01c07a091a2139228020005589f8810ae02c038ed066b04a413f0004b45d048056625ae82f514614bd8320583fc7c9580004ac7e8ce,
0x1002ad8c111105c054ae90f0462cd8a00d07e1140014922233426804002a3c8398c0280dca51052fe081168430020f82c80d0062082a03c532911b68b402a4415b18305c3a4da9632c05748787904640c2c15655606811243,
0x115e2b04589211e15424a0c410028748830fa0b9b803c084574b0163000444690cd0080056f1b70d00009f8b10ae0bc0a0112c008da995c1d4000890cd16a2d0ae82305cd78c111056c21c038826de1140014922233412804,
0x16e21a03280441a144a3802066128760e602c044578ac2ae58075182092154420070fe2195b183000448690cd0900f00a9763bc0acc39753aa3e55a864008dc89a8d20cc0700f93909a4fc1c9a0004078da91409639c0b011,
0x106c144270860921544500c160000ac13f1a626c2383c0720289a02b3e05d06aa5b1280208088c5fa069380570a2138019a00b80fc2a80a0782280014019a26c4084606e08c0205c0060d82b966034091af88c2822416081e,
0x121e34c678cd16626c4d04606e0a011815008c2c6931b038d1da680306c1597e9ae0342c01e8551149142684910801c3f80a10c000ac13f1a63345989b1321181c8370560214093468e0717eb4d4e000c460560344bc12166,
0x106e05402001118ddc0d37861a1552284d004dd9ba8796a8d7c4500c160609ba04910801c3f80a0782195b1836e6000690cf19a2cc1b815008005863011b04181b0202cc1641200325e15c2103d0aa0281e375108000aa92b,
0x106e0bc1402302c03c68a094944e019039440858490080c01a4802b50c60f4248550005549f8cd0780dc1782d05008c0b04d6da9140015627e2042b80b0088c032ae66e23a1bc88a018dd0582b6306dcc0503c000348678cd,
0x10cc37d572b50c6000888cd0c40585500c40022c58ab610c000aa8cd0ae0c01300f1a28e52530b0060c82ba20490239be87e0c0190802b50c60f4248550005549f8cd0780dc1402302c44c1cb20126229be0002aa4fc6683c,
0x127e23c0fb1028639c558225aa558119820f2ad9bf0870fc01dc08600cc4006faae56a18c2a87f0005549f8cd0780dc0b11402c0e457892418821c018356c218418002aa3341301603e520a183304457cab0232ba0b8760e9,
0x128608c0f960290000990cd1962dc0a1092080ac101772940009e0fd17e1d40a1092080ac10177294a3d9b85b000544a292b22e20c3a8120020690b05748800c30069200ad43188c1260e4490002aa4fc1c82c02c0440681e,
0x1046ad95d8b101822c5a2ef01aba59c83c0140f81db8770c5606f82c55c3e95a8660c61546a2f11062b40013b2504144007502c0485600c5d8ba90e05b70c560160fa1beab95a8630cc0009d9050aa10c1681602400411156,
0x130c22c57800262460668750ca134240430245d41583266e350492ef0105e8c318926ab3dab88b15e0009891819a1d43284d09010c168121680340ab3921e4404302356caec5883e0780281d8002623342303b00405487910,
0x166420d383392c81701e0360143601d80f5d8345679350565d46b0550b016c2f17a3120009892c2303f4668830ca1382182d024cb09703226841c0d2f15dc2342c00025220c3a82e024cb09703220e06978aee11ae29ab858,
0x102a04801aea438e240638e0aa16cbd1890004c48c0cd0ea10c0918305cad8ae886046ce4af83c066028760e9076bad760d4064e359b81a124230042e6718e2c578ac1161542c05b0bc5e8c31890004c48c0cd0ea12021812,
0x1024004121422cabfd911095145242998d040029b80420781542d88a10cad8589737223502f0002524a0888cd1721180a812008004078d80c20d8021640d0000a18d40aa055802b9122cd4770002764c87e8d31061342182d,
0x100045c839011fa33c3c875072049802b9580e00118112ba3ac1700022243c698cd16618c2182d2920d59d1782eabe5c83927225cc6a05e30c624a408a700044558ee2b82d40a91056c2c4870232c00009912823033423043,
0x120ee583c8232b8e513827106c1440105308e0284087e00e6088808656c2c4570ab018454578850981542c05e0004ec668840860b40921a72ae3d7805b0760282a8792b4580118002763f4678cd0f212c218390245d16402b,
0x1072048020656dcdc56088c0340304688a7301915a9741fe3a82c03b08e0009d92a224334518810860e0090392264e00b2cf49ae5c3c8b402a43c1195c220ad8c18580b60009d9121fe334518810860b4090011aa9e12b934,
0x125c2300d2d90222b04104c01801c010642282b84204b56ae64ba0ff1aae682380a1d42195b1830aa1602d9340004ec890fe19a10c1c8120344b88132c4ac0c83c8b402a43c1195c220ad8c185820e4d0b98002524487f0cd,
0x11a40056783e10a03403b390fc0f1cd9340f22185a01521e08cae11056c60c2a8002764487f0cd086048020690ca091b89425824b84601a5b2044560ea0b016c001532243fc668830ae1342401702401034865048dc4a12c1,
0x15ac0212690b1180688100021e3fc5f89b1061d83184b05a08c0097f45aa3c0083e01ace56383c71ee597839d0f2568b0086168054878232b84415b1830aa16c0013b224334218127302b84500c7381915a8f944c8b49c135,
0x10ec0c01681200201c4287e73ebe8452c27404b84601a26c42c8102b70a3a83c8863042d00a90f046570882b6306160bb8410405282d8002784487e8cd024834a20040441a4a1865048dc4a1157046570001121a63345a091,
0x1306228570942b45801195c000448698cd08c0c0090510040d823a780141f803885098000aa9431462102b83b04a11c0100a0a21f95a00710a131cf9021d4218c108e1281e45a01521e4415b1830aa16c001121fe34c690a3,
0x10020d86b85101e0086984f0384e01c913094000aa9431462002b8361ae144078021a613c0e04a2700596b2cd304ad8c18ea000554a191216628c418572260599bba374435419173268b1dd09892eee25cf05e0aa218582b6,
0x12b21e4160062f21d0179f53145e01a97d0f6115d41861f4ad47f8002724a8888cd0f6134008060f41d41680d08c2cc008156e643c3c82374e000951112163343d84d0020bcbc98d058c50ac9861f4ad47f80025442c6804d,
0x10787b8f800a0820f81dba97544455b0b01040e4060072282b84201674ce94839342ec22c470910c837d572b51fe000aa9432543f8418570760c01281103e5209e83303c3b47394459a088af15b2aa000aa8ce1962cc41023,
0x175260c88ab607c608fab3959a529d503c1ce0800b00a03c4248304a0b214ca00145c400c121020ae1a5240041ae17c079661b2eac6faae0c8ad47f9072ec238488002aa4a87f0830ae0ec1802502241810014294408faa48,
0x174ce8c2f0551b000d388570344b8001551a828c4d88104a035a500a0b214c001011a01e43a84b0720940734d038e44690d45aa0c8b20002564a4878d41a02dc518630720b41582502a6298a9bb0004e4941111fe33426801,
0x10b214dd813e7000781181128057475b9405c608580861282395b0081622b85588a000444668b31461181588100ed583f80a75c218c11020344b8470081fead4320040d0000ac0d41a03345d8b714618c1c83705a0ac0a816,
0x1758000950fe10615c1d83004a045da1366763542a0560b81fc038860fc000ac0580740440704a67a0089c84f090000ac1292022a04b83a022755b933b2ea4d80013f2042c43803b05e0440781c27013d6b36410a01c3f3b1,
0x11beab95a8ff212000ad12a20415c1801103e5209e83303c3b473ac211251006022162578ad95556cdfc4308b122250000cb0ae0c0130030a615c052480fc9d80388576c1915a8ff11c2509a0002543f82b83b06009408894,
0x13042c15b3b92125d0c31001beab95a8ff116238488940004a8810570600440f13e5cce1877000264334658b30860b421801040114a4ba87524141d8143dc4281cbaa22805856885104030039832222c44388b11c2444a3b8,
0x10ee081251060b214c0a00320415d240814ec01c3f84907aedcbb13420e0adddbb8128238ba0641beab95a8ff0004a82b83002210d6a001046e255dbba5b80f041244532124fe9380724282e05902800c810575fa2b84500c,
0x156a3d8f50de044554ac03d0921543f907268000aa8fe19c32c5d8570780bc060b115ead80b08610601c40b523140d4a51140400e4830921120500410211a1dcb083d0fe41cbb0002aa3f8670bb1340f01798a6a40d4a5161,
0x120a2100a245218ef89a1070ee434bd02c1f4ad47b1ea1bc088aa95807a1243f8001fc338658bb0ae0f0178765b40180087507ec7c03b2022652c45039040858859050d20500210336e921dea760ee435069442005e8160fa,
0x110e0800385a0aec7c01875090170030024121f02680f51c7cc6a1880649dcbb97426a42015bbf0ee434af1612005e8160fa56a3d8f50de044554ac0490aa1fc0010119c32c5d8570780bc3b2da00c0043a83f296c7c10007,
0x10661a0a413f008351b3064064ad4c3b656a4210408070ee554ad95e2c20f4248550fe1806a8d82020009d8ce1761d02c03c04a23c0f2c21202280010f16618c1736c11e0300f08a27e505b0b66414d3c0d1011600515b106,
0x10b408086106206051e21080aa1806c000202400670bb0b00f00185c0ae0d80d166260f0de1101092154690d82105dc0010019c2ec3a0580781340101c0964e5b1b4200035c528970ea098058360b89ec01857034bf1e08ed,
0x10661a06894827e0100e3660c84d95a82b6ca41c8081478c554ad95e07a1242a88110801c3f8601a4360000ff19c2ec3a858078094c535206a5d8a502b040424830772c20007f8ce1761e02580569cd08b30360341702b003,
0x12764a4808ce1762943a057078095a73420c61a95a9f42000c86a00f4120682e056006169e2820218424831030921549a974000400670bb0f01d41e109028f15e23c70003385d8750b00f0128360b89ec01857034bf1e08ed,
0x1028f24bb97426a554ad95e0921543f8002003385d8750788242e00f0063502b8320347d09806a092154001291b02944b85707815c0d00311c885e000f1be3515703256a61db2b521082043f0070ee5841e8490aa1fc80800,
0x1078095b4002270139a7bcd11c210000ce1381d4390280163b5e08335f85209f8686cc010aa95b2bc190000ce1381c80a8ed7820cd7e14827ed980d0690ae09001964442824078d156a071b29361081f9e5007786f2de2101,
0x10ae0980880525cd0987102000554960d71340980881f27c195b91d51285d41c82b21441c0015327e3fc5c8740e015c088946d00e40113809c7f5e72b56d6210408077900f4248550fe4288497505641de600019c2ec3a874,
0x10002ec530970f01d42b83c06e0a00a1092047ccdb8323aaf4c7f80027e28c398700ae09808805218051e89027a41a8fa1750004fc961290e615c1301100a0b43e17d3460191507507ec7c868773c42000013f2524044c873,
0x10fe0009f89a0e615c1e3cc78cf586a00f412f555b0871020f4249090404180013f17625c3c0750ae0f01b828064d592383d0005609390119a2f85d8970ea12c1e0326ac8fcb983978c0ac9c13507a154819092182055b087,
0x104042082bda0004ec808ce1761dc1e107056051e60002023385d8770ea0f00185a0ac0800d1062060005d8990f0045de82b494ef0ba0323e61340105106c7d0b306a68401deb90c21240c2c8560a6050019020ae0f424855,
0x11a4180aa95e00054c670a713220439058038348269b9004f7031ab51f40b0c317a106b699e07600c1242a90521042c0083d0ee5600013d22a338538990ec0f0108030724dc8a81c02c138258002a629c3f80a06a5d8a582b,
0x136e080179bc514614bd8320583fc7cab57be560829082124d8ba9782682501c9372160103080f1a2000810ce1482643b05702af04040ed1180cc0d14827ef35b31552b6578000ce1321c81781552edb04604d034071e6b66,
0x16a6f05f11572c0000ab10f1fe3485f86309605400a4d6be1e40015621e3fc690bf0960b40a80100c1e83c82d0465f4ae2f062c11821b390025cc0013d2503343b03b04a084018010140edee8010a81d41f8036ba17021989,
0x1008004a220d044010a186500032c5b015034231af80800043c6909905e0b40a88c0340204a130782b48123a02c80d86c8d301e3501910056a1a43186020442c7518256c60c001412524486687602c01ca220d044010a1865,
0x10221380e00268c9101b1342c80ad959750646ecbe02d31a605b815c046f9c2e8030fa14c239080781140012919a1d81c0110080044a31b7cad7de0b717ccf90c12b63063a9b995720411c2e8030a6000948d219a1d81c011,
0x17d01f42980a7d44148403c0005049491119a1d8038040025f0dd82d31a605b80837b84d815973064fa4270020aa1248410b07e114001412524446687607801c0200168c0701b1342c80ad95b232ea420001412582943b04b,
0x11b20701b04d340009ee3671061f40015328229c2a826022f709b08305601cb9887064ad9f491009c054010b50fe1542480d0140f81dbeb07e0f08410b21c570001412523406687600e010dd832292cac1027131a16c2c370,
0x10c611421be3304e955b075740f90c18ea046f858a9787dc4d86a16406c5258a18d51408082909056420beaf0086004b9b3900050ca0929250334518830ec15c1d825006004078d91a40d80e05009a000a08a70aa020078d2,
0x115c229f82b51f20b18eb1e2b0fbc813ed2163482484c2c80d82905400614cbda8a04010c0083b6ce008273ee26c35082909056420b98002824a4940a61461d808803118b080d14226009034bdf116030ad8001a63384c872,
0x1076ce4051052125e1f71360565cc840d4000558a09292503343b03b0720940194803e0cc9e8ed03cf0448008118068a11300481a4333e02bc56c810940724dc8580020434c670a40ec15c9801a048230348087be2501ca4f,
0x125034c5207607209401be5782e81f20ea05c5741190e02a608882b610e2d403b3c0fefcc813ee26c0acb99081a8250001562824a4940d319a1d81c825006609f1ab60eaf90c18ea046f858ab1431a5f5451495e008021801,
0x10ec160258050a6d9c018020a81200014107404403bf10384d815973210000a092925028c3b011006f7405075076dac00843040a28bd82c1f2ad5ef8607e4561fa0940724dc81105216614849362ea5e015973210000a0929,
0x1014fe411bec09a0f0300d51b0000668a40ec16012811008031ba08a05cf94c12b615a21dee0070041fc2490209a4d8159342102501c937216574000d219a2903b03c04a0555abde6d64088590926c5d4159080003f467081,
0x10001ec3b03704a05008803220ad80a88716a01d9e36401412dfb9a00a0d9c001412801ec1b82502200d450202f610c1636b1f2ad5ef9587f43543010220a424ba82b2684204a03926e42c1f8001481d82c025022011f403b,
0x10344040a0001a62643b8750ae0dc1301302202c80bc3028ff8350041aa3483000028234c3b85804c04c0880b26c0adf69731a80c99590b210000a09291a61d8130117eafdc1901c7dc3546934636e0d9fe05f6566b834102,
0x1306ad843068280000938d418015c130175b40045a83f02ac7c8691156c2182194b00045c670c004c34df680f1ae7bc322b53aacac85c007fed9c001411a62643b83704c04c08bd056a19c321a00084e09a84e0d2f0c12130,
0x16e675486b2363e0fcfe0410410108287d306ad843068280000938d41461d82b826022f51e82b50ce192018432c84208580024e350600a30ec15c1301103e4fcda81e1ce0445620c70ce02010df55c6195a866064754021f4,
0x10222b106386700ce0210200cc37e0180455c190c32b5064754ba82b20e4100a10c26ad09e1c051a834407911306ad84306825c500000d71a81642b82602202c7381e0224fc5601f41850dc006604437c0215655c19011ab5,
0x127e6d40f0e70222b10638670060d5b0860cc000668cb15e0980b02b26a41c0e0142ea4e4861d51a2d095a80f0d41903086825d01c000d40ea0980c3c30a41a81b0041b03483006825c590000d40ea1601301f27e6d40f0e7,
0x101050846b420344308181420ecd99c0b52f40b00a95821b025dc0df55c3e95a9d50087d2044072804b8340831624455b086084414a50200003505f8bb04c0204908d0720688610302841c1593826a000808a612e1d41781f,
0x1064050bb17326841d9b14a20a168104022f40b07d2b51ec7a86f0222aa5605a81521a4455b0860004ac808d319c32c5d82615e0300b089754020a108d684068418b156c2180015519c32c4d8970ea0bc130af01805844baa,
0x102a4343e91156c2180012b20234c670bb04c6b9b38580344040a2de218250f213e00407c268653e67543e8832104d4159730643fc0012b20234c5c8700ae098048242841a558bdf1202340400311815a063b81aa43081a77,
0x103cae447a706b0171f7036686bc42f055162ad8431450c6ad5570df1a4362038d40004a06609b0ea160130125d09c1982f10b6160d005c7dcceda18d881c1502400a7985dc9a908056614b98d40643fd5aaae28a37e068b5,
0x1028434809e50350483e8002824a46989b0ea09808909029044809e503504a080321fead5570df1b101c0012b19826c3a85804c0d8b305c04800c978570005046989a0220fcfe31f81e4343e800256404698ce04c0449f01f,
0x10b009868bed038000a994114e29413011202f0c0a36726040c2c4150fa3486c0001981d42c0264e0cc97704c0044d02e0500381201b3430141782ac148261f4418ff56aab86f8d21b101c000cc1361d42c0263f80fdecb1f,
0x12b00b18a97b0806ec009782921041e02b040028b985b0aa0c9ff32b25c06a0c10820a40a0b0d80fa60d5b0861f23fd5aaae1be0006605804c626013db0407f01fb1f21a781a193682e40c2c07d1a43608290b0004a44e076,
0x180a3506880f0b01840d00425c1a20d9020c6ad5570df8320006607604cff8d741a1fead5570df204000698cc0ec0995bbf231aac8de06320441415973210f706980f1a80c9958ff56aab86fc1910642c000d31981d813012,
0x128aad5570df833074000cc12e098089146c6fb4981ae0350720e8d301e17e0f4190003304c89704c04486401684c399086a3aa0103e86356aab86fc19839074000cc12e098098110090203406356aab86fc1c00035066026,
0x101ecb06b40e212050a2ab555c37e0cc1c83a120050558421f4000cc0e609a0a1030ba050019010ad0807fab555c37e0e41d000330130114127909c0393dd0382e09411c14401ade82415e0f93e1ac07c078650bf0783e883,
0x1010b7858911306234a102425ee142d9020005687e8d31340bc0900309acc00e1380720304a08b5bc4f89b01f81cae4fa1420d40909788d03442880c220900282c0558430760c86356aab8a28df0fa2c55b086000330130d1,
0x10350982c0001fc34c4182f04c0485780c66e24844c240110948108d162ad84303c0141543e8001a6268130120a0cc19db431a4031dc08b162ad8434230a80283e8000760c01682621ae500a8e916a0459a8af158030448e7,
0x100034c5a02f04c048a102403c1a5f313d00034c658b61620c9d4bad22260c0015a2724ac7f8cd09a004fa94a212ae00a07c3f2851ef8690483e8a12b55626187f9351a40c9962cf2ec5cc9a0800780282a87d2022400408c,
0x11da511e08222bc56caaa081cc07a154291200221188c0350982c0001a60bc130120810a0009490820819590820abba1384c004140aa836044594a202403e5089fab610c16c2f03c0900282a87d8522400408c0350982c423,
0x126040db39ae11a1f61642e00034c4e07505c0980a10a2060e60a1397fd05c6a8d21266b846c2c00034c2c02e04d051ff0d577023a11c2c0005046983004c4dc1c81c126d0c6942577025215855846000698260245201981f,
0x1162ad843083124021dc423862000698990ae0986980f7da35cf786456a3fdff43085c6b84988d8580006982e04c7c09a24805619084ab50285d07f90182806a1787d35c2361642e00034c3a82e04c138d03c336e40600814,
0x18670c61607d00034c1302c2f43e99c2b507eb418fc112b055486b941d2044a105927c39c120035bcc38978578642b006089010ee058911306ad8434238590c4000d30ae09a009b735c68025c2c0fa4301c91402c2bc06089,
0x12600688112e8690d40007604c0441617a1f5008ac2b5812754020d60c308c341408690d4000c00b40986cc0606cd9c3e9648690d4001411ae0980881a83040a038d525d0d00005804cf0c9808c828021ff42d6ce3606a8d2,
0x11a83385e0720ae04a064092180100a40820840a0581a0b61621cbb886a5009706886908c00026817008fe17a07e0b18f8fa2b04355ac093aa010fa4088701f6118682810d21a80004c046028d41a203e1bc0b0b200c2ec36,
0x110422c03c0a15c21167bb07464d0158550bc1042c9492124300a1042040682c12e2010ee1d0001fe3505e0720ae04848c0a754b3dd83a32680ad3b97a0585602a85e0b25248490c0284108101a0b04b87d1001beaba1d000,
0x159eec1d18d172218d5ac3d2184240a1040b25002a85e2040682c12e8740006a0bc0ae04826b303e6e3c192772e84d61e3868761986f80455c400320680aa234a49090284108101a0b04b8000d41781c82b81256c2c21400c,
0x10d01788101a0b04b8000d40e015c093a322a1542f43a00028c42057024b5873ba303c25048c0a2705002a902034160971753aa1a068b910c617a1d00021e350530700ae048adac23d639c5501e0182484888b0730288a0ae,
0x1254350668a30ae048c12c2764ad873892850e940f03e66e5d84a0913ea0ae051400bc4080d05825c5299c8420410f82d855200ad62093559f1021d0002544046a0cd14615c091eb2b63a448c3f814b3e200d12eae44ea863,
0x10840821f05b0aa4015ac41270b3e2043a0004a86a0a30ae0480f93f36a07971ae11120204a38007260c852b6028ce884c4270c5002f08d2040682c12e6721081043e0b6154800df55c1980206456b1043413859f1021d000,
0x11a80ca2213859f100a005e11a4080d05825c5299c8420410f82d8551f44006faae0cc010322b58821a21d0001a828c2b8122f40b16e1580004ac8390219c2ec268031ceb580f0941230296e15b886618a010203416097339,
0x115a0580629111711dc0183162ad99d05e11ace4210200b61561d0002a24c49590219a2ec5789a1061540b0125c22257580811a40800143262408668bf15e2683085509a0bdc02eb73cb85c34451120204a039214050849f3,
0x12941081043e0a20d80d05e0b61602a86825c500b243a0003502b8125d62b04580c892e01cf33026a0ae243860aa1784694a04016c330002a24ac7e8cd1962ec5789a1061540b01200e0b8c10eb56c044588ab00044430846,
0x1202350670bf14615c0b2da00252c21b3688ace41e059488124018020ba1441b0d901e4d06884d2005e8160fa2b10e80013f276338520720ae044bd336059114ac44a0980089b9341a2136230df008ab8800fa0c8ad620b39,
0x111a029ec90c0a6050019050b4081e043a000404670cb17e2ec3985705e04405baa6c8b304684f10af648601c00e0520507e20ab6c103c00b214c0185d0a20d8971640d237d573bc89641c159740647cc802b50c70e800143,
0x12c912c8017a0583e95a8632b10e80013b1a83382b816620229c1a426f6069920570a800c2cc4e0a5134a58352ec41c15bbc2e80c8f992e0d24006faae898ad431c4b2c90e80013b2023506705702c4501cb6412401c0407e,
0x119c15c0b00b1240e5880931148580d4516f6c90971648961a4802b50c70e8000d419c1dc2b83902c02c053cf0b214c0a00320415e1d00019c2683b839022238f736808e0e40137b4882103f0075ba4e02701c26c42627c4c,
0x15b4004a58430402082c8070061f82a03c8740008b8ce17a0e80885988a00d9c85407891024c532c912c7d10056a18e1d0002043506705702c0716e84d00e0083f0488a4592259002f40b07d2b50c656084936874000810d4,
0x10091583443a00035067057072228043452262481c90b0280d88188e0baec001b242c90e8001551a828c398390220342c82076041881c526f6911924552680ae2a177295140bd02c1f4ad4319648965621d0001a83382b816,
0x18144e44a0002ac404518970eab3473891682020490392282340015521e35c4d0820724e48501c0290288188e00054c808a313825c3ab6a03401da703d6c80282c8538aed95bda446484b8b244b0d4344078612ea7555a864,
0x10744fc0f81e28639c112d52ac0009590f1a032c5b8af0aee98290166c91722d8850a601c01b270fc1522c1753aa3455a80f0d4190308048ac56c3412e8970e8000d419c15c0d4598b44522d80021e4046b8a312e2083a81c,
0x1072058088092f4b18ba2262f89390d38545a10c0083e01a2d00a91056c60c1715d21e1e411c5e1beab95a8d60cc18c07b912164d06883974c44c2904f02cd90428820a601c0187e0a80f0a044b8bb0e80015521e35040857,
0x12ba55c31ab52000009610f1a43344b8115c4129ec05702c068838af4140ad2317468c4d81901c1a834407836412144274600d2010322b53aa1a09745d48859225c3a000554958d410215c1c8477040096da440005549f8cd,
0x18ba5d46880f1ad0e800155258350680750ae0f01c9816e0c0c009770860ac1010720915c2d053076b880544b8ba129d343a000554889011a828c400570760e44903962024c4543a0005549f83905c045f3371782d547502e,
0x104718a30c5f25c59225c5d000554878d410215cbb82b6c001c8390410b15dd80160a7190051751a203c6b06356a400ae0238c51849745d8c717e25964874000aa90f1a82042b83b8ae411d7b56220ad84388100e1fc9744b,
0x127e078738111580305684a02c2143f80716221d5b1821d319ca045d874000aa8d410215c68c6401e5d504c61488592259830fe4e01c91302c2140388756c60a33c3a0005546a0810ae0e40409211c0e40d10b20519633463,
0x11beab95a8d60cc18c07b91268344a045d0a42b40b1150782094c8590061512237b8d2592258001a82904085703e4fcda81e1ce0445600c162ad8c10e90004c4880b715e10dc30df36aab80fab50cc18dc88d174cb882a468,
0x16f659225c6925d1761d00021e4046a0810ae86a2d90504010c0083e01a2d00a91056c60c1715d21e1e40015621e3485d8a312e1340198c51e0dca517f0408b42180107c0345a015220ad8c182e2c65748787904717a35386,
0x10d0500001101a8334390438bc1986f80455c1915a9d52eb1b411c6c0d04b8a045d0782094c8590061512237b8d259225c6b00043c6a0810af178330df008ab8322b51fec9d9f45b0d050011c6c8d616401854104a641e244,
0x11d01a9939751ac7ac021d50c61a09745d228c923844b2c90e8000d40e01842bc5b67cecc7fab58de39c088ac0182c55b1821d31ba3585415a910248166f64544a46925c59225c5d8740006a0810af1a9c30661be01157064,
0x10c81a0a045d15c4501e08210a01c42059006151924702c912e3943a000350390573e67b89b832522ef04708b010226379d8200ad6388e98ba12c298030a8c92381648970e8001101a815da08920340e62cc5b1ce3440880f,
0x10063462e00f0d4c9cba8d600875431ab58e71c9924708961a0971648740006a057028f6483ad951e9dcc6037294414bf97c0408b42180107c034088b415805406110160ad8c18ea05c58cae90f0f208e2f0661be01157100,
0x1178605b830307c0800684207f1de1d0002884ec888cd1761341c8070860041003b0b40297133c874000a20bb09a0e40380356c4404381500e2d44143a0001ec270430020801d85a014ced9e1648e90e8000d417629c26839,
0x10c8010304740d05d4c380025843c6a0a4046d7a311816bac0c218b307c080068450840fe3b92e1f2ad4320040c01a1fb84d0bc0d86c4742c85dc159758f24d0c380025843c6a0a409a40d38a8a0b23546c4740004647e8d4,
0x18b64ba1d000202350670bb1462043a8538ae029b2bc8046d523187e21c01e3b0820a41781b0d82c8ad4320040c11d03443a000554878d417628c4087509d18811b5d21c2d23b0408f51e4bb82b2684b82f0361b05907cab5,
0x10eaad9ab08707e01d9e3640144b8290361b11d0b243a0004b06a0cd1762043a84d0720dc2533f7ee4b82f0361b11d0b243a000554808d4074cfc2500a5c414c2bbb07b240c0a3657901482f0361b05915a8640081823a068,
0x10391ec690361b11d0b243a0004b0878d48ae4102cc808fd16c9705e06c3623a1642eb1ec0012c21e3503a82b20e5de2bc780a611e3f95c04718a3ec7c0bc0d86c1648b81a8020608e81a23f45b8f64b8ba80025843c6a0bb,
0x107201c59b4a01a0fd9e00a08f1e0ae0238fb1f241b548c65de2e47e056d189c9360384b86906a0081803405e06c360b21730652086ac74874000878d414715c820590bc0d86c1648fc4e49b01c1a51d0000d417828da3481,
0x190a08e431850652086a90b0724ddaa4637ee1364205e06c360b20608e90e80015521e3505dbd90ae051713657901795a8640081803404b0041481b0d88e85921d0001a83385d87500f1e23b15c21c08c00144276344668bb,
0x12b00041a82c7f6420c698a2f60523c9492081042f0361b05907cab50c8010300682e60ca410d58e921086488874000878d417840c0a2712081664390b0723623a137908000aa90f1a80f806b7007e6363b82f8ec624ae10e,
0x105cf99aa15d2ae5003047490d22a4484d908000878d41a4fe411bf821c2d19cc760871d4103fb20a180b9832904355fb85e09600826c840a40d86c4742c84e644489874000878d40ecf8c118751d4c51f0bad0861001e97d,
0x11761d4259758500ac839770285f18190605a080228422b71d888ab63040008810d1761d40200107c035b803f31b1dc17c763125708748504722e4348a912fdc26c8430a0ca410d50bc0d86c4742c90e80010f1a8079b8890,
0x10223a0f595b0c11d07487f00e21d5b1829190e8000d401f1f9d7939766cec0185a04010c00c8d0f80185987407c0342f0361b05915a8640081a048c7622239c088e83d656c304741d21fc0388756c60a460788740006a0d0,
0x18ec4441d80a0a81fc0388756c60a4610303415e4792e8740006a0bc91cfb01fc771aa0d86c4742c856e3b11108e0282a48f0fe01c43ab63052321d0001a83405dc7e0144e429bb367600c2f0361b05915a8640081a0488e7,
0x10ae0681e2fc002f042d8437403a96a02e2ba08c808142130ea4900021e408678cd0ea134008236e72423bc9108e0ec0505491e1fe3b00730644443ab630456e460361b11d0b243a000350bac280564209a0149065248215b,
0x110f24a1d0002b4408668bf0ea13409003522058458ad848b900d2ee0b000e3c05308e028ba90121460c3f88500e21dc29070284242d0209250e80015a2043345f8bb0ea1341c8036f6e09223246f4b6c2e0531b014401c12,
0x10fedcc0398316221d5b1821d324c119362ea4280a109874000810cf19a2ec3a84d0021915a9ef766b787381115822d9d85c0064da490002041842403b02203d488161162b6122e4034bb82f0582ea4048390a02842442807,
0x12ba58011c3a000408678cd1761d426ab5766250ec090072a448a01615acec061a092c4d8ba8480a8028001512043344186108a0ec1b81156aecc4a1d81200e54891402c2b4064966761702980392a1224a05a04010c00885,
0x13060009d91219a0497581a15822c4788c018d61980d109ab3c9aaee056cdc4280716221d5b1821d21602f43a000544989102021d41d81292a16e4c0e905c60d5b11010ae240a8076782d04083f01a0f81dc972140508490f,
0x1924000989282204045289a076045873d9064050b9907924000948fe1761d4088322e67d4158b36b805403b2c222c809b9132142495b4499346087482e9365281005b87524800131226404668bb0fa1d41d8120062c15b39e,
0x193a0282b0533ea00ca505a00e21d5b1829250e800131220404668be1761d42483b02200c8a4596c8135b3bf70346ba490002022644b8750740dc150115d62b04588f018d619804d3e65986c0248244bc468e9162ad8c10d4,
0x105d2864e33c0f243cad15d2c058c11c99875248000cf19a2ec3a84d0060ca4f30e2e84d64f82b01441c8083b028004830430412805981500e44443ab630524a1d000262440808cd1761f43a83b02200c1949e61d27c9a82b,
0x16e04182d83e0400342103f07928a4c9630f208e4943a00033c668bb0ea13427b64038b3605007268935de3b50fca3d3b832014b1cc28560a66310e80306e5282d17f2f8081168430020f8068b402a4417e3c156ce80c18ea,
0x11340ec088e9022e5073ade15822c469420484be490002223344d0480865dc15b0393a605d3b1407c080068450840fc001011a02ec3a84d0220111080301e1810f8d46020c97e4627825d09a982056ad88390174060c75014,
0x119a2ec3a84d023298ba1350004448090019a2681d8110401682180300214c1d8001760e0088030a600e4f8540004044c8970ea0e8150111d2e52248ab0192959804d3e65086c0320490498712f11b24800129222404668a5,
0x12a2444810cd1761341d0111cee500f1420484bc468aa1cc3a6490002223344d06293112400151222408668830c20ec1b8112947d41003e20cea40a49d2ec41c15ca994e158038030fc150054a86792908715c9470e800101,
0x195d2b4850142ea4265510e2b928e1d00019a2ec3a84d0226ecbe1770640b581ba8040634c0845084dc25403b8740009591119a2ec3d84d0700455a9d50c86dcf7cac9562159d8073412a19e07e0a81201e1362eb24a1d000,
0x1254444808cd0f6134018ab7280304888b66a5cc1938c1603ac17182924000ac13b2564a4888cd1061d426812006ada4ab3a2ea1081005b95e000810cd1761d42682f3126158183231a605d437007c080068450840fd9e00a,
0x10860b406ca5034030463306b0e304280716221c2a858874000ad1292223345287502401c45b35018ba59804d162b3d5b1359620ad7caf12e60c82ac920004ec95929222414808cd0ea134090037525d81f02b3ea5d00013b,
0x11600b8c12b62225741190e0003345d87c0242bc0638c1152d4c10b056d2d06900f1ae1702803664235a59cb2960528210200bc16c2c4af2b8564874a3924000668bb0ea1347381e728b99380eb05d2480014122243c6689b,
0x119a2ec3e3d90ae050019010ad2e25b98256c08c8890e00f1d8410760812da1d00019a2ec3a8326168800137b488170298d80a200e090576aa0683f0845f8f04753a005c5764900021e3486689705008c08805294081cf05b,
0x119a2ec0a91021ead8119832b8000890cd0f60c98b3a807c0342283f67802a5732b0b652c101059731da5d43a924000888cd1760e5de0d56362500408c034bf1e0ba01d40b8c115d56c08c8890e35c16c101052052e649000,
0x10825265ecbe9240006687b0252cc8497a0289dcbb90875a0c9978030a80f02c9047532f23b0412932f64900019a1ec1d2b53aa1919d80468c1a41b1cc7f8ff59e0540792ee574bc8ed2e8d705b040cac8290297324a1d000,
0x14e13009abad0825263b4bc97c174831092182300d1030ae00e5f85997b0ea490002503343d87800ed71901372260e44988a874000aa90005c0ac0d4a5118031ac39371ecc178a7726a421d6847064029978580aaea65e476,
0x12182300d1030ae00e5f85997a0006687b0f00a00387f640cc056850018c4045b0d0109c26013597c1748608c03440c2b80397e164194c17532f23b0412932f61d4920004006687b0f01fc03b300a0c805680c62022d7f808,
0x175acac84014988ea65e476082410a4cbd9240006687b02c2b425b1300411c050850fe01e61a6e2680ae610d6065304849037532f23b0412932f82b85d0072fc2ccbd8740006687b0f022a5a80c3042c15b2ab10e2125e05d,
0x10565d08481498c4125ec920004a86681211806804412778bf1e08ea7400b8c12b62225741190e98a356490002824a8668117783558d9ae748250042c2118068812fc7823a9d002e304ad88895d04643a62c920003343b032,
0x12ab328000c80ef3280002058ce3d978034b53248481498cbf1e0ba01d40b8c10b02c05743cab6046444870b498a5248205997b248000cd0bb31c01cc80b32f40012a19ae962005e7400b8c12b62225741190e98a4306a934,
0x126e13668acd0a2c84b99851a603c6a0d80aa16de08ea284090b28b056c60e494ca99b3421d4ce000554a112822404a203a51b0508b30242cb24800155284448518122c3328001462bd3280012e2b7328001102b132800104,
0x12564547e8b31360b409042040ce4822e8028e148101a118020860949a42c15b3c13063a990930284090b297330a1542dc3a92532a670002844a08901264ac015aab91f4e201617a7080ec0503c672ba1c281621613169002,
0x12ca5cc193210b73566549299c000a112905c0498ebf20820ac1010820af05c64d422a36098142048594b9985064c842dcca925338001562844a409042040ce4822e8028e148101a118224040550b62508643a92532800156,
0x13e60b08497a028a3c8204170a5ce494ca99b3400012b2502fc5e0b30ea15c1d82d5acc76203f20820ac1010b2104146c142048594b983264216e6acce995248001422521d80904163a0ac101372104141cbc15e224ca1024,
0x102c5215a8850665ec7d0071da22c163200231240417a15a2a844ae75d0ce4210209b0e166bcd61d60ba6985b0aa508121652e66146980f1a80c9908d899f0ea66cca92533800142252049802b964a18d982b526a1347d02b,
0x13e7368213850405ccc28d301e352494ca8740009f92b2502fc5d8b31361d42b83705a04404b305be5ed74148058ce5928f9092ad40144c09a5ccc2c929953361d00027e4ec9592817e2cc5205705a0440480326e07148adf,
0x1600dc89f2b964a7556806356a3e81617a10ab699c807002f3c8507e0780522894b20c10e6d90211a1702c85335c00e6c9422600c8123212ca3602e85192532a664cd874000a1129112ba004339128f3c1c8142707b88481c,
0x108c0b40088502c01c25b20004c448985007318c4988a218150018597b304a6e43a9240009487805c04653bb300e6803f054090029b12b57be1a4480245f84c04701a79e41080c3a995248000b31321d43a01102ca445688b,
0x199524a1d4ce0004a45982d0224dd8f29126a1380b35810a1fc03b2015a140063109be22c044de0a800c461490b21040d3d921842483103825372494ca874000948b30f0044802b5064b417fb0a925330001392524045f8b3,
0x11a80c8bc17526d3727017b0583e55ab660cc07c9e81e120520198ed7833861d4cb9a1336664cf99c000949021660441db1d340c41613dc5fa4d81597326e44c1903965642c840940a8050040032022302b01a5f904a6e4e0,
0x19b85ec160f956ad98348242844fe7249287532a66ccc0004a43b8760225cc1902b65642271ce29c104a6e4920004a459811029374000b31321dc3a8116781d8050069501ec2282d3025f01b835318625fb82f514fb8c2973,
0x11789c02ccde7b240e734e48253724900025204653bb300e6803f054090029b13cf2084040a4e58253704894156ad98348242844fe7243a995332490002521dc08bf67ea0fdb5bf7086fb8101365140acb98d4064cac84105,
0x15be0c99933015a5ed80148058ae5928f90c61542d85006c17a73cdc925336650002522cc3802d600ae592863660ad5381351f4e3015af0058be4b99892f40c96332f2921542c05b0a01701b05e9cf372494ca99a00094901,
0x1924000949190ed3a5384eb56b3a8848580b80d82f4e79b8000948786584dc808320720697889311a160861050413a08485b9cf248001290f00b99b1732f40c8161001f45299c8420413a02d8559cf32a66c3a0004a480872,
0x1120510114cf99d24a660001960b821020672411688140aa16e73cec2013a8bd02c1f4ad67743a997342668002521d674a7011a068808149da5ec160f90b01701b05e9cf372764cd0004a4381735140c81032b20a16e73cec,
0x1198aba7b0000be4027b000258ad6798000e261a788002305d2788002003fe788000e0356788000b093dd50399a89c27810b9de614b99361be0ca752ae200ad67705c0a00d82f0589cf372650002523b419bc12904fc0fc29,
0x19e53c67dcfc9f324a674cf0002c451c405acfc885ae55f82502d85e778020582b6162b087683329023c0f13f03f0a6794ce92532a7bcfc9f333e78cfb0004085884d2893e8000b89e13e40002e0453327c80019237e7c000,
0x100035ca0d0000035873d000001927f93f03f0a67e4929f2000589490400d421385672fca7e9780564d27f05b0aaef00408f03d3ee78cf49e532a4943a0002cc58ba588025224ac21da0cca40e60bcef00408f03c4fc0fc29,
0x19ef3d66543aa093ee78cf20004084a0085ac2322001a7e442c8150799524a824f2a0b406674fb00040809042040ce4822d10284242a85b87532e684f79ea0008107502459a8180028850a818001684c28180013809249502,
0x10002962050c9e5434000843c9139d31060b302a2d8140064082b81a118021de4f2a17426654f9a0d432824fb9e200008934a1400052107a140003a02b9e9424000fd5b8ce5e785907805001c5120415c0d08c010ef284109,
0x206a82517a2c00081515000268465140002600a50ba260003a8089f74480002b21944400078129444000305ad43a82d0199d4400015527143c0015459f4368650e
]

private theorem sym_edge_mem : (4, 13) ∈ E0 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem proof_ok :
    (origClauses E0).length ≤ 1344 ∧
    runWords 11 2047 64 stop proofWords (initDb (origClauses E0)) (origClauses E0).length false 0 0 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem refute (f : ℕ → Fin 3)
    (hE : ∀ e ∈ E0, f e.1 ≠ f e.2)
    (ha : (f 4).val = 0) (hb : (f 13).val = 1) : False :=
  checkWords_sound (asgn f) (origClauses E0) proofWords
    (fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact orig_sat f E0 hE ha hb _ (List.getElem_mem hi))
    proof_ok.1 proof_ok.2

end PEqualNP.Outside.L_lib_27690

theorem PEqualNP.Outside.L_lib_27690 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 9), (0, 12), (0, 31), (0, 44), (1, 9), (1, 21), (1, 27), (1, 53), (2, 9), (2, 25), (2, 31), (2, 53), (3, 14), (3, 18), (3, 30), (3, 35), (4, 13), (4, 37), (4, 39), (5, 12), (5, 34), (5, 44), (6, 9), (6, 12), (6, 21), (6, 57), (7, 11), (7, 25), (7, 29), (7, 56), (8, 17), (8, 28), (8, 32), (8, 37), (10, 13), (10, 38), (10, 48), (11, 16), (11, 21), (11, 57), (12, 20), (13, 17), (13, 23), (13, 26), (13, 28), (13, 40), (13, 41), (13, 47), (13, 51), (13, 55), (14, 27), (14, 49), (14, 53), (15, 23), (15, 33), (15, 38), (15, 40), (16, 29), (16, 45), (16, 50), (17, 24), (18, 26), (18, 36), (18, 43), (18, 47), (18, 49), (19, 25), (19, 31), (19, 42), (19, 56), (20, 34), (20, 57), (21, 56), (22, 38), (22, 40), (22, 41), (22, 48), (23, 36), (24, 37), (24, 39), (24, 51), (25, 35), (26, 38), (27, 42), (27, 56), (28, 48), (29, 30), (29, 35), (30, 33), (30, 50), (31, 52), (32, 41), (32, 48), (32, 55), (33, 34), (34, 43), (34, 45), (34, 50), (34, 54), (35, 53), (36, 39), (36, 51), (37, 55), (39, 47), (42, 49), (42, 52), (43, 46), (44, 52), (44, 54), (45, 57), (46, 49), (46, 52), (46, 54)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, h⟩
  let c0 : Fin 3 := ⟨0, by decide⟩
  let c1 : Fin 3 := ⟨1, by decide⟩
  let f1 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_27690.swap (col 4) c0 (col v)
  have hf1 : ∀ e ∈ PEqualNP.Outside.L_lib_27690.E0, f1 e.1 ≠ f1 e.2 := fun e he => PEqualNP.Outside.L_lib_27690.swap_ne (h e he)
  have hf1a : f1 4 = c0 := by simp [f1, PEqualNP.Outside.L_lib_27690.swap]
  have hf1ab : f1 13 ≠ c0 := by
    intro heq
    exact hf1 (4, 13) PEqualNP.Outside.L_lib_27690.sym_edge_mem (hf1a.trans heq.symm)
  let f2 : ℕ → Fin 3 := fun v => PEqualNP.Outside.L_lib_27690.swap (f1 13) c1 (f1 v)
  have hf2 : ∀ e ∈ PEqualNP.Outside.L_lib_27690.E0, f2 e.1 ≠ f2 e.2 := fun e he => PEqualNP.Outside.L_lib_27690.swap_ne (hf1 e he)
  have hf2a : (f2 4).val = 0 := by
    have h01 : c0 ≠ c1 := by decide
    have hne : c0 ≠ f1 13 := Ne.symm hf1ab
    have hval : f2 4 = c0 := by simp [f2, PEqualNP.Outside.L_lib_27690.swap, hf1a, hne, h01]
    rw [hval]
  have hf2b : (f2 13).val = 1 := by
    have hval : f2 13 = c1 := by simp [f2, PEqualNP.Outside.L_lib_27690.swap]
    rw [hval]
  exact PEqualNP.Outside.L_lib_27690.refute f2 hf2 hf2a hf2b
