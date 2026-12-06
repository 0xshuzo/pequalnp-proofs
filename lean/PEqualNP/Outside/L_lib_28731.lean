import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28731_aux

def beadStepList (states : List (Fin 3 × Nat)) (dom : List (Fin 3)) : List (Fin 3 × Nat) :=
  states.flatMap (fun s =>
    (dom.filter (fun c => c != s.1)).map (fun c => (c, s.2 + (if c.val = 2 then 1 else 0))))

def beadStates (domains : List (List (Fin 3))) (pin : Fin 3) : List (Fin 3 × Nat) :=
  let starts := (domains.headD []).filter (fun c => c == pin)
  let init : List (Fin 3 × Nat) := starts.map (fun c => (c, if c.val = 2 then 1 else 0))
  (domains.drop 1).foldl beadStepList init

def beadHist (domains : List (List (Fin 3))) (pin : Fin 3) : List Nat :=
  let closed := (beadStates domains pin).filter (fun s => s.1 != pin)
  (List.range (domains.length + 1)).map (fun k => (closed.filter (fun s => s.2 == k)).length)

def countColor (dom : List (Fin 3)) (c : Fin 3) : Nat :=
  (dom.filter (fun d => d == c)).length

def dpInitFn (d0 : List (Fin 3)) (pin : Fin 3) : Fin 3 → Nat → Nat :=
  fun c k =>
    if c = pin ∧ k = (if pin.val = 2 then 1 else 0) then countColor d0 pin else 0

def dpStepFn (f : Fin 3 → Nat → Nat) (dom : List (Fin 3)) : Fin 3 → Nat → Nat :=
  fun c k =>
    match c with
    | ⟨0, _⟩ => countColor dom 0 * (f 1 k + f 2 k)
    | ⟨1, _⟩ => countColor dom 1 * (f 0 k + f 2 k)
    | ⟨2, _⟩ => match k with
      | 0 => 0
      | k' + 1 => countColor dom 2 * (f 0 k' + f 1 k')

def dpRunFn (domains : List (List (Fin 3))) (pin : Fin 3) : Fin 3 → Nat → Nat :=
  (domains.drop 1).foldl dpStepFn (dpInitFn (domains.headD []) pin)

def dpClosedFn (f : Fin 3 → Nat → Nat) (pin : Fin 3) (k : Nat) : Nat :=
  match pin with
  | ⟨0, _⟩ => f 1 k + f 2 k
  | ⟨1, _⟩ => f 0 k + f 2 k
  | ⟨2, _⟩ => f 0 k + f 1 k

def listAdd (a b : List Nat) : List Nat :=
  List.zipWith (· + ·) a b

def listScale (m : Nat) (a : List Nat) : List Nat :=
  a.map (fun x => m * x)

def listShift (L : Nat) (a : List Nat) : List Nat :=
  (0 :: a).take L

def dpInitList (L : Nat) (d0 : List (Fin 3)) (pin : Fin 3) :
    List Nat × List Nat × List Nat :=
  let z := List.replicate L 0
  let cnt := countColor d0 pin
  let p0 := (List.range L).map (fun k => if pin = 0 ∧ k = 0 then cnt else 0)
  let p1 := (List.range L).map (fun k => if pin = 1 ∧ k = 0 then cnt else 0)
  let p2 := (List.range L).map (fun k => if pin = 2 ∧ k = 1 then cnt else 0)
  let _ := z
  (p0, p1, p2)

def dpStepList (L : Nat) (st : List Nat × List Nat × List Nat) (dom : List (Fin 3)) :
    List Nat × List Nat × List Nat :=
  let (p0, p1, p2) := st
  let q0 := listScale (countColor dom 0) (listAdd p1 p2)
  let q1 := listScale (countColor dom 1) (listAdd p0 p2)
  let q2 := listScale (countColor dom 2) (listShift L (listAdd p0 p1))
  (q0, q1, q2)

def beadHistDP (domains : List (List (Fin 3))) (pin : Fin 3) : List Nat :=
  let L := domains.length + 1
  let (p0, p1, p2) := (domains.drop 1).foldl (dpStepList L) (dpInitList L (domains.headD []) pin)
  match pin with
  | ⟨0, _⟩ => listAdd p1 p2
  | ⟨1, _⟩ => listAdd p0 p2
  | ⟨2, _⟩ => listAdd p0 p1

def stateCount (states : List (Fin 3 × Nat)) (c : Fin 3) (k : Nat) : Nat :=
  (states.filter (fun s => s.1 == c && s.2 == k)).length

private lemma filter_single_state (dom : List (Fin 3)) (s : Fin 3 × Nat) (c : Fin 3) (k : Nat) :
    (((dom.filter (fun d => d != s.1)).map
      (fun d => (d, s.2 + (if d.val = 2 then 1 else 0)))).filter
      (fun t => t.1 == c && t.2 == k)).length =
    if s.1 ≠ c ∧ s.2 + (if c.val = 2 then 1 else 0) = k then countColor dom c else 0 := by
  induction dom with
  | nil => simp [countColor]
  | cons d ds ih =>
    simp only [List.filter_cons, countColor] at ih ⊢
    by_cases h1 : d != s.1
    · simp only [h1, ↓reduceIte, List.map_cons, List.filter_cons]
      have hne : d ≠ s.1 := by simpa using h1
      by_cases h2 : d == c
      · have heq : d = c := by simpa using h2
        subst heq
        by_cases h3 : s.2 + (if d.val = 2 then 1 else 0) = k
        · have hne' : s.1 ≠ d := Ne.symm hne
          simp [h3, hne', ih]
        · simp [h3, ih]
      · simp [h2, ih]
    · have heq1 : d = s.1 := by simpa using h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases h2 : d == c
      · have heq2 : d = c := by simpa using h2
        have hsc : s.1 = c := heq1.symm.trans heq2
        simp [hsc]
      · simp [h2]

private lemma stateCount_step (states : List (Fin 3 × Nat)) (dom : List (Fin 3))
    (c : Fin 3) (k : Nat) :
    stateCount (beadStepList states dom) c k = dpStepFn (stateCount states) dom c k := by
  induction states with
  | nil =>
    rcases c with ⟨cv, hcv⟩
    match cv, hcv with
    | 0, _ => simp [stateCount, beadStepList, dpStepFn]
    | 1, _ => simp [stateCount, beadStepList, dpStepFn]
    | 2, _ =>
      cases k <;> simp [stateCount, beadStepList, dpStepFn]
  | cons s ss ih =>
    unfold stateCount beadStepList at ih ⊢
    rw [List.flatMap_cons, List.filter_append, List.length_append, filter_single_state]
    rw [show ((ss.flatMap fun s =>
        (dom.filter fun c => c != s.1).map fun c =>
          (c, s.2 + if c.val = 2 then 1 else 0)).filter
        fun s => s.1 == c && s.2 == k).length =
      dpStepFn (stateCount ss) dom c k from ih]
    rcases s with ⟨sc, sk⟩
    rcases c with ⟨cv, hcv⟩
    rcases sc with ⟨sv, hsv⟩
    match cv, hcv with
    | 0, _ =>
      simp only [dpStepFn, stateCount, List.filter_cons]
      match sv, hsv with
      | 0, _ => simp
      | 1, _ =>
        by_cases hk : sk = k
        · subst hk; simp [Nat.mul_add]; omega
        · simp [hk]
      | 2, _ =>
        by_cases hk : sk = k
        · subst hk; simp [Nat.mul_add]; omega
        · simp [hk]
    | 1, _ =>
      simp only [dpStepFn, stateCount, List.filter_cons]
      match sv, hsv with
      | 0, _ =>
        by_cases hk : sk = k
        · subst hk; simp [Nat.mul_add]; omega
        · simp [hk]
      | 1, _ => simp
      | 2, _ =>
        by_cases hk : sk = k
        · subst hk; simp [Nat.mul_add]; omega
        · simp [hk]
    | 2, _ =>
      cases k with
      | zero =>
        simp [dpStepFn]
      | succ k' =>
        simp only [dpStepFn, stateCount, List.filter_cons]
        match sv, hsv with
        | 0, _ =>
          by_cases hk : sk = k'
          · subst hk; simp [Nat.mul_add]; omega
          · simp [hk]
        | 1, _ =>
          by_cases hk : sk = k'
          · subst hk; simp [Nat.mul_add]; omega
          · simp [hk]
        | 2, _ => simp

private lemma stateCount_foldl (ds : List (List (Fin 3))) (states : List (Fin 3 × Nat))
    (f : Fin 3 → Nat → Nat) (hf : ∀ c k, stateCount states c k = f c k) :
    ∀ c k, stateCount (ds.foldl beadStepList states) c k = ds.foldl dpStepFn f c k := by
  induction ds generalizing states f with
  | nil => exact hf
  | cons d ds ih =>
    intro c k
    simp only [List.foldl_cons]
    apply ih (beadStepList states d) (dpStepFn f d)
    intro c' k'
    rw [stateCount_step]
    rcases c' with ⟨cv, hcv⟩
    match cv, hcv with
    | 0, _ => simp [dpStepFn, hf]
    | 1, _ => simp [dpStepFn, hf]
    | 2, _ =>
      cases k' with
      | zero => rfl
      | succ j => simp [dpStepFn, hf]

private lemma stateCount_init (d0 : List (Fin 3)) (pin : Fin 3) (c : Fin 3) (k : Nat) :
    stateCount (((d0.filter (fun x => x == pin)).map
      (fun x => (x, if x.val = 2 then 1 else 0)))) c k = dpInitFn d0 pin c k := by
  induction d0 with
  | nil => simp [stateCount, dpInitFn, countColor]
  | cons d ds ih =>
    simp only [List.filter_cons, dpInitFn, countColor] at ih ⊢
    by_cases hd : d == pin
    · have hdeq : d = pin := by simpa using hd
      subst hdeq
      simp only [hd, ↓reduceIte, List.map_cons, stateCount, List.filter_cons]
      by_cases hck : d = c ∧ (if d.val = 2 then 1 else 0) = k
      · rcases hck with ⟨rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.length_cons]
        have hih : stateCount ((ds.filter (fun x => x == d)).map
            (fun x => (x, if x.val = 2 then 1 else 0))) d (if d.val = 2 then 1 else 0) =
            (ds.filter (fun x => x == d)).length := by
          simpa [dpInitFn, countColor] using ih
        unfold stateCount at hih
        simp [hih]
      · have hb : (d == c && ((if d.val = 2 then 1 else 0) == k)) = false := by
          by_cases h1 : d = c
          · subst h1
            have h2 : (if d.val = 2 then 1 else 0) ≠ k := fun h => hck ⟨rfl, h⟩
            simp [h2]
          · simp [h1]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        have hck' : ¬ (c = d ∧ k = (if d.val = 2 then 1 else 0)) := by
          intro ⟨h1, h2⟩; exact hck ⟨h1.symm, h2.symm⟩
        simp only [hck', ↓reduceIte]
        simpa [stateCount, hck'] using ih
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact ih

lemma stateCount_beadStates (domains : List (List (Fin 3))) (pin : Fin 3) (c : Fin 3) (k : Nat) :
    stateCount (beadStates domains pin) c k = dpRunFn domains pin c k := by
  unfold beadStates dpRunFn
  exact stateCount_foldl (domains.drop 1) _ _ (stateCount_init (domains.headD []) pin) c k

private lemma closed_filter_count (states : List (Fin 3 × Nat)) (pin : Fin 3) (k : Nat) :
    (((states.filter (fun s => s.1 != pin)).filter (fun s => s.2 == k)).length) =
    dpClosedFn (stateCount states) pin k := by
  induction states with
  | nil =>
    rcases pin with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ | 1, _ | 2, _ => simp [dpClosedFn, stateCount]
  | cons s ss ih =>
    rcases s with ⟨⟨sv, hsv⟩, sk⟩
    rcases pin with ⟨pv, hpv⟩
    simp only [List.filter_cons, dpClosedFn, stateCount] at ih ⊢
    match pv, hpv, sv, hsv with
    | 0, _, 0, _ => simpa using ih
    | 0, _, 1, _ =>
      by_cases hk : sk = k
      · subst hk; simp at ih ⊢; omega
      · simp [hk] at ih ⊢; exact ih
    | 0, _, 2, _ =>
      by_cases hk : sk = k
      · subst hk; simp at ih ⊢; omega
      · simp [hk] at ih ⊢; exact ih
    | 1, _, 0, _ =>
      by_cases hk : sk = k
      · subst hk; simp at ih ⊢; omega
      · simp [hk] at ih ⊢; exact ih
    | 1, _, 1, _ => simpa using ih
    | 1, _, 2, _ =>
      by_cases hk : sk = k
      · subst hk; simp at ih ⊢; omega
      · simp [hk] at ih ⊢; exact ih
    | 2, _, 0, _ =>
      by_cases hk : sk = k
      · subst hk; simp at ih ⊢; omega
      · simp [hk] at ih ⊢; exact ih
    | 2, _, 1, _ =>
      by_cases hk : sk = k
      · subst hk; simp at ih ⊢; omega
      · simp [hk] at ih ⊢; exact ih
    | 2, _, 2, _ => simpa using ih

lemma beadHist_getElem!_eq_dpClosedFn (domains : List (List (Fin 3))) (pin : Fin 3)
    (k : Nat) (hk : k < domains.length + 1) :
    (beadHist domains pin)[k]! = dpClosedFn (dpRunFn domains pin) pin k := by
  unfold beadHist
  have hlen : k < ((List.range (domains.length + 1)).map
      (fun j => (((beadStates domains pin).filter (fun s => s.1 != pin)).filter
        (fun s => s.2 == j)).length)).length := by
    simp [hk]
  rw [getElem!_pos _ k hlen]
  simp only [List.getElem_map, List.getElem_range]
  rw [closed_filter_count]
  rcases pin with ⟨pv, hpv⟩
  match pv, hpv with
  | 0, _ | 1, _ | 2, _ =>
    simp [dpClosedFn, stateCount_beadStates]

private lemma listAdd_len (a b : List Nat) (h : a.length = b.length) :
    (listAdd a b).length = a.length := by
  unfold listAdd; simp [h]

private lemma listAdd_get (a b : List Nat) (k : Nat) (ha : k < a.length) (hb : k < b.length) :
    (listAdd a b)[k]! = a[k]! + b[k]! := by
  unfold listAdd
  have h1 : k < (List.zipWith (· + ·) a b).length := by simp [ha, hb]
  rw [getElem!_pos _ k h1, getElem!_pos _ k ha, getElem!_pos _ k hb]
  simp

private lemma listScale_len (m : Nat) (a : List Nat) : (listScale m a).length = a.length := by
  unfold listScale; simp

private lemma listScale_get (m : Nat) (a : List Nat) (k : Nat) (ha : k < a.length) :
    (listScale m a)[k]! = m * a[k]! := by
  unfold listScale
  have h1 : k < (a.map (fun x => m * x)).length := by simp [ha]
  rw [getElem!_pos _ k h1, getElem!_pos _ k ha]
  simp

private lemma listShift_len (L : Nat) (a : List Nat) (ha : a.length = L) :
    (listShift L a).length = L := by
  unfold listShift; simp [ha]

private lemma listShift_get (L : Nat) (a : List Nat) (ha : a.length = L) (k : Nat) (hk : k < L) :
    (listShift L a)[k]! = match k with | 0 => 0 | j + 1 => a[j]! := by
  unfold listShift
  have h1 : k < ((0 :: a).take L).length := by simp [ha, hk]
  rw [getElem!_pos _ k h1, List.getElem_take]
  cases k with
  | zero => rfl
  | succ j =>
    have hj : j < a.length := by omega
    simp only [List.getElem_cons_succ]
    exact (getElem!_pos a j hj).symm

private lemma dpStepList_invar (L : Nat) (ds : List (List (Fin 3)))
    (st : List Nat × List Nat × List Nat) (f : Fin 3 → Nat → Nat)
    (hl : st.1.length = L ∧ st.2.1.length = L ∧ st.2.2.length = L)
    (hmatch : ∀ k < L, st.1[k]! = f 0 k ∧ st.2.1[k]! = f 1 k ∧ st.2.2[k]! = f 2 k) :
    let res := ds.foldl (dpStepList L) st
    let fres := ds.foldl dpStepFn f
    (res.1.length = L ∧ res.2.1.length = L ∧ res.2.2.length = L) ∧
    (∀ k < L, res.1[k]! = fres 0 k ∧ res.2.1[k]! = fres 1 k ∧ res.2.2[k]! = fres 2 k) := by
  induction ds generalizing st f with
  | nil => exact ⟨hl, hmatch⟩
  | cons d ds ih =>
    simp only [List.foldl_cons]
    apply ih (dpStepList L st d) (dpStepFn f d)
    · rcases st with ⟨p0, p1, p2⟩
      rcases hl with ⟨h0, h1, h2⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [dpStepList, listScale_len, listAdd_len, h1, h2]
      · simp [dpStepList, listScale_len, listAdd_len, h0, h2]
      · simp [dpStepList, listScale_len, listShift_len, listAdd_len, h0, h1]
    · intro k hk
      rcases st with ⟨p0, p1, p2⟩
      dsimp only at hl hmatch
      rcases hl with ⟨h0, h1, h2⟩
      have hm := hmatch k hk
      have h0k : k < p0.length := by omega
      have h1k : k < p1.length := by omega
      have h2k : k < p2.length := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [dpStepList, dpStepFn]
        rw [listScale_get _ _ _ (by simp [listAdd_len, h1, h2, hk])]
        rw [listAdd_get _ _ _ h1k h2k, hm.2.1, hm.2.2]
      · simp only [dpStepList, dpStepFn]
        rw [listScale_get _ _ _ (by simp [listAdd_len, h0, h2, hk])]
        rw [listAdd_get _ _ _ h0k h2k, hm.1, hm.2.2]
      · simp only [dpStepList, dpStepFn]
        have hlen01 : (listAdd p0 p1).length = L := by rw [listAdd_len _ _ (by omega), h0]
        rw [listScale_get _ _ _ (by rw [listShift_len _ _ hlen01]; exact hk)]
        rw [listShift_get _ _ hlen01 k hk]
        cases k with
        | zero => simp
        | succ j =>
          dsimp only
          have hj : j < L := by omega
          have hmj := hmatch j hj
          rw [listAdd_get _ _ _ (by omega) (by omega), hmj.1, hmj.2.1]

theorem beadHist_eq_beadHistDP (domains : List (List (Fin 3))) (pin : Fin 3) :
    beadHist domains pin = beadHistDP domains pin := by
  let L := domains.length + 1
  have hinit_len :
      (dpInitList L (domains.headD []) pin).1.length = L ∧
      (dpInitList L (domains.headD []) pin).2.1.length = L ∧
      (dpInitList L (domains.headD []) pin).2.2.length = L := by
    simp [dpInitList]
  have hinit_match : ∀ k < L,
      (dpInitList L (domains.headD []) pin).1[k]! = dpInitFn (domains.headD []) pin 0 k ∧
      (dpInitList L (domains.headD []) pin).2.1[k]! = dpInitFn (domains.headD []) pin 1 k ∧
      (dpInitList L (domains.headD []) pin).2.2[k]! = dpInitFn (domains.headD []) pin 2 k := by
    intro k hk
    have h0 : k < ((List.range L).map (fun j => if pin = 0 ∧ j = 0 then countColor (domains.headD []) pin else 0)).length := by
      simp [hk]
    have h1 : k < ((List.range L).map (fun j => if pin = 1 ∧ j = 0 then countColor (domains.headD []) pin else 0)).length := by
      simp [hk]
    have h2 : k < ((List.range L).map (fun j => if pin = 2 ∧ j = 1 then countColor (domains.headD []) pin else 0)).length := by
      simp [hk]
    refine ⟨?_, ?_, ?_⟩
    · simp only [dpInitList, dpInitFn]
      rw [getElem!_pos _ k h0]
      simp only [List.getElem_map, List.getElem_range]
      rcases pin with ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
    · simp only [dpInitList, dpInitFn]
      rw [getElem!_pos _ k h1]
      simp only [List.getElem_map, List.getElem_range]
      rcases pin with ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
    · simp only [dpInitList, dpInitFn]
      rw [getElem!_pos _ k h2]
      simp only [List.getElem_map, List.getElem_range]
      rcases pin with ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
  have hfold := dpStepList_invar L (domains.drop 1)
    (dpInitList L (domains.headD []) pin) (dpInitFn (domains.headD []) pin)
    hinit_len hinit_match
  rcases hres : (domains.drop 1).foldl (dpStepList L) (dpInitList L (domains.headD []) pin) with
    ⟨p0, p1, p2⟩
  dsimp only at hfold
  rw [hres] at hfold
  dsimp only at hfold
  rcases hfold with ⟨⟨h0, h1, h2⟩, hmatch⟩
  have hlen_lhs : (beadHist domains pin).length = L := by
    simp [beadHist, L]
  have hlen_rhs : (beadHistDP domains pin).length = L := by
    unfold beadHistDP
    dsimp only
    rw [hres]
    dsimp only
    rcases pin with ⟨pv, hpv⟩
    match pv, hpv with
    | 0, _ => rw [listAdd_len _ _ (by omega), h1]
    | 1, _ => rw [listAdd_len _ _ (by omega), h0]
    | 2, _ => rw [listAdd_len _ _ (by omega), h0]
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  have hkL : k < L := by omega
  have hlhs : (beadHist domains pin)[k] = (beadHist domains pin)[k]! :=
    (getElem!_pos _ k hk1).symm
  have hrhs : (beadHistDP domains pin)[k] = (beadHistDP domains pin)[k]! :=
    (getElem!_pos _ k hk2).symm
  rw [hlhs, hrhs, beadHist_getElem!_eq_dpClosedFn domains pin k hkL]
  unfold beadHistDP
  dsimp only
  rw [hres]
  dsimp only
  have hm := hmatch k hkL
  rcases pin with ⟨pv, hpv⟩
  match pv, hpv with
  | 0, _ =>
    simp only [dpClosedFn, dpRunFn]
    rw [listAdd_get _ _ _ (by omega) (by omega)]
    exact (congrArg₂ (· + ·) hm.2.1 hm.2.2).symm
  | 1, _ =>
    simp only [dpClosedFn, dpRunFn]
    rw [listAdd_get _ _ _ (by omega) (by omega)]
    exact (congrArg₂ (· + ·) hm.1 hm.2.2).symm
  | 2, _ =>
    simp only [dpClosedFn, dpRunFn]
    rw [listAdd_get _ _ _ (by omega) (by omega)]
    exact (congrArg₂ (· + ·) hm.1 hm.2.1).symm

def SymUni (g : Int → Nat) : Prop :=
  (∀ m : Int, g (-m) = g m) ∧ (∀ m : Nat, g ((m : Int) + 2) ≤ g (m : Int))

def U0Uni (f : Int → Nat) : Prop :=
  ∀ m : Nat, f ((m : Int) + 2) + f (-((m : Int) + 2)) ≤ f (m : Int) + f (-(m : Int))

def opA (f : Int → Nat) (m : Int) : Nat :=
  f (1 - m)

def opF (f : Int → Nat) (m : Int) : Nat :=
  2 * f (m - 1) + f (1 - m)

def bE (k : Nat) (m : Int) : Nat :=
  if -(k : Int) ≤ m ∧ m ≤ (k : Int) ∧ (m + (k : Int)) % 2 = 0 then 1 else 0

def bO (k : Nat) (m : Int) : Nat :=
  bE k (1 - m)

def bR (k : Nat) (m : Int) : Nat :=
  if 1 - (k : Int) ≤ m ∧ m ≤ 1 + (k : Int) ∧ (m + (k : Int) + 1) % 2 = 0 then
    ((m + (k : Int) + 1) / 2).toNat
  else 0

def bRbar (k : Nat) (m : Int) : Nat :=
  bR k (1 - m)

def basisFn (tag k : Nat) (m : Int) : Nat :=
  match tag with
  | 0 => bE k m
  | 1 => bO k m
  | 2 => bR k m
  | _ => bRbar k m

def evalComb (L : List (Nat × Nat × Nat)) (m : Int) : Nat :=
  (L.map (fun t => t.2.2 * basisFn t.1 t.2.1 m)).sum

def InCone (f : Int → Nat) : Prop :=
  ∃ D : Nat, 0 < D ∧ ∃ L : List (Nat × Nat × Nat), ∀ m : Int, D * f m = evalComb L m

private lemma opA_bE (k : Nat) (m : Int) : opA (bE k) m = bO k m := rfl

private lemma opA_bO (k : Nat) (m : Int) : opA (bO k) m = bE k m := by
  unfold opA bO
  have h : 1 - (1 - m) = m := by omega
  rw [h]

private lemma opA_bR (k : Nat) (m : Int) : opA (bR k) m = bRbar k m := rfl

private lemma opA_bRbar (k : Nat) (m : Int) : opA (bRbar k) m = bR k m := by
  unfold opA bRbar
  have h : 1 - (1 - m) = m := by omega
  rw [h]

private lemma opF_bE (k : Nat) (m : Int) : opF (bE k) m = 3 * bO k m := by
  unfold opF bO bE
  split_ifs <;> omega

private lemma opF_bR (k : Nat) (m : Int) :
    opF (bR k) m = k * bO (k + 1) m + bR (k + 1) m := by
  unfold opF bO bE bR
  split_ifs <;> omega

private lemma opF_bRbar_zero (m : Int) :
    opF (bRbar 0) m = 3 * bO 0 m := by
  unfold opF bRbar bR bO bE
  split_ifs <;> omega

private lemma opF_bRbar_succ (k : Nat) (m : Int) :
    opF (bRbar (k + 1)) m = (k + 4) * bO (k + 1) m + bRbar k m := by
  unfold opF bRbar bR bO bE
  split_ifs <;> omega

private lemma opF_bO_zero (m : Int) :
    opF (bO 0) m = bR 1 m := by
  unfold opF bO bE bR
  split_ifs <;> omega

private lemma opF_bO_one (m : Int) :
    3 * opF (bO 1) m = 2 * bR 2 m + 1 * bE 1 m + 4 * bO 0 m := by
  unfold opF bO bE bR
  split_ifs <;> omega

private lemma opF_bO_succ_succ (k : Nat) (m : Int) :
    (k + 4) * opF (bO (k + 2)) m =
    2 * bR (k + 3) m + (k + 2) * bE (k + 2) m + 4 * bO (k + 1) m + 2 * bRbar k m := by
  unfold opF bO bE bRbar bR
  split_ifs <;> omega

private lemma u0Uni_bE (k : Nat) : U0Uni (bE k) := by
  intro m; unfold bE; split_ifs <;> omega

private lemma u0Uni_bO (k : Nat) : U0Uni (bO k) := by
  intro m; unfold bO bE; split_ifs <;> omega

private lemma u0Uni_bR (k : Nat) : U0Uni (bR k) := by
  intro m; unfold bR; split_ifs <;> omega

private lemma u0Uni_bRbar (k : Nat) : U0Uni (bRbar k) := by
  intro m; unfold bRbar bR; split_ifs <;> omega

private lemma u0Uni_basisFn (tag k : Nat) : U0Uni (basisFn tag k) := by
  match tag with
  | 0 => exact u0Uni_bE k
  | 1 => exact u0Uni_bO k
  | 2 => exact u0Uni_bR k
  | _ + 3 => exact u0Uni_bRbar k

private lemma evalComb_append (L1 L2 : List (Nat × Nat × Nat)) (m : Int) :
    evalComb (L1 ++ L2) m = evalComb L1 m + evalComb L2 m := by
  unfold evalComb
  rw [List.map_append, List.sum_append]

private def scaleComb (c : Nat) (L : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  L.map (fun t => (t.1, t.2.1, c * t.2.2))

private lemma evalComb_scale (c : Nat) (L : List (Nat × Nat × Nat)) (m : Int) :
    evalComb (scaleComb c L) m = c * evalComb L m := by
  induction L with
  | nil => simp [evalComb, scaleComb]
  | cons t ts ih =>
    unfold evalComb scaleComb at ih ⊢
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    rw [← ih, Nat.mul_assoc]

private lemma u0Uni_evalComb (L : List (Nat × Nat × Nat)) : U0Uni (evalComb L) := by
  induction L with
  | nil => intro m; simp [evalComb]
  | cons t ts ih =>
    intro m
    have hb := u0Uni_basisFn t.1 t.2.1 m
    have hts := ih m
    unfold evalComb at hts ⊢
    simp only [List.map_cons, List.sum_cons]
    have hmul : t.2.2 * (basisFn t.1 t.2.1 ((m : Int) + 2) + basisFn t.1 t.2.1 (-((m : Int) + 2))) ≤
        t.2.2 * (basisFn t.1 t.2.1 (m : Int) + basisFn t.1 t.2.1 (-(m : Int))) :=
      Nat.mul_le_mul_left t.2.2 hb
    rw [Nat.mul_add, Nat.mul_add] at hmul
    omega

private lemma u0Uni_of_inCone {f : Int → Nat} (hf : InCone f) : U0Uni f := by
  rcases hf with ⟨D, hD, L, hL⟩
  intro m
  have hcomb := u0Uni_evalComb L m
  have h1 := hL ((m : Int) + 2)
  have h2 := hL (-((m : Int) + 2))
  have h3 := hL (m : Int)
  have h4 := hL (-(m : Int))
  have hmul : D * (f ((m : Int) + 2) + f (-((m : Int) + 2))) ≤
      D * (f (m : Int) + f (-(m : Int))) := by
    rw [Nat.mul_add, Nat.mul_add, h1, h2, h3, h4]
    exact hcomb
  exact Nat.le_of_mul_le_mul_left hmul hD

private def swapTagA (tag : Nat) : Nat :=
  match tag with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

private lemma opA_basisFn (tag k : Nat) (m : Int) :
    opA (basisFn tag k) m = basisFn (swapTagA tag) k m := by
  match tag with
  | 0 => exact opA_bE k m
  | 1 => exact opA_bO k m
  | 2 => exact opA_bR k m
  | _ + 3 => exact opA_bRbar k m

private lemma inCone_opA {f : Int → Nat} (hf : InCone f) : InCone (opA f) := by
  rcases hf with ⟨D, hD, L, hL⟩
  refine ⟨D, hD, L.map (fun t => (swapTagA t.1, t.2.1, t.2.2)), ?_⟩
  intro m
  have hm := hL (1 - m)
  unfold opA
  rw [hm]
  clear hL hm
  induction L with
  | nil => simp [evalComb]
  | cons t ts ih =>
    unfold evalComb at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    have h1 := opA_basisFn t.1 t.2.1 m
    unfold opA at h1
    rw [h1]

private lemma inCone_opF_basis (tag k : Nat) : InCone (opF (basisFn tag k)) := by
  match tag with
  | 0 =>
    refine ⟨1, by omega, [(1, k, 3)], ?_⟩
    intro m
    have h : basisFn 0 k = bE k := rfl
    rw [h, opF_bE]
    simp [evalComb, basisFn]
  | 1 =>
    cases k with
    | zero =>
      refine ⟨1, by omega, [(2, 1, 1)], ?_⟩
      intro m
      have h : basisFn 1 0 = bO 0 := rfl
      rw [h, opF_bO_zero]
      simp [evalComb, basisFn]
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨3, by omega, [(2, 2, 2), (0, 1, 1), (1, 0, 4)], ?_⟩
        intro m
        have h : basisFn 1 1 = bO 1 := rfl
        rw [h, opF_bO_one]
        simp [evalComb, basisFn]
        omega
      | succ j =>
        refine ⟨j + 4, by omega, [(2, j + 3, 2), (0, j + 2, j + 2), (1, j + 1, 4), (3, j, 2)], ?_⟩
        intro m
        have h : basisFn 1 (j + 2) = bO (j + 2) := rfl
        rw [h, opF_bO_succ_succ]
        simp [evalComb, basisFn]
        omega
  | 2 =>
    refine ⟨1, by omega, [(1, k + 1, k), (2, k + 1, 1)], ?_⟩
    intro m
    have h : basisFn 2 k = bR k := rfl
    rw [h, opF_bR]
    simp [evalComb, basisFn]
  | n + 3 =>
    cases k with
    | zero =>
      refine ⟨1, by omega, [(1, 0, 3)], ?_⟩
      intro m
      have h : basisFn (n + 3) 0 = bRbar 0 := rfl
      rw [h, opF_bRbar_zero]
      simp [evalComb, basisFn]
    | succ j =>
      refine ⟨1, by omega, [(1, j + 1, j + 4), (3, j, 1)], ?_⟩
      intro m
      have h : basisFn (n + 3) (j + 1) = bRbar (j + 1) := rfl
      rw [h, opF_bRbar_succ]
      simp [evalComb, basisFn]

private lemma inCone_opF_evalComb (L : List (Nat × Nat × Nat)) : InCone (opF (evalComb L)) := by
  induction L with
  | nil =>
    refine ⟨1, by omega, [], ?_⟩
    intro m; simp [opF, evalComb]
  | cons t ts ih =>
    rcases inCone_opF_basis t.1 t.2.1 with ⟨D1, hD1, L1, hL1⟩
    rcases ih with ⟨D2, hD2, L2, hL2⟩
    refine ⟨D1 * D2, Nat.mul_pos hD1 hD2, scaleComb (D2 * t.2.2) L1 ++ scaleComb D1 L2, ?_⟩
    intro m
    rw [evalComb_append, evalComb_scale, evalComb_scale, ← hL1 m, ← hL2 m]
    have hsplit : opF (evalComb (t :: ts)) m =
        t.2.2 * opF (basisFn t.1 t.2.1) m + opF (evalComb ts) m := by
      unfold opF evalComb
      simp only [List.map_cons, List.sum_cons]
      have h1 : 2 * (t.2.2 * basisFn t.1 t.2.1 (m - 1) +
          (ts.map fun x => x.2.2 * basisFn x.1 x.2.1 (m - 1)).sum) =
          t.2.2 * (2 * basisFn t.1 t.2.1 (m - 1)) +
          2 * (ts.map fun x => x.2.2 * basisFn x.1 x.2.1 (m - 1)).sum := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 t.2.2, Nat.mul_assoc]
      rw [h1, Nat.mul_add]
      omega
    rw [hsplit, Nat.mul_add]
    have hterm1 : D1 * D2 * (t.2.2 * opF (basisFn t.1 t.2.1) m) =
        D2 * t.2.2 * (D1 * opF (basisFn t.1 t.2.1) m) := by
      ac_rfl
    have hterm2 : D1 * D2 * opF (evalComb ts) m = D1 * (D2 * opF (evalComb ts) m) :=
      Nat.mul_assoc D1 D2 _
    rw [hterm1, hterm2]

private lemma inCone_opF {f : Int → Nat} (hf : InCone f) : InCone (opF f) := by
  rcases hf with ⟨D, hD, L, hL⟩
  rcases inCone_opF_evalComb L with ⟨D', hD', L', hL'⟩
  refine ⟨D' * D, Nat.mul_pos hD' hD, L', ?_⟩
  intro m
  have h1 : D * opF f m = opF (evalComb L) m := by
    unfold opF
    rw [Nat.mul_add, ← hL (1 - m)]
    have h2 : D * (2 * f (m - 1)) = 2 * (D * f (m - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm D 2, Nat.mul_assoc]
    rw [h2, hL (m - 1)]
  rw [Nat.mul_assoc, h1, hL' m]

def isingDP : List Bool → Int → Nat
  | [], m => if m = 1 then 1 else 0
  | false :: es, m => opA (isingDP es) m
  | true :: es, m => opF (isingDP es) m

def isingTotal (es : List Bool) (m : Int) : Nat :=
  isingDP es m + isingDP es (-m)

private lemma isingDP_inCone (es : List Bool) : InCone (isingDP es) := by
  induction es with
  | nil =>
    refine ⟨1, by omega, [(1, 0, 1)], ?_⟩
    intro m
    simp only [isingDP, evalComb, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.one_mul, basisFn, bO, bE]
    split_ifs <;> omega
  | cons b es ih =>
    cases b with
    | false => exact inCone_opA ih
    | true => exact inCone_opF ih

lemma isingTotal_symUni (es : List Bool) : SymUni (isingTotal es) := by
  constructor
  · intro m
    unfold isingTotal
    rw [Int.neg_neg, Nat.add_comm]
  · intro m
    exact u0Uni_of_inCone (isingDP_inCone es) m

def Bounded (B : Nat) (f : Int → Nat) : Prop :=
  ∀ m : Int, m < -(B : Int) ∨ (B : Int) < m → f m = 0

def conv (B : Nat) (f g : Int → Nat) (m : Int) : Nat :=
  ((List.range (2 * B + 1)).map (fun (j : Nat) =>
    f ((j : Int) - (B : Int)) * g (m - ((j : Int) - (B : Int))))).sum

private lemma symUni_step2_mul {g : Int → Nat} (hg : SymUni g) (m t : Nat) :
    g ((m : Int) + 2 * (t : Int)) ≤ g (m : Int) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := hg.2 (m + 2 * t)
    have h2 : ((m + 2 * t : Nat) : Int) + 2 = (m : Int) + 2 * ((t + 1 : Nat) : Int) := by omega
    have h3 : ((m + 2 * t : Nat) : Int) = (m : Int) + 2 * (t : Int) := by omega
    rw [h2] at h1
    rw [h3] at h1
    exact Nat.le_trans h1 ih

private lemma symUni_box_end {g : Int → Nat} (hg : SymUni g) (m k : Nat) :
    g ((m : Int) + (k : Int) + 2) ≤ g ((m : Int) - (k : Int)) := by
  by_cases hkm : k ≤ m
  · have hstep := symUni_step2_mul hg (m - k) (k + 1)
    have h1 : ((m - k : Nat) : Int) + 2 * ((k + 1 : Nat) : Int) = (m : Int) + (k : Int) + 2 := by
      omega
    have h2 : ((m - k : Nat) : Int) = (m : Int) - (k : Int) := by omega
    rw [h1, h2] at hstep
    exact hstep
  · have hstep := symUni_step2_mul hg (k - m) (m + 1)
    have h1 : ((k - m : Nat) : Int) + 2 * ((m + 1 : Nat) : Int) = (m : Int) + (k : Int) + 2 := by
      omega
    have h2 : ((k - m : Nat) : Int) = -((m : Int) - (k : Int)) := by omega
    rw [h1, h2, hg.1] at hstep
    exact hstep

private def boxSum (g : Int → Nat) (k : Nat) (m : Int) : Nat :=
  ((List.range (k + 1)).map (fun (j : Nat) => g (m + (k : Int) - 2 * (j : Int)))).sum

private lemma boxSum_sym {g : Int → Nat} (hg : SymUni g) (k : Nat) (m : Int) :
    boxSum g k (-m) = boxSum g k m := by
  unfold boxSum
  have hrev : (List.range (k + 1)).reverse.map (fun (j : Nat) => g (-m + (k : Int) - 2 * (j : Int))) =
      (List.range (k + 1)).map (fun (j : Nat) => g (m + (k : Int) - 2 * (j : Int))) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_reverse, List.length_range] at hi1 hi2
      rw [List.getElem_map, List.getElem_map, List.getElem_reverse, List.getElem_range,
        List.getElem_range]
      simp only [List.length_range]
      have heq : -m + (k : Int) - 2 * (((k + 1 - 1 - i : Nat) : Int)) =
          -(m + (k : Int) - 2 * (i : Int)) := by omega
      rw [heq, hg.1]
  rw [← List.sum_reverse, ← List.map_reverse, hrev]

private lemma boxSum_telescope (g : Int → Nat) (k : Nat) (m : Int) :
    boxSum g k (m + 2) + g (m - (k : Int)) = boxSum g k m + g (m + (k : Int) + 2) := by
  induction k generalizing m with
  | zero =>
    unfold boxSum
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 : m + 2 + ((0 : Nat) : Int) - 2 * ((0 : Nat) : Int) = m + ((0 : Nat) : Int) + 2 := by
      omega
    have h2 : m + ((0 : Nat) : Int) - 2 * ((0 : Nat) : Int) = m - ((0 : Nat) : Int) := by omega
    rw [h1, h2, Nat.add_comm]
  | succ k ih =>
    unfold boxSum
    rw [List.range_succ (n := k + 1), List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hrec := ih (m + 1)
    unfold boxSum at hrec
    have ha : ((List.range (k + 1)).map (fun (j : Nat) => g (m + 2 + ((k + 1 : Nat) : Int) - 2 * (j : Int)))) =
        ((List.range (k + 1)).map (fun (j : Nat) => g (m + 1 + 2 + (k : Int) - 2 * (j : Int)))) := by
      congr 1; funext j; congr 1; omega
    have hb : ((List.range (k + 1)).map (fun (j : Nat) => g (m + ((k + 1 : Nat) : Int) - 2 * (j : Int)))) =
        ((List.range (k + 1)).map (fun (j : Nat) => g (m + 1 + (k : Int) - 2 * (j : Int)))) := by
      congr 1; funext j; congr 1; omega
    rw [ha, hb]
    have hlast1 : m + 2 + ((k + 1 : Nat) : Int) - 2 * ((k + 1 : Nat) : Int) = m + 1 - (k : Int) := by
      omega
    have hlast2 : m + ((k + 1 : Nat) : Int) - 2 * ((k + 1 : Nat) : Int) = m - ((k + 1 : Nat) : Int) := by
      omega
    have htop : m + 1 + (k : Int) + 2 = m + ((k + 1 : Nat) : Int) + 2 := by omega
    rw [hlast1, hlast2]
    rw [htop] at hrec
    omega

private lemma boxSum_symUni {g : Int → Nat} (hg : SymUni g) (k : Nat) :
    SymUni (boxSum g k) := by
  constructor
  · exact boxSum_sym hg k
  · intro m
    have ht := boxSum_telescope g k (m : Int)
    have he := symUni_box_end hg m k
    omega

private lemma conv_bE_eq_boxSum (B k : Nat) (hk : k ≤ B) (g : Int → Nat) (m : Int) :
    conv B (bE k) g m = boxSum g k m := by
  unfold conv boxSum
  have haux : ∀ n : Nat, n ≤ 2 * B + 1 →
      ((List.range n).map (fun (j : Nat) =>
        bE k ((j : Int) - (B : Int)) * g (m - ((j : Int) - (B : Int))))).sum =
      ((List.range (k + 1)).map (fun (r : Nat) =>
        if B - k + 2 * r < n then g (m + (k : Int) - 2 * (r : Int)) else 0)).sum := by
    intro n hn
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [ih (by omega)]
      have hstep : ∀ s : Nat,
          ((List.range s).map (fun (r : Nat) =>
            if B - k + 2 * r < n + 1 then g (m + (k : Int) - 2 * (r : Int)) else 0)).sum =
          ((List.range s).map (fun (r : Nat) =>
            if B - k + 2 * r < n then g (m + (k : Int) - 2 * (r : Int)) else 0)).sum +
          ((List.range s).map (fun (r : Nat) =>
            if B - k + 2 * r = n then g (m + (k : Int) - 2 * (r : Int)) else 0)).sum := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          rw [List.range_succ, List.map_append, List.sum_append,
            List.map_append, List.sum_append,
            List.map_append, List.sum_append, ihs]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          split_ifs <;> omega
      rw [hstep (k + 1)]
      congr 1
      have hsingle : ∀ s : Nat,
          ((List.range s).map (fun (r : Nat) =>
            if B - k + 2 * r = n then g (m + (k : Int) - 2 * (r : Int)) else 0)).sum =
          if B - k ≤ n ∧ (n - (B - k)) % 2 = 0 ∧ (n - (B - k)) / 2 < s then
            g (m - ((n : Int) - (B : Int)))
          else 0 := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          rw [List.range_succ, List.map_append, List.sum_append, ihs]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          split_ifs with h1 h2 h3
          · omega
          · have harg : m + (k : Int) - 2 * (s : Int) = m - ((n : Int) - (B : Int)) := by omega
            rw [harg]; omega
          · omega
          · omega
          · have harg : m + (k : Int) - 2 * (s : Int) = m - ((n : Int) - (B : Int)) := by omega
            rw [harg, Nat.zero_add]
          · omega
          · omega
          · simp
      rw [hsingle (k + 1)]
      unfold bE
      split_ifs <;> simp_all <;> omega
  rw [haux (2 * B + 1) (Nat.le_refl _)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1 hi2
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    have hlt : B - k + 2 * i < 2 * B + 1 := by omega
    simp [hlt]

private lemma symUni_box_decomp (B : Nat) {f : Int → Nat} (hf : SymUni f) (hb : Bounded B f)
    (x : Int) :
    f x = ((List.range (B + 1)).map (fun (k : Nat) => (f (k : Int) - f ((k : Int) + 2)) * bE k x)).sum := by
  have haux : ∀ (r : Nat),
      f (r : Int) = ((List.range (B + 1)).map
        (fun (k : Nat) => (f (k : Int) - f ((k : Int) + 2)) * bE k (r : Int))).sum := by
    intro r
    have htail : ∀ N : Nat,
        ((List.range N).map (fun (k : Nat) => (f (k : Int) - f ((k : Int) + 2)) * bE k (r : Int))).sum =
        if r < N then
          f (r : Int) - f ((r : Int) + 2 * (((N - 1 - r) / 2 + 1 : Nat) : Int))
        else 0 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        unfold bE
        by_cases hrN : r < N
        · have hrN1 : r < N + 1 := by omega
          simp only [hrN, hrN1, ↓reduceIte]
          by_cases hpar : ((r : Int) + (N : Int)) % 2 = 0
          · have hc : -(N : Int) ≤ (r : Int) ∧ (r : Int) ≤ (N : Int) ∧
                ((r : Int) + (N : Int)) % 2 = 0 := by omega
            simp only [hc, and_self, ↓reduceIte, Nat.mul_one]
            have hstep1 : ((r : Int) + 2 * (((N - 1 - r) / 2 + 1 : Nat) : Int)) = (N : Int) := by
              omega
            have hstep2 : ((r : Int) + 2 * (((N + 1 - 1 - r) / 2 + 1 : Nat) : Int)) = (N : Int) + 2 := by
              omega
            rw [hstep1, hstep2]
            have hle1 : f (N : Int) ≤ f (r : Int) := by
              have hs := symUni_step2_mul hf r ((N - r) / 2)
              have hq : (r : Int) + 2 * (((N - r) / 2 : Nat) : Int) = (N : Int) := by omega
              rw [hq] at hs; exact hs
            have hle2 : f ((N : Int) + 2) ≤ f (N : Int) := hf.2 N
            omega
          · have hc : ¬ (-(N : Int) ≤ (r : Int) ∧ (r : Int) ≤ (N : Int) ∧
                ((r : Int) + (N : Int)) % 2 = 0) := by omega
            simp only [hc, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
            have heq : (N - 1 - r) / 2 = (N + 1 - 1 - r) / 2 := by omega
            rw [heq]
        · by_cases heq : r = N
          · subst heq
            have hlt : r < r + 1 := by omega
            have hc : -(r : Int) ≤ (r : Int) ∧ (r : Int) ≤ (r : Int) ∧
                ((r : Int) + (r : Int)) % 2 = 0 := by omega
            have hz : (r + 1 - 1 - r) / 2 + 1 = 1 := by omega
            simp only [hrN, hlt, hc, and_self, ↓reduceIte, Nat.zero_add, Nat.mul_one, hz]
            have h2 : (r : Int) + 2 * ((1 : Nat) : Int) = (r : Int) + 2 := by omega
            rw [h2]
          · have hlt : ¬ (r < N + 1) := by omega
            have hc : ¬ (-(N : Int) ≤ (r : Int) ∧ (r : Int) ≤ (N : Int) ∧
                ((r : Int) + (N : Int)) % 2 = 0) := by omega
            simp only [hrN, hlt, hc, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    rw [htail (B + 1)]
    by_cases hrB : r ≤ B
    · have hrB1 : r < B + 1 := by omega
      simp only [hrB1, ↓reduceIte]
      have hgt : (B : Int) < (r : Int) + 2 * (((B + 1 - 1 - r) / 2 + 1 : Nat) : Int) := by omega
      have hzero : f ((r : Int) + 2 * (((B + 1 - 1 - r) / 2 + 1 : Nat) : Int)) = 0 :=
        hb _ (Or.inr hgt)
      rw [hzero, Nat.sub_zero]
    · have hlt : ¬ (r < B + 1) := by omega
      simp only [hlt, ↓reduceIte]
      exact hb (r : Int) (Or.inr (by omega))
  by_cases hx : 0 ≤ x
  · have hxr : x = (x.toNat : Int) := by omega
    rw [hxr]
    exact haux x.toNat
  · have hxr : x = -((-x).toNat : Int) := by omega
    rw [hxr, hf.1]
    rw [haux (-x).toNat]
    congr 1
    apply List.map_congr_left
    intro k _
    congr 1
    unfold bE
    split_ifs <;> omega

private lemma conv_sum_left (B : Nat) (n : Nat) (F : Nat → Int → Nat) (g : Int → Nat) (m : Int) :
    conv B (fun x => ((List.range n).map (fun k => F k x)).sum) g m =
    ((List.range n).map (fun k => conv B (F k) g m)).sum := by
  induction n with
  | zero =>
    unfold conv
    simp
  | succ n ih =>
    have hsplit : (fun x => ((List.range (n + 1)).map (fun k => F k x)).sum) =
        (fun x => ((List.range n).map (fun k => F k x)).sum + F n x) := by
      funext x
      rw [List.range_succ, List.map_append, List.sum_append]
      simp
    rw [hsplit]
    have hadd : ∀ (f1 f2 : Int → Nat),
        conv B (fun x => f1 x + f2 x) g m = conv B f1 g m + conv B f2 g m := by
      intro f1 f2
      unfold conv
      generalize List.range (2 * B + 1) = js
      induction js with
      | nil => simp
      | cons j js' ihj =>
        dsimp only at ihj ⊢
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, ihj, Nat.add_mul]
        omega
    rw [hadd, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private lemma conv_scale_left (B c : Nat) (f g : Int → Nat) (m : Int) :
    conv B (fun x => c * f x) g m = c * conv B f g m := by
  unfold conv
  generalize List.range (2 * B + 1) = js
  induction js with
  | nil => simp
  | cons j js' ih =>
    dsimp only at ih ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, Nat.mul_add, Nat.mul_assoc]

private lemma symUni_sum_range (n : Nat) (F : Nat → Int → Nat)
    (hF : ∀ k < n, SymUni (F k)) :
    SymUni (fun m => ((List.range n).map (fun k => F k m)).sum) := by
  induction n with
  | zero =>
    constructor
    · intro m; simp
    · intro m; simp
  | succ n ih =>
    have hprev := ih (fun k hk => hF k (by omega))
    have hlast := hF n (by omega)
    constructor
    · intro m
      dsimp only
      rw [List.range_succ, List.map_append, List.sum_append,
        List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have hp1 : ((List.range n).map (fun k => F k (-m))).sum =
          ((List.range n).map (fun k => F k m)).sum := hprev.1 m
      rw [hp1, hlast.1 m]
    · intro m
      dsimp only
      rw [List.range_succ, List.map_append, List.sum_append,
        List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact Nat.add_le_add (hprev.2 m) (hlast.2 m)

private lemma symUni_scale (c : Nat) {f : Int → Nat} (hf : SymUni f) :
    SymUni (fun m => c * f m) :=
  ⟨fun m => by dsimp only; rw [hf.1 m], fun m => Nat.mul_le_mul_left c (hf.2 m)⟩

lemma symUni_conv (B : Nat) {f g : Int → Nat} (hf : SymUni f) (hb : Bounded B f)
    (hg : SymUni g) : SymUni (conv B f g) := by
  have heq : conv B f g = fun m =>
      ((List.range (B + 1)).map (fun (k : Nat) => (f (k : Int) - f ((k : Int) + 2)) * boxSum g k m)).sum := by
    funext m
    have hdecomp : f = fun x =>
        ((List.range (B + 1)).map (fun (k : Nat) => (f (k : Int) - f ((k : Int) + 2)) * bE k x)).sum :=
      funext (symUni_box_decomp B hf hb)
    conv_lhs => rw [hdecomp]
    rw [conv_sum_left]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_map, List.length_range] at hk1 hk2
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      rw [conv_scale_left, conv_bE_eq_boxSum B k (by omega) g m]
  rw [heq]
  exact symUni_sum_range (B + 1) _ (fun k _ => symUni_scale _ (boxSum_symUni hg k))

def ValidEdge (W : Bool → Bool → Nat) : Prop :=
  W false true * W true false = 1 ∧
  (W false false * W true true = 0 ∨ W false false * W true true = 2)

def edgesW : List (Bool → Bool → Nat) → Bool → List Bool → (Bool → Nat) → Nat
  | [], b, _, wR => wR b
  | W :: rest, b, x :: xs, wR => W b x * edgesW rest x xs wR
  | _ :: _, _, [], _ => 0

def pathW (wL : Bool → Nat) (edges : List (Bool → Bool → Nat)) (wR : Bool → Nat) :
    List Bool → Nat
  | [] => 0
  | b :: xs => wL b * edgesW edges b xs wR

def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBools n).map (false :: ·) ++ (allBools n).map (true :: ·)

def allFin3 : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 =>
    (allFin3 n).map (0 :: ·) ++ (allFin3 n).map (1 :: ·) ++ (allFin3 n).map (2 :: ·)

def pairsOf : List (Fin 3) → List (List Bool × List Bool)
  | [] => [([], [])]
  | ⟨0, _⟩ :: s => (pairsOf s).map (fun p => (false :: p.1, false :: p.2))
  | ⟨1, _⟩ :: s =>
    (pairsOf s).map (fun p => (false :: p.1, true :: p.2)) ++
    (pairsOf s).map (fun p => (true :: p.1, false :: p.2))
  | ⟨2, _⟩ :: s => (pairsOf s).map (fun p => (true :: p.1, true :: p.2))

def chainHist (wL : Bool → Nat) (edges : List (Bool → Bool → Nat)) (wR : Bool → Nat)
    (k : Nat) : Nat :=
  ((allBools (edges.length + 1)).map (fun xs =>
    if xs.count true = k then pathW wL edges wR xs else 0)).sum

def sSum (s : List (Fin 3)) : Nat :=
  (s.map Fin.val).sum

def pairDist (wL : Bool → Nat) (edges : List (Bool → Bool → Nat)) (wR : Bool → Nat)
    (s : List (Fin 3)) (d : Int) : Nat :=
  ((pairsOf s).map (fun p =>
    if (p.2.count true : Int) - (p.1.count true : Int) = d then
      pathW wL edges wR p.1 * pathW wL edges wR p.2
    else 0)).sum

private lemma pairsOf_count_sum (s : List (Fin 3)) (p : List Bool × List Bool)
    (hp : p ∈ pairsOf s) :
    p.1.count true + p.2.count true = sSum s := by
  induction s generalizing p with
  | nil =>
    simp only [pairsOf, List.mem_singleton] at hp
    subst hp
    simp [sSum]
  | cons a s ih =>
    rcases a with ⟨av, hav⟩
    match av, hav with
    | 0, _ =>
      simp only [pairsOf, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have h := ih q hq
      simp [sSum] at h ⊢; omega
    | 1, _ =>
      simp only [pairsOf, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have h := ih q hq
        simp [sSum] at h ⊢; omega
      · have h := ih q hq
        simp [sSum] at h ⊢; omega
    | 2, _ =>
      simp only [pairsOf, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have h := ih q hq
      simp [sSum] at h ⊢; omega

private lemma pairsOf_len (s : List (Fin 3)) (p : List Bool × List Bool)
    (hp : p ∈ pairsOf s) :
    p.1.length = s.length ∧ p.2.length = s.length := by
  induction s generalizing p with
  | nil =>
    simp only [pairsOf, List.mem_singleton] at hp
    subst hp; simp
  | cons a s ih =>
    rcases a with ⟨av, hav⟩
    match av, hav with
    | 0, _ =>
      simp only [pairsOf, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have h := ih q hq; simp [h.1, h.2]
    | 1, _ =>
      simp only [pairsOf, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · have h := ih q hq; simp [h.1, h.2]
      · have h := ih q hq; simp [h.1, h.2]
    | 2, _ =>
      simp only [pairsOf, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      have h := ih q hq; simp [h.1, h.2]

private lemma sum_allBools_pair_eq_allFin3 (n : Nat) (F : List Bool → List Bool → Nat) :
    ((allBools n).map (fun xs => ((allBools n).map (fun ys => F xs ys)).sum)).sum =
    ((allFin3 n).map (fun s => ((pairsOf s).map (fun p => F p.1 p.2)).sum)).sum := by
  induction n generalizing F with
  | zero =>
    simp [allBools, allFin3, pairsOf]
  | succ n ih =>
    simp only [allBools, allFin3, List.map_append, List.sum_append, List.map_map]
    have hsum_add : ∀ (L : List (List Bool)) (g1 g2 : List Bool → Nat),
        (L.map (fun x => g1 x + g2 x)).sum = (L.map g1).sum + (L.map g2).sum := by
      intro L g1 g2
      induction L with
      | nil => simp
      | cons x xs ihx => simp only [List.map_cons, List.sum_cons, ihx]; omega
    have hL1 : ((allBools n).map (fun xs =>
        ((allBools n).map (fun ys => F (false :: xs) (false :: ys))).sum +
        ((allBools n).map (fun ys => F (false :: xs) (true :: ys))).sum)).sum =
        ((allBools n).map (fun xs => ((allBools n).map (fun ys => F (false :: xs) (false :: ys))).sum)).sum +
        ((allBools n).map (fun xs => ((allBools n).map (fun ys => F (false :: xs) (true :: ys))).sum)).sum :=
      hsum_add _ _ _
    have hL2 : ((allBools n).map (fun xs =>
        ((allBools n).map (fun ys => F (true :: xs) (false :: ys))).sum +
        ((allBools n).map (fun ys => F (true :: xs) (true :: ys))).sum)).sum =
        ((allBools n).map (fun xs => ((allBools n).map (fun ys => F (true :: xs) (false :: ys))).sum)).sum +
        ((allBools n).map (fun xs => ((allBools n).map (fun ys => F (true :: xs) (true :: ys))).sum)).sum :=
      hsum_add _ _ _
    have hR0 : ((allFin3 n).map (fun s =>
        ((pairsOf (0 :: s)).map (fun p => F p.1 p.2)).sum)).sum =
        ((allFin3 n).map (fun s =>
          ((pairsOf s).map (fun p => F (false :: p.1) (false :: p.2))).sum)).sum := by
      congr 1; apply List.map_congr_left; intro s _
      simp [pairsOf, List.map_map, Function.comp_def]
    have hR1 : ((allFin3 n).map (fun s =>
        ((pairsOf (1 :: s)).map (fun p => F p.1 p.2)).sum)).sum =
        ((allFin3 n).map (fun s =>
          ((pairsOf s).map (fun p => F (false :: p.1) (true :: p.2))).sum)).sum +
        ((allFin3 n).map (fun s =>
          ((pairsOf s).map (fun p => F (true :: p.1) (false :: p.2))).sum)).sum := by
      have h1 : ∀ s, ((pairsOf (1 :: s)).map (fun p => F p.1 p.2)).sum =
          ((pairsOf s).map (fun p => F (false :: p.1) (true :: p.2))).sum +
          ((pairsOf s).map (fun p => F (true :: p.1) (false :: p.2))).sum := by
        intro s; simp [pairsOf, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      simp only [h1]
      generalize allFin3 n = ss
      induction ss with
      | nil => simp
      | cons s ss' ihs => simp only [List.map_cons, List.sum_cons, ihs]; omega
    have hR2 : ((allFin3 n).map (fun s =>
        ((pairsOf (2 :: s)).map (fun p => F p.1 p.2)).sum)).sum =
        ((allFin3 n).map (fun s =>
          ((pairsOf s).map (fun p => F (true :: p.1) (true :: p.2))).sum)).sum := by
      congr 1; apply List.map_congr_left; intro s _
      simp [pairsOf, List.map_map, Function.comp_def]
    have hff := ih (fun xs ys => F (false :: xs) (false :: ys))
    have hft := ih (fun xs ys => F (false :: xs) (true :: ys))
    have htf := ih (fun xs ys => F (true :: xs) (false :: ys))
    have htt := ih (fun xs ys => F (true :: xs) (true :: ys))
    simp only [Function.comp_def]
    rw [hL1, hL2, hR0, hR1, hR2, hff, hft, htf, htt]
    omega

private lemma chainHist_mul_eq_sum_pairDist (wL : Bool → Nat)
    (edges : List (Bool → Bool → Nat)) (wR : Bool → Nat) (a b : Nat) :
    chainHist wL edges wR a * chainHist wL edges wR b =
    ((allFin3 (edges.length + 1)).map (fun s =>
      if sSum s = a + b then pairDist wL edges wR s ((b : Int) - (a : Int)) else 0)).sum := by
  unfold chainHist
  have hright : ∀ (a : Nat) (L : List (List Bool)) (g : List Bool → Nat),
      a * (L.map g).sum = (L.map (fun y => a * g y)).sum := by
    intro a L g
    induction L with
    | nil => simp
    | cons y ys ihy =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.mul_add, ihy]
  have hmul : ∀ (L1 L2 : List (List Bool)) (f1 f2 : List Bool → Nat),
      (L1.map f1).sum * (L2.map f2).sum =
      (L1.map (fun x => (L2.map (fun y => f1 x * f2 y)).sum)).sum := by
    intro L1 L2 f1 f2
    induction L1 with
    | nil => simp
    | cons x xs ihx =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, ihx]
      rw [hright]
  rw [hmul]
  have hterm : ((allBools (edges.length + 1)).map (fun xs =>
      ((allBools (edges.length + 1)).map (fun ys =>
        (if xs.count true = a then pathW wL edges wR xs else 0) *
        (if ys.count true = b then pathW wL edges wR ys else 0))).sum)).sum =
      ((allBools (edges.length + 1)).map (fun xs =>
      ((allBools (edges.length + 1)).map (fun ys =>
        if xs.count true = a ∧ ys.count true = b then
          pathW wL edges wR xs * pathW wL edges wR ys
        else 0)).sum)).sum := by
    congr 1; apply List.map_congr_left; intro xs _
    congr 1; apply List.map_congr_left; intro ys _
    split_ifs <;> simp_all
  rw [hterm]
  rw [sum_allBools_pair_eq_allFin3]
  congr 1
  apply List.map_congr_left
  intro s _
  by_cases hs : sSum s = a + b
  · simp only [hs, ↓reduceIte, pairDist]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hps := pairsOf_count_sum s p hp
    split_ifs with h1 h2
    · rfl
    · exfalso; apply h2; omega
    · exfalso; apply h1; omega
    · rfl
  · simp only [hs, ↓reduceIte]
    have hzero : ∀ p ∈ pairsOf s,
        (if p.1.count true = a ∧ p.2.count true = b then
          pathW wL edges wR p.1 * pathW wL edges wR p.2
        else 0) = 0 := by
      intro p hp
      have hps := pairsOf_count_sum s p hp
      have hne : ¬ (p.1.count true = a ∧ p.2.count true = b) := by omega
      simp [hne]
    have hmap : (pairsOf s).map (fun p =>
        if p.1.count true = a ∧ p.2.count true = b then
          pathW wL edges wR p.1 * pathW wL edges wR p.2
        else 0) = List.replicate (pairsOf s).length 0 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact hzero _ (List.getElem_mem _)
    simp [hmap]

private lemma pairDist_bounded (wL : Bool → Nat) (edges : List (Bool → Bool → Nat))
    (wR : Bool → Nat) (s : List (Fin 3)) :
    Bounded s.length (pairDist wL edges wR s) := by
  intro d hd
  unfold pairDist
  have hzero : ∀ p ∈ pairsOf s,
      (if (p.2.count true : Int) - (p.1.count true : Int) = d then
        pathW wL edges wR p.1 * pathW wL edges wR p.2
      else 0) = 0 := by
    intro p hp
    have hlen := pairsOf_len s p hp
    have h1 : p.1.count true ≤ s.length := by
      have hc := List.count_le_length (a := true) (l := p.1); omega
    have h2 : p.2.count true ≤ s.length := by
      have hc := List.count_le_length (a := true) (l := p.2); omega
    have hne : (p.2.count true : Int) - (p.1.count true : Int) ≠ d := by omega
    simp [hne]
  have hmap : (pairsOf s).map (fun p =>
      if (p.2.count true : Int) - (p.1.count true : Int) = d then
        pathW wL edges wR p.1 * pathW wL edges wR p.2
      else 0) = List.replicate (pairsOf s).length 0 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate]
      exact hzero _ (List.getElem_mem _)
  simp [hmap]

private def onesVec (L : Nat) : List (Fin 3) :=
  List.replicate L 1

private def boolPairEnd (edges : List (Bool → Bool → Nat)) (b : Bool) (d : Int) : Nat :=
  ((pairsOf (onesVec (edges.length + 1))).map (fun p =>
    if p.1.headD false = !b ∧ (p.2.count true : Int) - (p.1.count true : Int) = d then
      pathW (fun _ => 1) edges (fun _ => 1) p.1 * pathW (fun _ => 1) edges (fun _ => 1) p.2
    else 0)).sum

private def isFerro (W : Bool → Bool → Nat) : Bool :=
  decide (W false false * W true true = 2)

private lemma pairsOf_ones_comp (L : Nat) (p : List Bool × List Bool)
    (hp : p ∈ pairsOf (onesVec L)) :
    p.2 = p.1.map (!·) := by
  induction L generalizing p with
  | zero =>
    simp only [onesVec, List.replicate_zero, pairsOf, List.mem_singleton] at hp
    subst hp; rfl
  | succ L ih =>
    simp only [onesVec, List.replicate_succ, pairsOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · simp [ih q hq]
    · simp [ih q hq]

private lemma validEdge_prod (W : Bool → Bool → Nat) (hW : ValidEdge W) (x y : Bool) :
    W x y * W (!x) (!y) =
    if x = y then (if isFerro W then 2 else 0) else 1 := by
  rcases hW with ⟨hopp, hsame⟩
  cases x <;> cases y
  · simp only [Bool.not_false, ↓reduceIte, isFerro]
    rcases hsame with h0 | h2
    · simp [h0]
    · simp [h2]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
    exact hopp
  · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_true, Bool.not_false]
    rw [Nat.mul_comm]; exact hopp
  · simp only [Bool.not_true, ↓reduceIte, isFerro]
    rw [Nat.mul_comm]
    rcases hsame with h0 | h2
    · simp [h0]
    · simp [h2]

private lemma boolPairEnd_flip (edges : List (Bool → Bool → Nat))
    (_hE : ∀ W ∈ edges, ValidEdge W) (b : Bool) (d : Int) :
    boolPairEnd edges (!b) d = boolPairEnd edges b (-d) := by
  unfold boolPairEnd
  have hswap : ∀ L (F : List Bool × List Bool → Nat),
      ((pairsOf (onesVec L)).map F).sum =
      ((pairsOf (onesVec L)).map (fun p => F (p.2, p.1))).sum := by
    intro L
    induction L with
    | zero => intro F; simp [onesVec, pairsOf]
    | succ L ih =>
      intro F
      have hrep : onesVec (L + 1) = 1 :: onesVec L := rfl
      rw [hrep]
      simp only [pairsOf, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [ih (fun p => F (false :: p.1, true :: p.2)),
        ih (fun p => F (true :: p.1, false :: p.2)), Nat.add_comm]
  rw [hswap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hcomp := pairsOf_ones_comp (edges.length + 1) p hp
  have hlen := pairsOf_len (onesVec (edges.length + 1)) p hp
  rcases p with ⟨p1, p2⟩
  dsimp only at hcomp hlen ⊢
  cases p1 with
  | nil =>
    simp [onesVec] at hlen
  | cons x xs =>
    simp only [List.map_cons] at hcomp
    subst hcomp
    simp only [List.headD_cons, Bool.not_not]
    cases x <;> cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, false_and, true_and, ↓reduceIte] <;>
      split_ifs <;> first | exact Nat.mul_comm _ _ | omega

private lemma boolPairEnd_eq_isingDP (edges : List (Bool → Bool → Nat))
    (hE : ∀ W ∈ edges, ValidEdge W) (d : Int) :
    boolPairEnd edges true d = isingDP (edges.map isFerro) d := by
  induction edges generalizing d with
  | nil =>
    unfold boolPairEnd isingDP onesVec
    simp [pairsOf, pathW, edgesW]
    split_ifs <;> omega
  | cons W rest ih =>
    have hW : ValidEdge W := hE W (by simp)
    have hrest : ∀ W' ∈ rest, ValidEdge W' := fun W' h => hE W' (by simp [h])
    simp only [List.map_cons]

    unfold boolPairEnd
    have hones : onesVec ((W :: rest).length + 1) = 1 :: onesVec (rest.length + 1) := rfl
    rw [hones]
    simp only [pairsOf, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      List.headD_cons, Bool.not_true, Bool.true_eq_false, eq_self, false_and, true_and, ↓reduceIte]

    have hbranch2 : ((pairsOf (onesVec (rest.length + 1))).map (fun (_ : List Bool × List Bool) => (0 : Nat))).sum = 0 := by
      have hmap : ((pairsOf (onesVec (rest.length + 1))).map (fun (_ : List Bool × List Bool) => (0 : Nat))) =
          List.replicate (pairsOf (onesVec (rest.length + 1))).length 0 := by
        apply List.ext_getElem <;> simp
      simp [hmap]
    rw [hbranch2, Nat.add_zero]

    have hsplit : ∀ (q : List Bool × List Bool), q ∈ pairsOf (onesVec (rest.length + 1)) →
        (if ((true :: q.2).count true : Int) - ((false :: q.1).count true : Int) = d then
          pathW (fun _ => 1) (W :: rest) (fun _ => 1) (false :: q.1) *
          pathW (fun _ => 1) (W :: rest) (fun _ => 1) (true :: q.2)
        else 0) =
        (if isFerro W then 2 else 0) *
          (if q.1.headD false = false ∧ (q.2.count true : Int) - (q.1.count true : Int) = d - 1 then
            pathW (fun _ => 1) rest (fun _ => 1) q.1 * pathW (fun _ => 1) rest (fun _ => 1) q.2
          else 0) +
        (if q.1.headD false = true ∧ (q.2.count true : Int) - (q.1.count true : Int) = d - 1 then
          pathW (fun _ => 1) rest (fun _ => 1) q.1 * pathW (fun _ => 1) rest (fun _ => 1) q.2
        else 0) := by
      intro q hq
      have hcomp := pairsOf_ones_comp (rest.length + 1) q hq
      have hlen := pairsOf_len (onesVec (rest.length + 1)) q hq
      cases hq1 : q.1 with
      | nil => rw [hq1] at hlen; simp [onesVec] at hlen
      | cons y ys =>
        rw [hq1] at hcomp
        simp only [List.map_cons] at hcomp
        have hpath1 : pathW (fun _ => 1) (W :: rest) (fun _ => 1) (false :: y :: ys) =
            W false y * pathW (fun _ => 1) rest (fun _ => 1) (y :: ys) := by
          simp [pathW, edgesW]
        have hpath2 : pathW (fun _ => 1) (W :: rest) (fun _ => 1) (true :: (!y) :: ys.map (!·)) =
            W true (!y) * pathW (fun _ => 1) rest (fun _ => 1) ((!y) :: ys.map (!·)) := by
          simp [pathW, edgesW]
        rw [hcomp, hpath1, hpath2]
        have hmul4 : (W false y * pathW (fun _ => 1) rest (fun _ => 1) (y :: ys)) *
            (W true (!y) * pathW (fun _ => 1) rest (fun _ => 1) ((!y) :: ys.map (!·))) =
            (W false y * W true (!y)) *
            (pathW (fun _ => 1) rest (fun _ => 1) (y :: ys) *
             pathW (fun _ => 1) rest (fun _ => 1) ((!y) :: ys.map (!·))) := by
          calc (W false y * pathW (fun _ => 1) rest (fun _ => 1) (y :: ys)) *
              (W true (!y) * pathW (fun _ => 1) rest (fun _ => 1) ((!y) :: ys.map (!·)))
              = W false y * (pathW (fun _ => 1) rest (fun _ => 1) (y :: ys) *
                (W true (!y) * pathW (fun _ => 1) rest (fun _ => 1) ((!y) :: ys.map (!·)))) :=
                  Nat.mul_assoc _ _ _
            _ = W false y * (W true (!y) * (pathW (fun _ => 1) rest (fun _ => 1) (y :: ys) *
                pathW (fun _ => 1) rest (fun _ => 1) ((!y) :: ys.map (!·)))) := by
                  rw [Nat.mul_left_comm (pathW _ _ _ (y :: ys))]
            _ = _ := (Nat.mul_assoc _ _ _).symm
        rw [hmul4]
        have hvp := validEdge_prod W hW false y
        simp only [Bool.not_false] at hvp
        rw [hvp]
        have hcnt : ((true :: (!y) :: ys.map (!·)).count true : Int) -
            ((false :: y :: ys).count true : Int) = d ↔
            (((!y) :: ys.map (!·)).count true : Int) - ((y :: ys).count true : Int) = d - 1 := by
          have hc1 : (true :: (!y) :: ys.map (!·)).count true =
              ((!y) :: ys.map (!·)).count true + 1 := by simp
          have hc2 : (false :: y :: ys).count true = (y :: ys).count true := by simp
          rw [hc1, hc2]
          omega
        cases y <;> simp only [List.headD_cons, hcnt]
        · split_ifs <;> simp_all
        · split_ifs <;> simp_all
    have hsum_eq :
        ((pairsOf (onesVec (rest.length + 1))).map (fun x =>
          if ((true :: x.2).count true : Int) - ((false :: x.1).count true : Int) = d then
            pathW (fun _ => 1) (W :: rest) (fun _ => 1) (false :: x.1) *
            pathW (fun _ => 1) (W :: rest) (fun _ => 1) (true :: x.2)
          else 0)).sum =
        (if isFerro W then 2 else 0) * boolPairEnd rest true (d - 1) +
        boolPairEnd rest false (d - 1) := by
      have hm1 : ((pairsOf (onesVec (rest.length + 1))).map (fun x =>
          if ((true :: x.2).count true : Int) - ((false :: x.1).count true : Int) = d then
            pathW (fun _ => 1) (W :: rest) (fun _ => 1) (false :: x.1) *
            pathW (fun _ => 1) (W :: rest) (fun _ => 1) (true :: x.2)
          else 0)) =
        ((pairsOf (onesVec (rest.length + 1))).map (fun q =>
          (if isFerro W then 2 else 0) *
            (if q.1.headD false = false ∧ (q.2.count true : Int) - (q.1.count true : Int) = d - 1 then
              pathW (fun _ => 1) rest (fun _ => 1) q.1 * pathW (fun _ => 1) rest (fun _ => 1) q.2
            else 0) +
          (if q.1.headD false = true ∧ (q.2.count true : Int) - (q.1.count true : Int) = d - 1 then
            pathW (fun _ => 1) rest (fun _ => 1) q.1 * pathW (fun _ => 1) rest (fun _ => 1) q.2
          else 0))) := by
        apply List.map_congr_left
        intro q hq
        exact hsplit q hq
      rw [hm1]
      have hdist : ∀ (L : List (List Bool × List Bool)) (c : Nat) (g1 g2 : List Bool × List Bool → Nat),
          (L.map (fun q => c * g1 q + g2 q)).sum = c * (L.map g1).sum + (L.map g2).sum := by
        intro L c g1 g2
        induction L with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.map_cons, List.sum_cons, ihq, Nat.mul_add]
          omega
      rw [hdist]
      rfl
    rw [hsum_eq]
    have hflip := boolPairEnd_flip rest hrest true (d - 1)
    simp only [Bool.not_true] at hflip
    rw [hflip, ih hrest (d - 1), ih hrest (-(d - 1))]
    have hneg : -(d - 1) = 1 - d := by omega
    rw [hneg]
    cases isFerro W
    · simp [isingDP, opA]
    · simp [isingDP, opF]

private lemma pairDist_ones (wL : Bool → Nat) (edges : List (Bool → Bool → Nat))
    (hE : ∀ W ∈ edges, ValidEdge W) (wR : Bool → Nat) (d : Int) :
    pairDist wL edges wR (onesVec (edges.length + 1)) d =
    (wL false * wL true * (wR false * wR true)) * isingTotal (edges.map isFerro) d := by
  have hend_split : ∀ (p : List Bool × List Bool), p ∈ pairsOf (onesVec (edges.length + 1)) →
      pathW wL edges wR p.1 * pathW wL edges wR p.2 =
      (wL false * wL true * (wR false * wR true)) *
      (pathW (fun _ => 1) edges (fun _ => 1) p.1 * pathW (fun _ => 1) edges (fun _ => 1) p.2) := by
    intro p hp
    have hcomp := pairsOf_ones_comp (edges.length + 1) p hp
    have hlen := pairsOf_len (onesVec (edges.length + 1)) p hp
    have hedgesW_scale : ∀ (es : List (Bool → Bool → Nat)) (b : Bool) (xs : List Bool),
        xs.length = es.length →
        edgesW es b xs wR * edgesW es (!b) (xs.map (!·)) wR =
        (wR false * wR true) *
        (edgesW es b xs (fun _ => 1) * edgesW es (!b) (xs.map (!·)) (fun _ => 1)) := by
      intro es
      induction es with
      | nil =>
        intro b xs _
        simp only [edgesW, Nat.mul_one]
        cases b <;> simp [Nat.mul_comm]
      | cons W es' ihe =>
        intro b xs hxl
        cases xs with
        | nil => simp at hxl
        | cons x xs' =>
          simp only [List.length_cons] at hxl
          simp only [List.map_cons, edgesW]
          have hrec := ihe x xs' (by omega)
          calc (W b x * edgesW es' x xs' wR) * (W (!b) (!x) * edgesW es' (!x) (xs'.map (!·)) wR)
              = (W b x * W (!b) (!x)) * (edgesW es' x xs' wR * edgesW es' (!x) (xs'.map (!·)) wR) := by
                  rw [Nat.mul_assoc, Nat.mul_left_comm (edgesW es' x xs' wR), ← Nat.mul_assoc]
            _ = (W b x * W (!b) (!x)) * ((wR false * wR true) *
                (edgesW es' x xs' (fun _ => 1) * edgesW es' (!x) (xs'.map (!·)) (fun _ => 1))) := by
                  rw [hrec]
            _ = (wR false * wR true) * ((W b x * edgesW es' x xs' (fun _ => 1)) *
                (W (!b) (!x) * edgesW es' (!x) (xs'.map (!·)) (fun _ => 1))) := by
                  ac_rfl
    cases hp1 : p.1 with
    | nil =>
      rw [hp1] at hlen; simp [onesVec] at hlen
    | cons x xs =>
      rw [hp1] at hcomp hlen
      simp only [List.map_cons] at hcomp
      rw [hcomp]
      simp only [pathW, Nat.one_mul]
      have hxl : xs.length = edges.length := by simp [onesVec] at hlen; omega
      have hsc := hedgesW_scale edges x xs hxl
      have hwL : wL x * wL (!x) = wL false * wL true := by
        cases x <;> simp [Nat.mul_comm]
      calc (wL x * edgesW edges x xs wR) * (wL (!x) * edgesW edges (!x) (xs.map (!·)) wR)
          = (wL x * wL (!x)) * (edgesW edges x xs wR * edgesW edges (!x) (xs.map (!·)) wR) := by
              ac_rfl
        _ = (wL false * wL true) * ((wR false * wR true) *
            (edgesW edges x xs (fun _ => 1) * edgesW edges (!x) (xs.map (!·)) (fun _ => 1))) := by
              rw [hwL, hsc]
        _ = (wL false * wL true * (wR false * wR true)) *
            (edgesW edges x xs (fun _ => 1) * edgesW edges (!x) (xs.map (!·)) (fun _ => 1)) := by
              ac_rfl
  unfold pairDist
  have hfact :
      ((pairsOf (onesVec (edges.length + 1))).map (fun p =>
        if (p.2.count true : Int) - (p.1.count true : Int) = d then
          pathW wL edges wR p.1 * pathW wL edges wR p.2
        else 0)).sum =
      (wL false * wL true * (wR false * wR true)) *
      ((pairsOf (onesVec (edges.length + 1))).map (fun p =>
        if (p.2.count true : Int) - (p.1.count true : Int) = d then
          pathW (fun _ => 1) edges (fun _ => 1) p.1 * pathW (fun _ => 1) edges (fun _ => 1) p.2
        else 0)).sum := by
    have hcongr :
        ((pairsOf (onesVec (edges.length + 1))).map (fun p =>
          if (p.2.count true : Int) - (p.1.count true : Int) = d then
            pathW wL edges wR p.1 * pathW wL edges wR p.2
          else 0)) =
        ((pairsOf (onesVec (edges.length + 1))).map (fun p =>
          (wL false * wL true * (wR false * wR true)) *
          (if (p.2.count true : Int) - (p.1.count true : Int) = d then
            pathW (fun _ => 1) edges (fun _ => 1) p.1 * pathW (fun _ => 1) edges (fun _ => 1) p.2
          else 0))) := by
      apply List.map_congr_left
      intro p hp
      split_ifs
      · exact hend_split p hp
      · simp
    rw [hcongr]
    generalize pairsOf (onesVec (edges.length + 1)) = ps
    induction ps with
    | nil => simp
    | cons p ps' ihp => simp only [List.map_cons, List.sum_cons, ihp, Nat.mul_add]
  rw [hfact]
  congr 1
  have hsum_ends :
      ((pairsOf (onesVec (edges.length + 1))).map (fun p =>
        if (p.2.count true : Int) - (p.1.count true : Int) = d then
          pathW (fun _ => 1) edges (fun _ => 1) p.1 * pathW (fun _ => 1) edges (fun _ => 1) p.2
        else 0)).sum =
      boolPairEnd edges true d + boolPairEnd edges false d := by
    unfold boolPairEnd
    generalize pairsOf (onesVec (edges.length + 1)) = ps
    induction ps with
    | nil => simp
    | cons p ps' ihp =>
      simp only [List.map_cons, List.sum_cons, ihp]
      cases p.1.headD false <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
          true_and, false_and, ↓reduceIte] <;>
        split_ifs <;> omega
  rw [hsum_ends]
  have hflip := boolPairEnd_flip edges hE true d
  simp only [Bool.not_true] at hflip
  rw [hflip, boolPairEnd_eq_isingDP edges hE d, boolPairEnd_eq_isingDP edges hE (-d)]
  rfl

private lemma pairDist_cons_fixed (wL : Bool → Nat) (W : Bool → Bool → Nat)
    (edges : List (Bool → Bool → Nat)) (wR : Bool → Nat)
    (a : Fin 3) (b : Bool) (hab : (a = 0 ∧ b = false) ∨ (a = 2 ∧ b = true))
    (s' : List (Fin 3)) (d : Int) :
    pairDist wL (W :: edges) wR (a :: s') d =
    (wL b * wL b) * pairDist (W b) edges wR s' d := by
  unfold pairDist
  have hpairs : pairsOf (a :: s') = (pairsOf s').map (fun p => (b :: p.1, b :: p.2)) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [hpairs, List.map_map]
  have hcongr :
      (pairsOf s').map ((fun p =>
        if (p.2.count true : Int) - (p.1.count true : Int) = d then
          pathW wL (W :: edges) wR p.1 * pathW wL (W :: edges) wR p.2
        else 0) ∘ fun p => (b :: p.1, b :: p.2)) =
      (pairsOf s').map (fun p =>
        (wL b * wL b) *
        (if (p.2.count true : Int) - (p.1.count true : Int) = d then
          pathW (W b) edges wR p.1 * pathW (W b) edges wR p.2
        else 0)) := by
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_def]
    have hcnt : ((b :: p.2).count true : Int) - ((b :: p.1).count true : Int) =
        (p.2.count true : Int) - (p.1.count true : Int) := by
      cases b <;> simp
    rw [hcnt]
    have hpw : ∀ xs : List Bool,
        pathW wL (W :: edges) wR (b :: xs) = wL b * pathW (W b) edges wR xs := by
      intro xs
      cases xs with
      | nil => simp [pathW, edgesW]
      | cons x xs' => simp [pathW, edgesW]
    rw [hpw p.1, hpw p.2]
    split_ifs
    · calc (wL b * pathW (W b) edges wR p.1) * (wL b * pathW (W b) edges wR p.2)
          = wL b * (pathW (W b) edges wR p.1 * (wL b * pathW (W b) edges wR p.2)) :=
              Nat.mul_assoc _ _ _
        _ = wL b * (wL b * (pathW (W b) edges wR p.1 * pathW (W b) edges wR p.2)) := by
              rw [Nat.mul_left_comm (pathW (W b) edges wR p.1)]
        _ = (wL b * wL b) * (pathW (W b) edges wR p.1 * pathW (W b) edges wR p.2) :=
              (Nat.mul_assoc _ _ _).symm
    · simp
  rw [hcongr]
  generalize pairsOf s' = ps
  induction ps with
  | nil => simp
  | cons p ps' ihp => simp only [List.map_cons, List.sum_cons, ihp, Nat.mul_add]

private lemma pathW_append_cut (wL : Bool → Nat) (e1 : List (Bool → Bool → Nat))
    (W : Bool → Bool → Nat) (e2 : List (Bool → Bool → Nat)) (wR : Bool → Nat)
    (xs1 : List Bool) (h1 : xs1.length = e1.length + 1) (b : Bool) (xs2 : List Bool) :
    pathW wL (e1 ++ W :: e2) wR (xs1 ++ b :: xs2) =
    pathW wL e1 (fun x => W x b) xs1 * pathW (fun _ => 1) e2 wR (b :: xs2) := by
  have hedges : ∀ (es1 : List (Bool → Bool → Nat)) (x0 : Bool) (ys1 : List Bool),
      ys1.length = es1.length →
      edgesW (es1 ++ W :: e2) x0 (ys1 ++ b :: xs2) wR =
      edgesW es1 x0 ys1 (fun x => W x b) * edgesW e2 b xs2 wR := by
    intro es1
    induction es1 with
    | nil =>
      intro x0 ys1 hyl
      cases ys1 with
      | nil => simp [edgesW]
      | cons _ _ => simp at hyl
    | cons E es1' ihe =>
      intro x0 ys1 hyl
      cases ys1 with
      | nil => simp at hyl
      | cons y ys1' =>
        simp only [List.length_cons] at hyl
        simp only [List.cons_append, edgesW]
        rw [ihe y ys1' (by omega), Nat.mul_assoc]
  cases xs1 with
  | nil => simp at h1
  | cons x0 ys1 =>
    simp only [List.length_cons] at h1
    simp only [List.cons_append, pathW, Nat.one_mul]
    rw [hedges e1 x0 ys1 (by omega), Nat.mul_assoc]

private lemma pairsOf_append_sum (s1 s2 : List (Fin 3)) (F : List Bool × List Bool → Nat) :
    ((pairsOf (s1 ++ s2)).map F).sum =
    ((pairsOf s1).map (fun p1 =>
      ((pairsOf s2).map (fun p2 => F (p1.1 ++ p2.1, p1.2 ++ p2.2))).sum)).sum := by
  induction s1 generalizing F with
  | nil =>
    simp [pairsOf]
  | cons a s1' ih =>
    rcases a with ⟨av, hav⟩
    match av, hav with
    | 0, _ =>
      simp only [List.cons_append, pairsOf, List.map_map, Function.comp_def]
      exact ih (fun p => F (false :: p.1, false :: p.2))
    | 1, _ =>
      simp only [List.cons_append, pairsOf, List.map_append, List.sum_append,
        List.map_map, Function.comp_def]
      rw [ih (fun p => F (false :: p.1, true :: p.2)),
        ih (fun p => F (true :: p.1, false :: p.2))]
    | 2, _ =>
      simp only [List.cons_append, pairsOf, List.map_map, Function.comp_def]
      exact ih (fun p => F (true :: p.1, true :: p.2))

private lemma pairDist_append_cut (wL : Bool → Nat) (e1 : List (Bool → Bool → Nat))
    (W : Bool → Bool → Nat) (e2 : List (Bool → Bool → Nat)) (wR : Bool → Nat)
    (s1 : List (Fin 3)) (hs1 : s1.length = e1.length + 1)
    (a : Fin 3) (b : Bool) (hab : (a = 0 ∧ b = false) ∨ (a = 2 ∧ b = true))
    (s2 : List (Fin 3)) (d : Int) :
    pairDist wL (e1 ++ W :: e2) wR (s1 ++ a :: s2) d =
    conv s1.length
      (pairDist wL e1 (fun x => W x b) s1)
      (pairDist (fun _ => 1) e2 wR (a :: s2)) d := by
  unfold pairDist conv
  rw [pairsOf_append_sum]

  have hhead2 : ∀ p2 ∈ pairsOf (a :: s2), ∃ u v, p2 = (b :: u, b :: v) := by
    intro p2 hp2
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [pairsOf, List.mem_map] at hp2
      rcases hp2 with ⟨q, _, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
    · simp only [pairsOf, List.mem_map] at hp2
      rcases hp2 with ⟨q, _, rfl⟩
      exact ⟨q.1, q.2, rfl⟩

  have hLHS :
      ((pairsOf s1).map (fun p1 =>
        ((pairsOf (a :: s2)).map (fun p2 =>
          if ((p1.2 ++ p2.2).count true : Int) - ((p1.1 ++ p2.1).count true : Int) = d then
            pathW wL (e1 ++ W :: e2) wR (p1.1 ++ p2.1) *
            pathW wL (e1 ++ W :: e2) wR (p1.2 ++ p2.2)
          else 0)).sum)).sum =
      ((pairsOf s1).map (fun p1 =>
        let d1 := (p1.2.count true : Int) - (p1.1.count true : Int)
        (pathW wL e1 (fun x => W x b) p1.1 * pathW wL e1 (fun x => W x b) p1.2) *
        ((pairsOf (a :: s2)).map (fun p2 =>
          if (p2.2.count true : Int) - (p2.1.count true : Int) = d - d1 then
            pathW (fun _ => 1) e2 wR p2.1 * pathW (fun _ => 1) e2 wR p2.2
          else 0)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p1 hp1
    have hlen1 := pairsOf_len s1 p1 hp1
    have h1a : p1.1.length = e1.length + 1 := by omega
    have h1b : p1.2.length = e1.length + 1 := by omega
    have hinner :
        ((pairsOf (a :: s2)).map (fun p2 =>
          if ((p1.2 ++ p2.2).count true : Int) - ((p1.1 ++ p2.1).count true : Int) = d then
            pathW wL (e1 ++ W :: e2) wR (p1.1 ++ p2.1) *
            pathW wL (e1 ++ W :: e2) wR (p1.2 ++ p2.2)
          else 0)) =
        ((pairsOf (a :: s2)).map (fun p2 =>
          (pathW wL e1 (fun x => W x b) p1.1 * pathW wL e1 (fun x => W x b) p1.2) *
          (if (p2.2.count true : Int) - (p2.1.count true : Int) =
              d - ((p1.2.count true : Int) - (p1.1.count true : Int)) then
            pathW (fun _ => 1) e2 wR p2.1 * pathW (fun _ => 1) e2 wR p2.2
          else 0))) := by
      apply List.map_congr_left
      intro p2 hp2
      rcases hhead2 p2 hp2 with ⟨u, v, rfl⟩
      rw [pathW_append_cut wL e1 W e2 wR p1.1 h1a b u,
        pathW_append_cut wL e1 W e2 wR p1.2 h1b b v]
      have hcnt : ((p1.2 ++ b :: v).count true : Int) - ((p1.1 ++ b :: u).count true : Int) = d ↔
          ((b :: v).count true : Int) - ((b :: u).count true : Int) =
            d - ((p1.2.count true : Int) - (p1.1.count true : Int)) := by
        simp only [List.count_append]; omega
      simp only [hcnt]
      split_ifs
      · ac_rfl
      · simp
    rw [hinner]
    generalize pairsOf (a :: s2) = ps2
    induction ps2 with
    | nil => simp
    | cons p2 ps2' ih2 => simp only [List.map_cons, List.sum_cons, ih2, Nat.mul_add]
  rw [hLHS]

  let G : Int → Nat := fun x =>
    ((pairsOf (a :: s2)).map (fun p2 =>
      if (p2.2.count true : Int) - (p2.1.count true : Int) = d - x then
        pathW (fun _ => 1) e2 wR p2.1 * pathW (fun _ => 1) e2 wR p2.2
      else 0)).sum
  have hgroup : ∀ (ps : List (List Bool × List Bool)) (B : Nat),
      (∀ p ∈ ps, -(B : Int) ≤ (p.2.count true : Int) - (p.1.count true : Int) ∧
        (p.2.count true : Int) - (p.1.count true : Int) ≤ (B : Int)) →
      (ps.map (fun p =>
        (pathW wL e1 (fun x => W x b) p.1 * pathW wL e1 (fun x => W x b) p.2) *
        G ((p.2.count true : Int) - (p.1.count true : Int)))).sum =
      ((List.range (2 * B + 1)).map (fun (j : Nat) =>
        (ps.map (fun p =>
          if (p.2.count true : Int) - (p.1.count true : Int) = (j : Int) - (B : Int) then
            pathW wL e1 (fun x => W x b) p.1 * pathW wL e1 (fun x => W x b) p.2
          else 0)).sum * G ((j : Int) - (B : Int)))).sum := by
    intro ps B hps
    induction ps with
    | nil =>
      simp only [List.map_nil, List.sum_nil, Nat.zero_mul]
      have hrep : (List.range (2 * B + 1)).map (fun (_ : Nat) => (0 : Nat)) =
          List.replicate (2 * B + 1) 0 := by
        apply List.ext_getElem <;> simp
      simp [hrep]
    | cons p ps' ihp =>
      have hpB := hps p (by simp)
      have hps' : ∀ q ∈ ps', -(B : Int) ≤ (q.2.count true : Int) - (q.1.count true : Int) ∧
          (q.2.count true : Int) - (q.1.count true : Int) ≤ (B : Int) :=
        fun q hq => hps q (by simp [hq])
      simp only [List.map_cons, List.sum_cons, ihp hps', Nat.add_mul]
      have hsplit_sum : ∀ (L : List Nat) (f1 f2 : Nat → Nat),
          (L.map (fun j => f1 j + f2 j)).sum = (L.map f1).sum + (L.map f2).sum := by
        intro L f1 f2
        induction L with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.sum_cons, ihx]; omega
      rw [hsplit_sum]
      congr 1

      let d1 : Int := (p.2.count true : Int) - (p.1.count true : Int)
      let Wp : Nat := pathW wL e1 (fun x => W x b) p.1 * pathW wL e1 (fun x => W x b) p.2
      have hd1_ge : -(B : Int) ≤ d1 := hpB.1
      have hkronecker : ∀ N : Nat,
          ((List.range N).map (fun (j : Nat) => (if d1 = (j : Int) - (B : Int) then Wp else 0) *
            G ((j : Int) - (B : Int)))).sum =
          if (d1 + (B : Int)).toNat < N then Wp * G d1 else 0 := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [List.range_succ, List.map_append, List.sum_append, ihN]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases h1 : (d1 + (B : Int)).toNat < N
          · by_cases h2 : d1 = (N : Int) - (B : Int)
            · omega
            · have h3 : (d1 + (B : Int)).toNat < N + 1 := by omega
              simp [h1, h2, h3]
          · by_cases h2 : d1 = (N : Int) - (B : Int)
            · simp [h2]
            · have h3 : ¬ ((d1 + (B : Int)).toNat < N + 1) := by omega
              simp [h1, h2, h3]
      rw [hkronecker (2 * B + 1)]
      have hlt : (d1 + (B : Int)).toNat < 2 * B + 1 := by omega
      simp [hlt, Wp, d1]
  apply hgroup (pairsOf s1) s1.length
  intro p hp
  have hlen := pairsOf_len s1 p hp
  have hc1 : p.1.count true ≤ s1.length := by
    have hc := List.count_le_length (a := true) (l := p.1); omega
  have hc2 : p.2.count true ≤ s1.length := by
    have hc := List.count_le_length (a := true) (l := p.2); omega
  omega

private lemma pairDist_symUni_aux :
    ∀ (n : Nat) (s : List (Fin 3)) (edges : List (Bool → Bool → Nat))
      (wL wR : Bool → Nat),
      s.length = n →
      s.length = edges.length + 1 →
      (∀ W ∈ edges, ValidEdge W) →
      SymUni (pairDist wL edges wR s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s edges wL wR hsn hsl hE
    cases s with
    | nil => simp at hsl
    | cons a s' =>
      rcases a with ⟨av, hav⟩
      match av, hav with
      | 0, _ =>
        change SymUni (pairDist wL edges wR (0 :: s'))
        cases edges with
        | nil =>
          cases s' with
          | nil =>
            have hconst : pairDist wL [] wR [0] = fun d => (wL false * wR false * (wL false * wR false)) * bE 0 d := by
              funext d
              simp [pairDist, pairsOf, pathW, edgesW, bE]
              split_ifs <;> omega
            rw [hconst]
            exact symUni_scale _ ⟨fun m => by unfold bE; split_ifs <;> omega,
              fun m => by unfold bE; split_ifs <;> omega⟩
          | cons _ _ => simp at hsl
        | cons W edges' =>
          have hsub : pairDist wL (W :: edges') wR (0 :: s') =
              fun d => (wL false * wL false) * pairDist (W false) edges' wR s' d :=
            funext (pairDist_cons_fixed wL W edges' wR 0 false (Or.inl ⟨rfl, rfl⟩) s')
          rw [hsub]
          apply symUni_scale
          exact ih s'.length (by simp at hsn; omega) s' edges' (W false) wR rfl
            (by simp at hsl; omega) (fun W' h => hE W' (by simp [h]))
      | 2, _ =>
        change SymUni (pairDist wL edges wR (2 :: s'))
        cases edges with
        | nil =>
          cases s' with
          | nil =>
            have hconst : pairDist wL [] wR [2] = fun d => (wL true * wR true * (wL true * wR true)) * bE 0 d := by
              funext d
              simp [pairDist, pairsOf, pathW, edgesW, bE]
              split_ifs <;> omega
            rw [hconst]
            exact symUni_scale _ ⟨fun m => by unfold bE; split_ifs <;> omega,
              fun m => by unfold bE; split_ifs <;> omega⟩
          | cons _ _ => simp at hsl
        | cons W edges' =>
          have hsub : pairDist wL (W :: edges') wR (2 :: s') =
              fun d => (wL true * wL true) * pairDist (W true) edges' wR s' d :=
            funext (pairDist_cons_fixed wL W edges' wR 2 true (Or.inr ⟨rfl, rfl⟩) s')
          rw [hsub]
          apply symUni_scale
          exact ih s'.length (by simp at hsn; omega) s' edges' (W true) wR rfl
            (by simp at hsl; omega) (fun W' h => hE W' (by simp [h]))
      | 1, _ =>
        change SymUni (pairDist wL edges wR (1 :: s'))
        have hsl1 : (1 :: s').length = edges.length + 1 := hsl

        let p1 := (1 :: s').takeWhile (· == (1 : Fin 3))
        let p2 := (1 :: s').dropWhile (· == (1 : Fin 3))
        have hcat : p1 ++ p2 = 1 :: s' := List.takeWhile_append_dropWhile
        have hp1_pos : 0 < p1.length := by
          have : p1 = 1 :: s'.takeWhile (· == (1 : Fin 3)) := by
            simp [p1]
          rw [this]; simp
        have htw_mem : ∀ (l : List (Fin 3)) (x : Fin 3),
            x ∈ l.takeWhile (· == (1 : Fin 3)) → x = 1 := by
          intro l x hx
          induction l with
          | nil => simp at hx
          | cons y ys ihy =>
            simp only [List.takeWhile_cons] at hx
            by_cases hy : (y == (1 : Fin 3)) = true
            · simp only [hy, ↓reduceIte, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · simpa using hy
              · exact ihy hx'
            · simp [hy] at hx
        have hp1_ones : p1 = onesVec p1.length := by
          unfold onesVec
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            rw [List.getElem_replicate]
            exact htw_mem (1 :: s') p1[i] (List.getElem_mem hi1)
        cases hp2 : p2 with
        | nil =>

          have hall : (1 :: s') = onesVec (edges.length + 1) := by
            rw [← hcat, hp2, List.append_nil, hp1_ones]
            have hlenp : p1.length = edges.length + 1 := by
              rw [← hcat, hp2, List.append_nil] at hsl1; exact hsl1
            rw [hlenp]
          rw [hall]
          have hfn : pairDist wL edges wR (onesVec (edges.length + 1)) =
              fun d => (wL false * wL true * (wR false * wR true)) *
                isingTotal (edges.map isFerro) d :=
            funext (pairDist_ones wL edges hE wR)
          rw [hfn]
          exact symUni_scale _ (isingTotal_symUni (edges.map isFerro))
        | cons a2 s2 =>

          have ha2_ne : a2 ≠ 1 := by
            have hdw : ∀ (l : List (Fin 3)) (x : Fin 3) (t : List (Fin 3)),
                l.dropWhile (· == (1 : Fin 3)) = x :: t → x ≠ 1 := by
              intro l
              induction l with
              | nil => intro x t h; simp at h
              | cons y ys ihy =>
                intro x t h
                simp only [List.dropWhile_cons] at h
                cases hy : (y == (1 : Fin 3))
                · simp [hy] at h
                  rcases h with ⟨rfl, _⟩
                  intro h1; subst h1; simp at hy
                · simp [hy] at h
                  exact ihy x t h
            exact hdw (1 :: s') a2 s2 hp2
          have hlen_sum : p1.length + (s2.length + 1) = edges.length + 1 := by
            have := congrArg List.length hcat
            rw [hp2] at this
            simp only [List.length_append, List.length_cons] at this hsl
            omega
          let e1 := edges.take (p1.length - 1)
          let erest := edges.drop (p1.length - 1)
          have hecat : e1 ++ erest = edges := List.take_append_drop _ _
          have he1_len : e1.length = p1.length - 1 := by
            simp only [e1, List.length_take]; omega
          cases herest : erest with
          | nil =>
            have := congrArg List.length hecat
            rw [herest, List.append_nil, he1_len] at this
            omega
          | cons Wcut e2 =>
            have he_eq : edges = e1 ++ Wcut :: e2 := by rw [← hecat, herest]
            have hs_eq : (1 :: s') = p1 ++ a2 :: s2 := by rw [← hcat, hp2]
            have he1_val : ∀ W ∈ e1, ValidEdge W := fun W h => hE W (by rw [he_eq]; simp [h])
            have he2_val : ∀ W ∈ e2, ValidEdge W := fun W h => hE W (by rw [he_eq]; simp [h])
            have hp1_len : p1.length = e1.length + 1 := by omega
            have hs2_len : (a2 :: s2).length = e2.length + 1 := by
              have := congrArg List.length he_eq
              simp only [List.length_append, List.length_cons] at this ⊢
              omega
            have hlt_s2 : (a2 :: s2).length < n := by
              have := congrArg List.length hs_eq
              simp only [List.length_append, List.length_cons] at this hsn ⊢
              omega

            have hab : ∃ b : Bool, (a2 = 0 ∧ b = false) ∨ (a2 = 2 ∧ b = true) := by
              rcases a2 with ⟨av2, hav2⟩
              match av2, hav2 with
              | 0, _ => exact ⟨false, Or.inl ⟨rfl, rfl⟩⟩
              | 1, _ => exact absurd rfl ha2_ne
              | 2, _ => exact ⟨true, Or.inr ⟨rfl, rfl⟩⟩
            rcases hab with ⟨b, hab⟩
            rw [hs_eq, he_eq]
            have hconv : pairDist wL (e1 ++ Wcut :: e2) wR (p1 ++ a2 :: s2) =
                conv p1.length
                  (pairDist wL e1 (fun x => Wcut x b) p1)
                  (pairDist (fun _ => 1) e2 wR (a2 :: s2)) :=
              funext (pairDist_append_cut wL e1 Wcut e2 wR p1 hp1_len a2 b hab s2)
            rw [hconv]
            have hpre_sym : SymUni (pairDist wL e1 (fun x => Wcut x b) p1) := by
              have hp1_eq : p1 = onesVec (e1.length + 1) := by
                rw [hp1_ones, hp1_len]
              rw [hp1_eq]
              have hfn : pairDist wL e1 (fun x => Wcut x b) (onesVec (e1.length + 1)) =
                  fun d => (wL false * wL true * (Wcut false b * Wcut true b)) *
                    isingTotal (e1.map isFerro) d :=
                funext (pairDist_ones wL e1 he1_val (fun x => Wcut x b))
              rw [hfn]
              exact symUni_scale _ (isingTotal_symUni (e1.map isFerro))
            have hpre_bnd : Bounded p1.length (pairDist wL e1 (fun x => Wcut x b) p1) :=
              pairDist_bounded wL e1 (fun x => Wcut x b) p1
            have hsuf_sym : SymUni (pairDist (fun _ => 1) e2 wR (a2 :: s2)) :=
              ih (a2 :: s2).length hlt_s2 (a2 :: s2) e2 (fun _ => 1) wR rfl hs2_len he2_val
            exact symUni_conv p1.length hpre_sym hpre_bnd hsuf_sym

lemma chainHist_hankel (wL : Bool → Nat) (edges : List (Bool → Bool → Nat))
    (hE : ∀ W ∈ edges, ValidEdge W) (wR : Bool → Nat)
    (a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) :
    chainHist wL edges wR (a - 1) * chainHist wL edges wR (b + 1) ≤
    chainHist wL edges wR a * chainHist wL edges wR b := by
  rw [chainHist_mul_eq_sum_pairDist, chainHist_mul_eq_sum_pairDist]
  have hsum_ab : (a - 1) + (b + 1) = a + b := by omega
  rw [hsum_ab]
  have hle_map : ∀ (ss : List (List (Fin 3))) (f1 f2 : List (Fin 3) → Nat),
      (∀ s ∈ ss, f1 s ≤ f2 s) → (ss.map f1).sum ≤ (ss.map f2).sum := by
    intro ss f1 f2 h
    induction ss with
    | nil => simp
    | cons s ss' ihs =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h s (by simp)) (ihs (fun x hx => h x (by simp [hx])))
  apply hle_map
  intro s hs
  have hsl : s.length = edges.length + 1 := by
    have hall_len : ∀ (n : Nat) (t : List (Fin 3)), t ∈ allFin3 n → t.length = n := by
      intro n
      induction n with
      | zero => intro t ht; simp [allFin3] at ht; subst ht; rfl
      | succ n ihn =>
        intro t ht
        simp only [allFin3, List.mem_append, List.mem_map] at ht
        rcases ht with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩ <;>
          simp [ihn u hu]
    exact hall_len (edges.length + 1) s hs
  split_ifs
  · have hsym := pairDist_symUni_aux s.length s edges wL wR rfl hsl hE
    have hstep := hsym.2 (b - a)
    have hd1 : (((b - a : Nat) : Int) + 2) = ((b + 1 : Nat) : Int) - ((a - 1 : Nat) : Int) := by
      omega
    have hd2 : ((b - a : Nat) : Int) = (b : Int) - (a : Int) := by omega
    rw [hd1, hd2] at hstep
    exact hstep
  · exact Nat.le_refl 0

def gapW : Fin 3 → Fin 3 → Nat → Nat
  | c1, c2, 0 => if c1 = c2 then 0 else 1
  | c1, ⟨0, _⟩, m + 1 => gapW c1 1 m
  | c1, ⟨1, _⟩, m + 1 => gapW c1 0 m
  | c1, ⟨2, _⟩, m + 1 => gapW c1 0 m + gapW c1 1 m

def foldRG (m : Nat) (f : Fin 3 → Nat → Nat) : Fin 3 → Nat → Nat :=
  match m with
  | 0 => f
  | m' + 1 => dpStepFn (foldRG m' f) [0, 1]

private lemma dpClosedFn_foldRG (m : Nat) (f : Fin 3 → Nat → Nat) (c2 : Fin 3) (k : Nat) :
    dpClosedFn (foldRG m f) c2 k =
    gapW 0 c2 m * f 0 k + gapW 1 c2 m * f 1 k + gapW 2 c2 m * f 2 k := by
  induction m generalizing c2 with
  | zero =>
    rcases c2 with ⟨cv, hcv⟩
    match cv, hcv with
    | 0, _ => simp [foldRG, dpClosedFn, gapW]
    | 1, _ => simp [foldRG, dpClosedFn, gapW]
    | 2, _ => simp [foldRG, dpClosedFn, gapW]
  | succ m ih =>
    have hstep0 : dpStepFn (foldRG m f) [0, 1] 0 k = dpClosedFn (foldRG m f) 0 k := by
      simp [dpStepFn, dpClosedFn, countColor]
    have hstep1 : dpStepFn (foldRG m f) [0, 1] 1 k = dpClosedFn (foldRG m f) 1 k := by
      simp [dpStepFn, dpClosedFn, countColor]
    have hstep2 : dpStepFn (foldRG m f) [0, 1] 2 k = 0 := by
      cases k <;> simp [dpStepFn, countColor]
    rcases c2 with ⟨cv, hcv⟩
    match cv, hcv with
    | 0, _ =>
      simp only [foldRG, dpClosedFn, gapW, hstep1, hstep2, Nat.add_zero]
      exact ih 1
    | 1, _ =>
      simp only [foldRG, dpClosedFn, gapW, hstep0, hstep2, Nat.add_zero]
      exact ih 0
    | 2, _ =>
      change dpStepFn (foldRG m f) [0, 1] 0 k + dpStepFn (foldRG m f) [0, 1] 1 k =
        (gapW 0 0 m + gapW 0 1 m) * f 0 k + (gapW 1 0 m + gapW 1 1 m) * f 1 k +
        (gapW 2 0 m + gapW 2 1 m) * f 2 k
      rw [hstep0, hstep1, ih 0, ih 1]
      simp only [Nat.add_mul]
      omega

private lemma gapW_nonblue_sum (c1 : Fin 3) (hc1 : c1 = 0 ∨ c1 = 1) (m : Nat) :
    gapW c1 0 m + gapW c1 1 m = 1 := by
  induction m with
  | zero =>
    rcases hc1 with rfl | rfl <;> decide
  | succ m ih =>
    simp only [gapW]
    omega

private lemma gapW_blue_nonblue (m : Nat) :
    gapW 2 0 m = 1 ∧ gapW 2 1 m = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [gapW]
    exact ⟨ih.2, ih.1⟩

private lemma gapW_nonblue_blue (c1 : Fin 3) (hc1 : c1 = 0 ∨ c1 = 1) (m : Nat) :
    gapW c1 2 m = 1 := by
  cases m with
  | zero => rcases hc1 with rfl | rfl <;> decide
  | succ m =>
    simp only [gapW]
    exact gapW_nonblue_sum c1 hc1 m

private lemma gapW_blue_blue (m : Nat) :
    gapW 2 2 m = if m = 0 then 0 else 2 := by
  cases m with
  | zero => decide
  | succ m =>
    simp only [gapW, Nat.succ_ne_zero, ↓reduceIte]
    have h := gapW_blue_nonblue m
    omega

private lemma gapW_nonblue_nonblue (c1 c2 : Fin 3) (hc1 : c1 = 0 ∨ c1 = 1)
    (hc2 : c2 = 0 ∨ c2 = 1) (m : Nat) :
    gapW c1 c2 m = 0 ∨ gapW c1 c2 m = 1 := by
  have hs := gapW_nonblue_sum c1 hc1 m
  rcases hc2 with rfl | rfl <;> omega

def colOf (fc : Bool) (isBlue : Bool) : Fin 3 :=
  if isBlue then 2 else if fc then 1 else 0

private lemma gapW_validEdge (fc1 fc2 : Bool) (m : Nat) :
    ValidEdge (fun b1 b2 => gapW (colOf fc1 b1) (colOf fc2 b2) m) := by
  have hc1 : colOf fc1 false = 0 ∨ colOf fc1 false = 1 := by cases fc1 <;> simp [colOf]
  have hc2 : colOf fc2 false = 0 ∨ colOf fc2 false = 1 := by cases fc2 <;> simp [colOf]
  constructor
  · dsimp only
    have h1 := gapW_nonblue_blue (colOf fc1 false) hc1 m
    have h2 : gapW 2 (colOf fc2 false) m = 1 := by
      rcases hc2 with h | h <;> rw [h]
      · exact (gapW_blue_nonblue m).1
      · exact (gapW_blue_nonblue m).2
    have ht1 : colOf fc1 true = 2 := rfl
    have ht2 : colOf fc2 true = 2 := rfl
    rw [ht1, ht2, h1, h2]
  · dsimp only
    have h1 := gapW_nonblue_nonblue (colOf fc1 false) (colOf fc2 false) hc1 hc2 m
    have h2 := gapW_blue_blue m
    have ht1 : colOf fc1 true = 2 := rfl
    have ht2 : colOf fc2 true = 2 := rfl
    rw [ht1, ht2, h2]
    rcases h1 with h0 | h1a
    · rw [h0]; simp
    · rw [h1a]; split_ifs <;> simp

def parseDomains : List (List (Fin 3)) → Nat × List (Bool × Nat)
  | [] => (0, [])
  | d :: ds =>
    let (m, rest) := parseDomains ds
    if d == [0, 1] then (m + 1, rest)
    else if d == [0, 2] then (0, (false, m) :: rest)
    else (0, (true, m) :: rest)

def isValidDomain (d : List (Fin 3)) : Prop :=
  d = [0, 1] ∨ d = [0, 2] ∨ d = [1, 2]

def chainStepFn (f : Bool → Nat → Nat) (W : Bool → Bool → Nat) : Bool → Nat → Nat :=
  fun b k =>
    match b with
    | false => W false false * f false k + W true false * f true k
    | true => match k with
      | 0 => 0
      | k' + 1 => W false true * f false k' + W true true * f true k'

def chainInitFn (wL : Bool → Nat) : Bool → Nat → Nat :=
  fun b k => if k = (if b then 1 else 0) then wL b else 0

def chainRunFn (wL : Bool → Nat) (edges : List (Bool → Bool → Nat)) : Bool → Nat → Nat :=
  edges.foldl chainStepFn (chainInitFn wL)

private lemma chainRunFn_eq_allBools (wL : Bool → Nat) (edges : List (Bool → Bool → Nat))
    (wR : Bool → Nat) (k : Nat) :
    wR false * chainRunFn wL edges false k + wR true * chainRunFn wL edges true k =
    chainHist wL edges wR k := by

  have hgen : ∀ (es : List (Bool → Bool → Nat)) (wL' : Bool → Nat) (wR' : Bool → Nat) (k' : Nat),
      wR' false * chainRunFn wL' es false k' + wR' true * chainRunFn wL' es true k' =
      chainHist wL' es wR' k' := by
    intro es
    induction es with
    | nil =>
      intro wL' wR' k'
      cases k' with
      | zero => simp [chainRunFn, chainInitFn, chainHist, allBools, pathW, edgesW, Nat.mul_comm]
      | succ j =>
        cases j with
        | zero => simp [chainRunFn, chainInitFn, chainHist, allBools, pathW, edgesW, Nat.mul_comm]
        | succ _ => simp [chainRunFn, chainInitFn, chainHist, allBools, pathW, edgesW]
    | cons W es' ih =>
      intro wL' wR' k'

      unfold chainHist
      have hall : allBools ((W :: es').length + 1) =
          (allBools (es'.length + 1)).map (false :: ·) ++
          (allBools (es'.length + 1)).map (true :: ·) := rfl
      rw [hall]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
      have hfirst : ∀ (b : Bool) (xs : List Bool),
          pathW wL' (W :: es') wR' (b :: xs) = wL' b * pathW (W b) es' wR' xs := by
        intro b xs
        cases xs with
        | nil => simp [pathW, edgesW]
        | cons _ _ => simp [pathW, edgesW]
      have hfalse :
          ((allBools (es'.length + 1)).map (fun xs =>
            if (false :: xs).count true = k' then pathW wL' (W :: es') wR' (false :: xs) else 0)).sum =
          wL' false * chainHist (W false) es' wR' k' := by
        unfold chainHist
        have hcongr :
            ((allBools (es'.length + 1)).map (fun xs =>
              if (false :: xs).count true = k' then pathW wL' (W :: es') wR' (false :: xs) else 0)) =
            ((allBools (es'.length + 1)).map (fun xs =>
              wL' false * (if xs.count true = k' then pathW (W false) es' wR' xs else 0))) := by
          apply List.map_congr_left
          intro xs _
          rw [hfirst false xs]
          have hcf : (false :: xs).count true = xs.count true := by simp
          rw [hcf]
          split_ifs <;> simp
        rw [hcongr]
        generalize allBools (es'.length + 1) = ls
        induction ls with
        | nil => simp
        | cons x xs ihx => simp only [List.map_cons, List.sum_cons, ihx, Nat.mul_add]
      have htrue :
          ((allBools (es'.length + 1)).map (fun xs =>
            if (true :: xs).count true = k' then pathW wL' (W :: es') wR' (true :: xs) else 0)).sum =
          match k' with
          | 0 => 0
          | j + 1 => wL' true * chainHist (W true) es' wR' j := by
        cases k' with
        | zero =>
          dsimp only
          generalize allBools (es'.length + 1) = ls
          induction ls with
          | nil => simp
          | cons x xs ihx =>
            rw [List.map_cons, List.sum_cons, ihx]
            simp
        | succ j =>
          dsimp only
          unfold chainHist
          have hcongr :
              ((allBools (es'.length + 1)).map (fun xs =>
                if (true :: xs).count true = j + 1 then pathW wL' (W :: es') wR' (true :: xs) else 0)) =
              ((allBools (es'.length + 1)).map (fun xs =>
                wL' true * (if xs.count true = j then pathW (W true) es' wR' xs else 0))) := by
            apply List.map_congr_left
            intro xs _
            rw [hfirst true xs]
            have hct : (true :: xs).count true = xs.count true + 1 := by simp
            rw [hct]
            have hcmp : xs.count true + 1 = j + 1 ↔ xs.count true = j := by omega
            simp only [hcmp]
            split_ifs <;> simp
          rw [hcongr]
          generalize allBools (es'.length + 1) = ls
          induction ls with
          | nil => simp
          | cons x xs ihx => simp only [List.map_cons, List.sum_cons, ihx, Nat.mul_add]
      rw [hfalse, htrue]

      have hlin : ∀ (l : List (Bool → Bool → Nat)) (c1 c2 : Nat)
          (f1 f2 : Bool → Nat → Nat),
          ∀ b j, l.foldl chainStepFn (fun b' j' => c1 * f1 b' j' + c2 * f2 b' j') b j =
            c1 * l.foldl chainStepFn f1 b j + c2 * l.foldl chainStepFn f2 b j := by
        intro l c1 c2
        induction l with
        | nil => intro f1 f2 b j; rfl
        | cons E l' ihl =>
          intro f1 f2 b j
          simp only [List.foldl_cons]
          have hstep : chainStepFn (fun b' j' => c1 * f1 b' j' + c2 * f2 b' j') E =
              fun b' j' => c1 * chainStepFn f1 E b' j' + c2 * chainStepFn f2 E b' j' := by
            funext b' j'
            cases b' with
            | false =>
              simp only [chainStepFn, Nat.mul_add]
              have h1 : E false false * (c1 * f1 false j') = c1 * (E false false * f1 false j') := by
                rw [Nat.mul_left_comm]
              have h2 : E false false * (c2 * f2 false j') = c2 * (E false false * f2 false j') := by
                rw [Nat.mul_left_comm]
              have h3 : E true false * (c1 * f1 true j') = c1 * (E true false * f1 true j') := by
                rw [Nat.mul_left_comm]
              have h4 : E true false * (c2 * f2 true j') = c2 * (E true false * f2 true j') := by
                rw [Nat.mul_left_comm]
              rw [h1, h2, h3, h4]; omega
            | true =>
              cases j' with
              | zero => simp [chainStepFn]
              | succ r =>
                simp only [chainStepFn, Nat.mul_add]
                have h1 : E false true * (c1 * f1 false r) = c1 * (E false true * f1 false r) := by
                  rw [Nat.mul_left_comm]
                have h2 : E false true * (c2 * f2 false r) = c2 * (E false true * f2 false r) := by
                  rw [Nat.mul_left_comm]
                have h3 : E true true * (c1 * f1 true r) = c1 * (E true true * f1 true r) := by
                  rw [Nat.mul_left_comm]
                have h4 : E true true * (c2 * f2 true r) = c2 * (E true true * f2 true r) := by
                  rw [Nat.mul_left_comm]
                rw [h1, h2, h3, h4]; omega
          rw [hstep, ihl]
      have hshift : ∀ (l : List (Bool → Bool → Nat)) (f : Bool → Nat → Nat) (b : Bool) (j : Nat),
          l.foldl chainStepFn (fun b' j' => match j' with | 0 => 0 | r + 1 => f b' r) b j =
          match j with | 0 => 0 | r + 1 => l.foldl chainStepFn f b r := by
        intro l
        induction l with
        | nil => intro f b j; rfl
        | cons E l' ihl =>
          intro f b j
          simp only [List.foldl_cons]
          have hstep : chainStepFn (fun b' j' => match j' with | 0 => 0 | r + 1 => f b' r) E =
              fun b' j' => match j' with | 0 => 0 | r + 1 => chainStepFn f E b' r := by
            funext b' j'
            cases b' with
            | false =>
              cases j' with
              | zero => simp [chainStepFn]
              | succ r => simp [chainStepFn]
            | true =>
              cases j' with
              | zero => simp [chainStepFn]
              | succ r =>
                cases r with
                | zero => simp [chainStepFn]
                | succ r' => simp [chainStepFn]
          rw [hstep, ihl]
      have hinit_step : chainStepFn (chainInitFn wL') W =
          fun b' j' => wL' false * chainInitFn (W false) b' j' +
            wL' true * (match j' with | 0 => 0 | r + 1 => chainInitFn (W true) b' r) := by
        funext b' j'
        cases b' with
        | false =>
          cases j' with
          | zero => simp [chainStepFn, chainInitFn, Nat.mul_comm]
          | succ r =>
            cases r with
            | zero => simp [chainStepFn, chainInitFn, Nat.mul_comm]
            | succ r' => simp [chainStepFn, chainInitFn]
        | true =>
          cases j' with
          | zero => simp [chainStepFn, chainInitFn]
          | succ r =>
            cases r with
            | zero => simp [chainStepFn, chainInitFn, Nat.mul_comm]
            | succ r' =>
              cases r' with
              | zero => simp [chainStepFn, chainInitFn, Nat.mul_comm]
              | succ r'' => simp [chainStepFn, chainInitFn]
      unfold chainRunFn
      simp only [List.foldl_cons]
      rw [hinit_step]
      rw [hlin es' (wL' false) (wL' true) _ _ false k',
        hlin es' (wL' false) (wL' true) _ _ true k',
        hshift es' _ false k', hshift es' _ true k']
      cases k' with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        rw [← ih (W false) wR' 0]
        unfold chainRunFn
        rw [Nat.mul_left_comm (wR' false), Nat.mul_left_comm (wR' true), ← Nat.mul_add]
      | succ j =>
        dsimp only
        rw [← ih (W false) wR' (j + 1), ← ih (W true) wR' j]
        unfold chainRunFn
        simp only [Nat.mul_add]
        have h1 : wR' false * (wL' false * es'.foldl chainStepFn (chainInitFn (W false)) false (j + 1)) =
            wL' false * (wR' false * es'.foldl chainStepFn (chainInitFn (W false)) false (j + 1)) := by
          rw [Nat.mul_left_comm]
        have h2 : wR' true * (wL' false * es'.foldl chainStepFn (chainInitFn (W false)) true (j + 1)) =
            wL' false * (wR' true * es'.foldl chainStepFn (chainInitFn (W false)) true (j + 1)) := by
          rw [Nat.mul_left_comm]
        have h3 : wR' false * (wL' true * es'.foldl chainStepFn (chainInitFn (W true)) false j) =
            wL' true * (wR' false * es'.foldl chainStepFn (chainInitFn (W true)) false j) := by
          rw [Nat.mul_left_comm]
        have h4 : wR' true * (wL' true * es'.foldl chainStepFn (chainInitFn (W true)) true j) =
            wL' true * (wR' true * es'.foldl chainStepFn (chainInitFn (W true)) true j) := by
          rw [Nat.mul_left_comm]
        rw [h1, h2, h3, h4]
        omega
  exact hgen edges wL wR k

def buildEdges : Bool → Nat → List (Bool × Nat) → List (Bool → Bool → Nat)
  | _, _, [] => []
  | fc, m, (fc2, m2) :: rest =>
    (fun b1 b2 => gapW (colOf fc b1) (colOf fc2 b2) m) :: buildEdges fc2 m2 rest

def lastCap : Bool → Nat → List (Bool × Nat) → Bool × Nat
  | fc, m, [] => (fc, m)
  | _, _, (fc2, m2) :: rest => lastCap fc2 m2 rest

private lemma buildEdges_valid (fc : Bool) (m : Nat) (tail : List (Bool × Nat)) :
    ∀ W ∈ buildEdges fc m tail, ValidEdge W := by
  induction tail generalizing fc m with
  | nil => intro W h; simp [buildEdges] at h
  | cons p rest ih =>
    rcases p with ⟨fc2, m2⟩
    intro W h
    simp only [buildEdges, List.mem_cons] at h
    rcases h with rfl | h'
    · exact gapW_validEdge fc fc2 m
    · exact ih fc2 m2 W h'

private def domOfBool (fc : Bool) : List (Fin 3) :=
  if fc then [1, 2] else [0, 2]

private lemma dpStepFn_rg_rep (m : Nat) (f : Fin 3 → Nat → Nat) :
    (List.replicate m ([0, 1] : List (Fin 3))).foldl dpStepFn f = foldRG m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    have hcomm : ∀ n (g : Fin 3 → Nat → Nat),
        foldRG n (dpStepFn g [0, 1]) = foldRG (n + 1) g := by
      intro n
      induction n with
      | zero => intro g; rfl
      | succ n ihn => intro g; simp only [foldRG]; rw [ihn g]; rfl
    rw [ih (dpStepFn f [0, 1]), hcomm m f]

private lemma dpStepFn_cap (f : Fin 3 → Nat → Nat) (fc : Bool) :
    dpStepFn f (domOfBool fc) (colOf fc false) = (fun k => dpClosedFn f (colOf fc false) k) ∧
    dpStepFn f (domOfBool fc) 2 = (fun k => match k with | 0 => 0 | j + 1 => dpClosedFn f 2 j) ∧
    dpStepFn f (domOfBool fc) (colOf (!fc) false) = (fun _ => 0) := by
  cases fc with
  | false =>
    refine ⟨?_, ?_, ?_⟩
    · funext k; simp [domOfBool, colOf, dpStepFn, dpClosedFn, countColor]
    · funext k; cases k <;> simp [domOfBool, dpStepFn, dpClosedFn, countColor]
    · funext k; simp [domOfBool, colOf, dpStepFn, countColor]
  | true =>
    refine ⟨?_, ?_, ?_⟩
    · funext k; simp [domOfBool, colOf, dpStepFn, dpClosedFn, countColor]
    · funext k; cases k <;> simp [domOfBool, dpStepFn, dpClosedFn, countColor]
    · funext k; simp [domOfBool, colOf, dpStepFn, countColor]

def unparseTail : List (Bool × Nat) → List (List (Fin 3))
  | [] => []
  | (fc, m) :: rest => domOfBool fc :: List.replicate m [0, 1] ++ unparseTail rest

private lemma parseDomains_sound (ds : List (List (Fin 3)))
    (hvalid : ∀ d ∈ ds, isValidDomain d) :
    let (m0, tail) := parseDomains ds
    ds = List.replicate m0 [0, 1] ++ unparseTail tail := by
  induction ds with
  | nil => simp [parseDomains, unparseTail]
  | cons d ds ih =>
    have hd : isValidDomain d := hvalid d (by simp)
    have hds : ∀ x ∈ ds, isValidDomain x := fun x hx => hvalid x (by simp [hx])
    have hrec := ih hds
    unfold parseDomains
    rcases hp : parseDomains ds with ⟨m, rest⟩
    rw [hp] at hrec
    rcases hd with rfl | rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, List.replicate_succ, List.cons_append]
      exact congrArg ([0, 1] :: ·) hrec
    · have hne : (([0, 2] : List (Fin 3)) == [0, 1]) = false := by decide
      simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, List.replicate_zero,
        List.nil_append, unparseTail, domOfBool, List.cons_append]
      exact congrArg ([0, 2] :: ·) hrec
    · have hne1 : (([1, 2] : List (Fin 3)) == [0, 1]) = false := by decide
      have hne2 : (([1, 2] : List (Fin 3)) == [0, 2]) = false := by decide
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, List.replicate_zero,
        List.nil_append, unparseTail, domOfBool, List.cons_append]
      exact congrArg ([1, 2] :: ·) hrec

private lemma dpFold_tail_eq_chainRun (fc0 : Bool) (m0 : Nat) (tail : List (Bool × Nat))
    (g : Bool → Nat → Nat) (f : Fin 3 → Nat → Nat)
    (hf0 : ∀ k, f (colOf fc0 false) k = g false k)
    (hf1 : ∀ k, f 2 k = g true k)
    (hf2 : ∀ k, f (colOf (!fc0) false) k = 0) :
    ∀ (c : Fin 3) (k : Nat),
      dpClosedFn ((List.replicate m0 [0, 1] ++ unparseTail tail).foldl dpStepFn f) c k =
      gapW (colOf (lastCap fc0 m0 tail).1 false) c (lastCap fc0 m0 tail).2 *
        ((buildEdges fc0 m0 tail).foldl chainStepFn g false k) +
      gapW 2 c (lastCap fc0 m0 tail).2 *
        ((buildEdges fc0 m0 tail).foldl chainStepFn g true k) := by
  induction tail generalizing fc0 m0 g f with
  | nil =>
    intro c k
    simp only [lastCap, buildEdges, unparseTail, List.append_nil, List.foldl_nil, dpStepFn_rg_rep]
    rw [dpClosedFn_foldRG]
    cases fc0 with
    | false =>
      simp only [colOf, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hf0 hf1 hf2 ⊢
      rw [hf0 k, hf2 k, hf1 k, Nat.mul_zero, Nat.add_zero]
    | true =>
      simp only [colOf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf0 hf1 hf2 ⊢
      rw [hf2 k, hf0 k, hf1 k, Nat.mul_zero, Nat.zero_add]
  | cons p rest ih =>
    rcases p with ⟨fc1, m1⟩
    intro c k
    simp only [lastCap, buildEdges, unparseTail, List.foldl_cons, List.foldl_append,
      dpStepFn_rg_rep]
    let f1 := dpStepFn (foldRG m0 f) (domOfBool fc1)
    let W0 := fun b1 b2 => gapW (colOf fc0 b1) (colOf fc1 b2) m0
    let g1 := chainStepFn g W0
    have hcap := dpStepFn_cap (foldRG m0 f) fc1
    have hrg : ∀ c' k', dpClosedFn (foldRG m0 f) c' k' =
        gapW (colOf fc0 false) c' m0 * g false k' + gapW 2 c' m0 * g true k' := by
      intro c' k'
      rw [dpClosedFn_foldRG]
      cases fc0 with
      | false =>
        simp only [colOf, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hf0 hf1 hf2 ⊢
        rw [hf0 k', hf2 k', hf1 k', Nat.mul_zero, Nat.add_zero]
      | true =>
        simp only [colOf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf0 hf1 hf2 ⊢
        rw [hf2 k', hf0 k', hf1 k', Nat.mul_zero, Nat.zero_add]
    have hrec := ih fc1 m1 g1 f1
      (fun k' => by dsimp only [f1, g1]; rw [congrFun hcap.1 k', hrg]; rfl)
      (fun k' => by
        dsimp only [f1, g1]
        rw [congrFun hcap.2.1 k']
        cases k' with
        | zero => rfl
        | succ j => dsimp only; rw [hrg]; rfl)
      (fun k' => congrFun hcap.2.2 k') c k
    simpa only [List.foldl_append, dpStepFn_rg_rep] using hrec

private lemma shift_hankel (h : Nat → Nat) (base : Nat)
    (hh : ∀ a b, 1 ≤ a → a ≤ b → h (a - 1) * h (b + 1) ≤ h a * h b) :
    ∀ a b, 1 ≤ a → a ≤ b →
      (if a - 1 < base then 0 else h (a - 1 - base)) *
      (if b + 1 < base then 0 else h (b + 1 - base)) ≤
      (if a < base then 0 else h (a - base)) *
      (if b < base then 0 else h (b - base)) := by
  intro a b ha hab
  by_cases ha_base : a - 1 < base
  · simp [ha_base]
  · have h1 : ¬ (a < base) := by omega
    have h2 : ¬ (b < base) := by omega
    have h3 : ¬ (b + 1 < base) := by omega
    simp only [ha_base, h1, h2, h3, ↓reduceIte]
    have hsub1 : a - 1 - base = (a - base) - 1 := by omega
    have hsub2 : b + 1 - base = (b - base) + 1 := by omega
    rw [hsub1, hsub2]
    exact hh (a - base) (b - base) (by omega) (by omega)

private lemma scale_hankel (c : Nat) (h : Nat → Nat)
    (hh : ∀ a b, 1 ≤ a → a ≤ b → h (a - 1) * h (b + 1) ≤ h a * h b) :
    ∀ a b, 1 ≤ a → a ≤ b → (c * h (a - 1)) * (c * h (b + 1)) ≤ (c * h a) * (c * h b) := by
  intro a b ha hab
  have h1 : (c * h (a - 1)) * (c * h (b + 1)) = (c * c) * (h (a - 1) * h (b + 1)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (h (a - 1)), ← Nat.mul_assoc]
  have h2 : (c * h a) * (c * h b) = (c * c) * (h a * h b) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (h a), ← Nat.mul_assoc]
  rw [h1, h2]
  exact Nat.mul_le_mul_left (c * c) (hh a b ha hab)

private lemma dpClosedFn_foldRG_init (d0 : List (Fin 3)) (pin c' : Fin 3) (m0 j : Nat) :
    dpClosedFn (foldRG m0 (dpInitFn d0 pin)) c' j =
    if j = (if pin.val = 2 then 1 else 0) then countColor d0 pin * gapW pin c' m0 else 0 := by
  rw [dpClosedFn_foldRG]
  rcases pin with ⟨pv, hpv⟩
  match pv, hpv with
  | 0, _ =>
    change gapW 0 c' m0 * dpInitFn d0 0 0 j + gapW 1 c' m0 * dpInitFn d0 0 1 j +
      gapW 2 c' m0 * dpInitFn d0 0 2 j =
      if j = 0 then countColor d0 0 * gapW 0 c' m0 else 0
    have h1 : dpInitFn d0 0 1 j = 0 := by simp [dpInitFn]
    have h2 : dpInitFn d0 0 2 j = 0 := by simp [dpInitFn]
    rw [h1, h2]
    simp only [Nat.mul_zero, Nat.add_zero, dpInitFn]
    by_cases hj : j = 0
    · subst hj; simp [Nat.mul_comm]
    · simp [hj]
  | 1, _ =>
    change gapW 0 c' m0 * dpInitFn d0 1 0 j + gapW 1 c' m0 * dpInitFn d0 1 1 j +
      gapW 2 c' m0 * dpInitFn d0 1 2 j =
      if j = 0 then countColor d0 1 * gapW 1 c' m0 else 0
    have h0 : dpInitFn d0 1 0 j = 0 := by simp [dpInitFn]
    have h2 : dpInitFn d0 1 2 j = 0 := by simp [dpInitFn]
    rw [h0, h2]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, dpInitFn]
    by_cases hj : j = 0
    · subst hj; simp [Nat.mul_comm]
    · simp [hj]
  | 2, _ =>
    change gapW 0 c' m0 * dpInitFn d0 2 0 j + gapW 1 c' m0 * dpInitFn d0 2 1 j +
      gapW 2 c' m0 * dpInitFn d0 2 2 j =
      if j = 1 then countColor d0 2 * gapW 2 c' m0 else 0
    have h0 : dpInitFn d0 2 0 j = 0 := by simp [dpInitFn]
    have h1 : dpInitFn d0 2 1 j = 0 := by simp [dpInitFn]
    rw [h0, h1]
    simp only [Nat.mul_zero, Nat.zero_add, dpInitFn]
    by_cases hj : j = 1
    · subst hj; simp [Nat.mul_comm]
    · simp [hj]

lemma dpClosedFn_hankel (domains : List (List (Fin 3))) (pin : Fin 3)
    (hvalid : ∀ d ∈ domains, isValidDomain d) :
    let h := dpClosedFn (dpRunFn domains pin) pin
    ∀ (a b : Nat), 1 ≤ a → a ≤ b → h (a - 1) * h (b + 1) ≤ h a * h b := by
  intro h a b ha hab
  cases domains with
  | nil =>
    have hz : ∀ k, dpClosedFn (dpRunFn [] pin) pin k = 0 := by
      intro k
      rcases pin with ⟨pv, hpv⟩
      match pv, hpv with
      | 0, _ | 1, _ | 2, _ => simp [dpRunFn, dpInitFn, dpClosedFn]
    simp only [h, hz, Nat.mul_zero, Nat.le_refl]
  | cons d0 ds =>
    have hds_valid : ∀ d ∈ ds, isValidDomain d := fun d hd => hvalid d (by simp [hd])
    have hparse := parseDomains_sound ds hds_valid
    rcases hp : parseDomains ds with ⟨m0, tail⟩
    rw [hp] at hparse
    let cnt0 := countColor d0 pin
    let base := if pin.val = 2 then 1 else 0
    cases tail with
    | nil =>

      have hds_eq : ds = List.replicate m0 [0, 1] := by simpa [unparseTail] using hparse
      have hsingle : ∀ k, h k = if k = base then cnt0 * gapW pin pin m0 else 0 := by
        intro k
        show dpClosedFn (ds.foldl dpStepFn (dpInitFn d0 pin)) pin k = _
        rw [hds_eq, dpStepFn_rg_rep, dpClosedFn_foldRG_init]
      rw [hsingle (a - 1), hsingle (b + 1), hsingle a, hsingle b]
      split_ifs <;> omega
    | cons p0 rest =>
      rcases p0 with ⟨fc0, m1⟩
      have hds_eq : ds = List.replicate m0 [0, 1] ++
          (domOfBool fc0 :: (List.replicate m1 [0, 1] ++ unparseTail rest)) := by
        simpa [unparseTail, List.append_assoc] using hparse
      let wL : Bool → Nat := fun x => gapW pin (colOf fc0 x) m0
      let edges := buildEdges fc0 m1 rest
      let lc := lastCap fc0 m1 rest
      let wR : Bool → Nat := fun x => gapW (colOf lc.1 x) pin lc.2
      have hmatch : ∀ k, h k = cnt0 * (if k < base then 0 else chainHist wL edges wR (k - base)) := by
        intro k
        show dpClosedFn (ds.foldl dpStepFn (dpInitFn d0 pin)) pin k = _
        rw [hds_eq, List.foldl_append, List.foldl_cons, dpStepFn_rg_rep]
        let fAfterCap := dpStepFn (foldRG m0 (dpInitFn d0 pin)) (domOfBool fc0)
        let gStart : Bool → Nat → Nat :=
          fun x j => cnt0 * (if j < base then 0 else chainInitFn wL x (j - base))
        have hcap := dpStepFn_cap (foldRG m0 (dpInitFn d0 pin)) fc0
        have hf0 : ∀ j, fAfterCap (colOf fc0 false) j = gStart false j := by
          intro j
          dsimp only [fAfterCap]
          rw [congrFun hcap.1 j, dpClosedFn_foldRG_init]
          change (if j = base then cnt0 * wL false else 0) =
            cnt0 * (if j < base then 0 else if j - base = 0 then wL false else 0)
          by_cases hj1 : j = base
          · subst hj1
            have hlt : ¬ (base < base) := by omega
            have hsub : base - base = 0 := by omega
            simp only [eq_self, hlt, hsub, ↓reduceIte]
          · by_cases hlt : j < base
            · simp only [hj1, hlt, ↓reduceIte, Nat.mul_zero]
            · have hsub : j - base ≠ 0 := by omega
              simp only [hj1, hlt, hsub, ↓reduceIte, Nat.mul_zero]
        have hf1 : ∀ j, fAfterCap 2 j = gStart true j := by
          intro j
          dsimp only [fAfterCap]
          rw [congrFun hcap.2.1 j]
          cases j with
          | zero =>
            simp [gStart, chainInitFn]
          | succ j' =>
            dsimp only
            rw [dpClosedFn_foldRG_init]
            change (if j' = base then cnt0 * wL true else 0) =
              cnt0 * (if j' + 1 < base then 0 else if j' + 1 - base = 1 then wL true else 0)
            by_cases hj1 : j' = base
            · subst hj1
              have hlt : ¬ (base + 1 < base) := by omega
              have hsub : base + 1 - base = 1 := by omega
              simp only [eq_self, hlt, hsub, ↓reduceIte]
            · by_cases hlt : j' + 1 < base
              · simp only [hj1, hlt, ↓reduceIte, Nat.mul_zero]
              · have hsub : j' + 1 - base ≠ 1 := by omega
                simp only [hj1, hlt, hsub, ↓reduceIte, Nat.mul_zero]
        have hf2 : ∀ j, fAfterCap (colOf (!fc0) false) j = 0 :=
          fun j => congrFun hcap.2.2 j
        have htail := dpFold_tail_eq_chainRun fc0 m1 rest gStart fAfterCap hf0 hf1 hf2 pin k
        rw [htail]

        have hscale_fold : ∀ (l : List (Bool → Bool → Nat)) (c : Nat) (g : Bool → Nat → Nat)
            (x : Bool) (j : Nat),
            l.foldl chainStepFn (fun x' j' => c * g x' j') x j = c * l.foldl chainStepFn g x j := by
          intro l c
          induction l with
          | nil => intro g x j; rfl
          | cons E l' ihl =>
            intro g x j
            simp only [List.foldl_cons]
            have hst : chainStepFn (fun x' j' => c * g x' j') E =
                fun x' j' => c * chainStepFn g E x' j' := by
              funext x' j'
              cases x' with
              | false =>
                simp only [chainStepFn, Nat.mul_add]
                rw [Nat.mul_left_comm (E false false), Nat.mul_left_comm (E true false)]
              | true =>
                cases j' with
                | zero => simp [chainStepFn]
                | succ r =>
                  simp only [chainStepFn, Nat.mul_add]
                  rw [Nat.mul_left_comm (E false true), Nat.mul_left_comm (E true true)]
            rw [hst, ihl]
        have hshift_base : ∀ (l : List (Bool → Bool → Nat)) (b0 : Nat) (g : Bool → Nat → Nat)
            (x : Bool) (j : Nat),
            l.foldl chainStepFn (fun x' j' => if j' < b0 then 0 else g x' (j' - b0)) x j =
            if j < b0 then 0 else l.foldl chainStepFn g x (j - b0) := by
          intro l b0
          induction l with
          | nil => intro g x j; rfl
          | cons E l' ihl =>
            intro g x j
            simp only [List.foldl_cons]
            have hst : chainStepFn (fun x' j' => if j' < b0 then 0 else g x' (j' - b0)) E =
                fun x' j' => if j' < b0 then 0 else chainStepFn g E x' (j' - b0) := by
              funext x' j'
              cases x' with
              | false =>
                by_cases hj : j' < b0
                · simp [chainStepFn, hj]
                · simp [chainStepFn, hj]
              | true =>
                cases j' with
                | zero =>
                  by_cases hj : 0 < b0 <;> simp [chainStepFn, hj]
                | succ r =>
                  by_cases h1 : r + 1 < b0
                  · have h2 : r < b0 := by omega
                    simp [chainStepFn, h1, h2]
                  · by_cases h2 : r < b0
                    · have h3 : r + 1 - b0 = 0 := by omega
                      simp [chainStepFn, h1, h2, h3]
                    · have h3 : r + 1 - b0 = (r - b0) + 1 := by omega
                      simp [chainStepFn, h1, h2, h3]
            rw [hst, ihl]
        change gapW (colOf lc.1 false) pin lc.2 * edges.foldl chainStepFn gStart false k +
          gapW 2 pin lc.2 * edges.foldl chainStepFn gStart true k = _
        rw [hscale_fold edges cnt0 _ false k, hscale_fold edges cnt0 _ true k,
          hshift_base edges base _ false k, hshift_base edges base _ true k]
        by_cases hkb : k < base
        · simp [hkb]
        · simp only [hkb, ↓reduceIte]
          have hch := chainRunFn_eq_allBools wL edges wR (k - base)
          unfold chainRunFn at hch
          have hwR0 : gapW (colOf lc.1 false) pin lc.2 = wR false := rfl
          have hwR1 : gapW 2 pin lc.2 = wR true := rfl
          rw [hwR0, hwR1, Nat.mul_left_comm (wR false), Nat.mul_left_comm (wR true),
            ← Nat.mul_add, hch]
      have hvalidE : ∀ W ∈ edges, ValidEdge W := buildEdges_valid fc0 m1 rest
      have hbase_hankel := shift_hankel (chainHist wL edges wR) base
        (chainHist_hankel wL edges hvalidE wR)
      have hsc_hankel := scale_hankel cnt0
        (fun k => if k < base then 0 else chainHist wL edges wR (k - base))
        hbase_hankel a b ha hab
      rw [hmatch (a - 1), hmatch (b + 1), hmatch a, hmatch b]
      exact hsc_hankel

theorem beadHist_hankel (domains : List (List (Fin 3))) (pin : Fin 3)
    (hvalid : ∀ d ∈ domains, d = [0, 1] ∨ d = [0, 2] ∨ d = [1, 2]) :
    let h := beadHist domains pin
    ∀ a b, 1 ≤ a → a ≤ b → b + 1 < h.length →
      h[a - 1]! * h[b + 1]! ≤ h[a]! * h[b]! := by
  intro h a b ha hab hb1
  have hlen : h.length = domains.length + 1 := by simp [h, beadHist]
  have ha1 : a - 1 < domains.length + 1 := by omega
  have ha0 : a < domains.length + 1 := by omega
  have hb0 : b < domains.length + 1 := by omega
  have hb2 : b + 1 < domains.length + 1 := by omega
  simp only [h]
  rw [beadHist_getElem!_eq_dpClosedFn domains pin (a - 1) ha1,
    beadHist_getElem!_eq_dpClosedFn domains pin (b + 1) hb2,
    beadHist_getElem!_eq_dpClosedFn domains pin a ha0,
    beadHist_getElem!_eq_dpClosedFn domains pin b hb0]
  exact dpClosedFn_hankel domains pin hvalid a b ha hab

theorem beadHist_log_concave (domains : List (List (Fin 3))) (pin : Fin 3)
    (hvalid : ∀ d ∈ domains, d = [0, 1] ∨ d = [0, 2] ∨ d = [1, 2]) :
    let h := beadHist domains pin
    ∀ k, 1 ≤ k → k + 1 < h.length → h[k - 1]! * h[k + 1]! ≤ h[k]! * h[k]! := by
  intro h k hk hk1
  exact beadHist_hankel domains pin hvalid k k hk (Nat.le_refl k) hk1

private lemma contiguous_from_hankel (h : List Nat)
    (hh : ∀ (a b : Nat), 1 ≤ a → a ≤ b → b + 1 < h.length → h[a - 1]! * h[b + 1]! ≤ h[a]! * h[b]!) :
    ∀ (i j k : Nat), i ≤ j → j ≤ k → h[i]! > 0 → h[k]! > 0 → h[j]! > 0 := by
  have haux : ∀ (d i j k : Nat), k - i = d → i ≤ j → j ≤ k → h[i]! > 0 → h[k]! > 0 → h[j]! > 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j k hd hij hjk hi hk
      by_cases hji : j = i
      · subst hji; exact hi
      by_cases hjk_eq : j = k
      · subst hjk_eq; exact hk
      have hklt : k < h.length := by
        by_contra hge
        have hzero : h[k]! = 0 := getElem!_neg h k (by omega)
        omega
      have hprod := hh (i + 1) (k - 1) (by omega) (by omega) (by omega)
      have h1 : i + 1 - 1 = i := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, h2] at hprod
      have hpos : 0 < h[i]! * h[k]! := Nat.mul_pos hi hk
      have hpos2 : 0 < h[i + 1]! * h[k - 1]! := Nat.lt_of_lt_of_le hpos hprod
      have hi1_pos : h[i + 1]! > 0 := by
        by_contra hz
        have : h[i + 1]! = 0 := by omega
        rw [this, Nat.zero_mul] at hpos2; omega
      have hk1_pos : h[k - 1]! > 0 := by
        by_contra hz
        have : h[k - 1]! = 0 := by omega
        rw [this, Nat.mul_zero] at hpos2; omega
      exact ih ((k - 1) - (i + 1)) (by omega) (i + 1) j (k - 1) rfl (by omega) (by omega)
        hi1_pos hk1_pos
  intro i j k hij hjk hi hk
  exact haux (k - i) i j k rfl hij hjk hi hk

theorem beadHist_contiguous_support (domains : List (List (Fin 3))) (pin : Fin 3)
    (hvalid : ∀ d ∈ domains, d = [0, 1] ∨ d = [0, 2] ∨ d = [1, 2]) :
    let h := beadHist domains pin
    ∀ (i j k : Nat), i ≤ j → j ≤ k → h[i]! > 0 → h[k]! > 0 → h[j]! > 0 :=
  contiguous_from_hankel (beadHist domains pin) (beadHist_hankel domains pin hvalid)

private lemma exists_argmax (h : List Nat) (hne : 0 < h.length) :
    ∃ peak, peak < h.length ∧ ∀ r < h.length, h[r]! ≤ h[peak]! := by
  have haux : ∀ m, 0 < m → m ≤ h.length → ∃ p < m, ∀ r < m, h[r]! ≤ h[p]! := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hm
      cases m with
      | zero =>
        refine ⟨0, by omega, ?_⟩
        intro r hr
        have : r = 0 := by omega
        subst this; exact Nat.le_refl _
      | succ m' =>
        rcases ih (by omega) (by omega) with ⟨p, hp, hmax⟩
        by_cases hcmp : h[p]! ≤ h[m' + 1]!
        · refine ⟨m' + 1, by omega, ?_⟩
          intro r hr
          by_cases hrm : r < m' + 1
          · exact Nat.le_trans (hmax r hrm) hcmp
          · have : r = m' + 1 := by omega
            subst this; exact Nat.le_refl _
        · refine ⟨p, by omega, ?_⟩
          intro r hr
          by_cases hrm : r < m' + 1
          · exact hmax r hrm
          · have : r = m' + 1 := by omega
            subst this; omega
  exact haux h.length hne (Nat.le_refl _)

private lemma exists_drop (h : List Nat) (a b : Nat) (hab : a < b) (hgt : h[b]! < h[a]!) :
    ∃ p, a ≤ p ∧ p < b ∧ h[p + 1]! < h[p]! := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h1 : h[b + 1]! < h[b]!
    · exact ⟨b, by omega, by omega, h1⟩
    · by_cases hab' : a < b
      · rcases ih hab' (by omega) with ⟨p, hp1, hp2, hp3⟩
        exact ⟨p, hp1, by omega, hp3⟩
      · have : a = b := by omega
        subst this; omega

private lemma exists_rise (h : List Nat) (a b : Nat) (hab : a < b) (hlt : h[a]! < h[b]!) :
    ∃ q, a ≤ q ∧ q < b ∧ h[q]! < h[q + 1]! := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h1 : h[b]! < h[b + 1]!
    · exact ⟨b, by omega, by omega, h1⟩
    · by_cases hab' : a < b
      · rcases ih hab' (by omega) with ⟨q, hq1, hq2, hq3⟩
        exact ⟨q, hq1, by omega, hq3⟩
      · have : a = b := by omega
        subst this; omega

private lemma unimodal_from_hankel (h : List Nat) (hne : 0 < h.length)
    (hh : ∀ a b, 1 ≤ a → a ≤ b → b + 1 < h.length → h[a - 1]! * h[b + 1]! ≤ h[a]! * h[b]!) :
    ∃ peak, peak < h.length ∧
      (∀ i j, i ≤ j → j ≤ peak → h[i]! ≤ h[j]!) ∧
      (∀ i j, peak ≤ i → i ≤ j → j < h.length → h[j]! ≤ h[i]!) := by
  rcases exists_argmax h hne with ⟨peak, hpeak, hmax⟩
  refine ⟨peak, hpeak, ?_, ?_⟩
  · intro i j hij hjp
    by_contra hgt
    have hlt : h[j]! < h[i]! := by omega
    have hij_lt : i < j := by
      by_contra hge
      have : i = j := by omega
      subst this; omega
    have hj_lt_peak : j < peak := by
      by_contra hge
      have : j = peak := by omega
      subst this
      have := hmax i (by omega)
      omega
    have hjp_lt : h[j]! < h[peak]! := Nat.lt_of_lt_of_le hlt (hmax i (by omega))
    rcases exists_drop h i j hij_lt hlt with ⟨p, _, hp2, hdrop⟩
    rcases exists_rise h j peak hj_lt_peak hjp_lt with ⟨q, hq1, hq2, hrise⟩
    have hhk := hh (p + 1) q (by omega) (by omega) (by omega)
    have hsub : p + 1 - 1 = p := by omega
    rw [hsub] at hhk
    have hmul_lt : h[p + 1]! * h[q]! < h[p]! * h[q + 1]! := by
      have h1 : h[p + 1]! + 1 ≤ h[p]! := hdrop
      have h2 : h[q]! + 1 ≤ h[q + 1]! := hrise
      have h3 : (h[p + 1]! + 1) * (h[q]! + 1) ≤ h[p]! * h[q + 1]! := Nat.mul_le_mul h1 h2
      have h4 : (h[p + 1]! + 1) * (h[q]! + 1) =
          h[p + 1]! * h[q]! + h[p + 1]! + h[q]! + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
    omega
  · intro i j hpi hij hjlen
    by_contra hlt
    have hgt : h[i]! < h[j]! := by omega
    have hij_lt : i < j := by
      by_contra hge
      have : i = j := by omega
      subst this; omega
    have hp_lt_i : peak < i := by
      by_contra hge
      have : i = peak := by omega
      subst this
      have := hmax j hjlen
      omega
    have hip_lt : h[i]! < h[peak]! := Nat.lt_of_lt_of_le hgt (hmax j hjlen)
    rcases exists_drop h peak i hp_lt_i hip_lt with ⟨p, _, hp2, hdrop⟩
    rcases exists_rise h i j hij_lt hgt with ⟨q, hq1, hq2, hrise⟩
    have hhk := hh (p + 1) q (by omega) (by omega) (by omega)
    have hsub : p + 1 - 1 = p := by omega
    rw [hsub] at hhk
    have hmul_lt : h[p + 1]! * h[q]! < h[p]! * h[q + 1]! := by
      have h1 : h[p + 1]! + 1 ≤ h[p]! := hdrop
      have h2 : h[q]! + 1 ≤ h[q + 1]! := hrise
      have h3 : (h[p + 1]! + 1) * (h[q]! + 1) ≤ h[p]! * h[q + 1]! := Nat.mul_le_mul h1 h2
      have h4 : (h[p + 1]! + 1) * (h[q]! + 1) =
          h[p + 1]! * h[q]! + h[p + 1]! + h[q]! + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
    omega

theorem beadHist_unimodal (domains : List (List (Fin 3))) (pin : Fin 3)
    (hvalid : ∀ d ∈ domains, d = [0, 1] ∨ d = [0, 2] ∨ d = [1, 2]) :
    let h := beadHist domains pin
    ∃ peak, peak < h.length ∧
      (∀ i j, i ≤ j → j ≤ peak → h[i]! ≤ h[j]!) ∧
      (∀ i j, peak ≤ i → i ≤ j → j < h.length → h[j]! ≤ h[i]!) := by
  apply unimodal_from_hankel (beadHist domains pin)
  · simp [beadHist]
  · exact beadHist_hankel domains pin hvalid

end PEqualNP.Outside.L_lib_28731_aux

theorem PEqualNP.Outside.L_lib_28731 :
  ∀ (domains : List (List (Fin 3))) (pin : Fin 3),
    (∀ dom ∈ domains, dom = ([0,1] : List (Fin 3)) ∨ dom = ([0,2] : List (Fin 3)) ∨ dom = ([1,2] : List (Fin 3))) →
    (let starts := (domains.headD []).filter (fun c => c == pin); let init : List (Fin 3 × Nat) := starts.map (fun c => (c, if c.val = 2 then 1 else 0)); let ends := (domains.drop 1).foldl (fun (states : List (Fin 3 × Nat)) dom => states.flatMap (fun s => (dom.filter (fun c => c != s.1)).map (fun c => (c, s.2 + (if c.val = 2 then 1 else 0))))) init; let closed := ends.filter (fun s => s.1 != pin); let h : Nat → Nat := fun k => (closed.filter (fun s => s.2 == k)).length;
      (∀ k : Nat, k + 2 ≤ domains.length → h k * h (k + 2) ≤ h (k + 1) ^ 2) ∧
      (∀ i k j : Nat, i < k → k < j → j ≤ domains.length → h i ≠ 0 → h j ≠ 0 → h k ≠ 0)) := by
  intro domains pin hvalid
  dsimp only
  let starts := (domains.headD []).filter (fun c => c == pin)
  let init : List (Fin 3 × Nat) := starts.map (fun c => (c, if c.val = 2 then 1 else 0))
  let ends := (domains.drop 1).foldl (fun (states : List (Fin 3 × Nat)) dom =>
    states.flatMap (fun s =>
      (dom.filter (fun c => c != s.1)).map (fun c => (c, s.2 + (if c.val = 2 then 1 else 0))))) init
  let closed := ends.filter (fun s => s.1 != pin)
  let h : Nat → Nat := fun k => (closed.filter (fun s => s.2 == k)).length
  have hget : ∀ r, r ≤ domains.length →
      (PEqualNP.Outside.L_lib_28731_aux.beadHist domains pin)[r]! = h r := by
    intro r hr
    have hlen : r < (PEqualNP.Outside.L_lib_28731_aux.beadHist domains pin).length := by
      simp [PEqualNP.Outside.L_lib_28731_aux.beadHist]; omega
    rw [getElem!_pos _ r hlen]
    simp only [PEqualNP.Outside.L_lib_28731_aux.beadHist, List.getElem_map, List.getElem_range]
    rfl
  refine ⟨?_, ?_⟩
  · intro k hk
    have hlc := PEqualNP.Outside.L_lib_28731_aux.beadHist_log_concave domains pin hvalid
      (k + 1) (by omega) (by simp [PEqualNP.Outside.L_lib_28731_aux.beadHist]; omega)
    have hsub : k + 1 - 1 = k := by omega
    have hadd : k + 1 + 1 = k + 2 := by omega
    rw [hsub, hadd, hget k (by omega), hget (k + 2) (by omega), hget (k + 1) (by omega)] at hlc
    rw [Nat.pow_two]
    exact hlc
  · intro i k j hik hkj hj hi hj0
    have hcs := PEqualNP.Outside.L_lib_28731_aux.beadHist_contiguous_support domains pin hvalid
      i k j (by omega) (by omega)
    rw [hget i (by omega), hget j (by omega), hget k (by omega)] at hcs
    have hkpos := hcs (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj0)
    exact Nat.ne_of_gt hkpos
