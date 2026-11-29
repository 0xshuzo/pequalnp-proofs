import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18187.Prices
namespace MonoRun
def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

end MonoRun
namespace MonoBar
open MonoRun

abbrev NatRun (y : Nat) := Run id (· &&& ·) (· ||| ·) y
def lo (k : Nat) := 2^k-1
def goal (k : Nat) := lo k <<< k
def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem bits_le {y t ws} (run : NatRun y t ws) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction run using Run.fold with
  | done => exact hw _ (by simp)
  | perm p _ ih => exact ih (fun a ha => hw a (p.mem_iff.mp ha))
  | @one s a r neg save _ ih =>
    apply ih
    intro w h
    have mem : w = a ∨ w ∈ r := by cases neg <;> cases save <;> simp_all [kept]
    exact hw w (List.mem_cons.mpr mem)
  | @two s a b r c ka kb _ ih =>
    apply ih
    intro w h
    rcases List.mem_cons.mp h with eq | tail
    · subst w
      have aa := hw a List.mem_cons_self
      have bb := hw b (List.mem_cons_of_mem _ List.mem_cons_self)
      cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.testBit_or,Nat.testBit_and] <;>
        first | exact Bool.or_le_or aa bb | exact Bool.and_le_and aa bb | grind
    · apply hw
      cases ka <;> cases kb <;> simp_all [kept] <;> tauto

theorem required_up {k s ws} (h : NatRun (goal k) s ws) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def nextAux (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && (f 0 (a::ra) || (slack ≥ 2 && f 0 (a::a::ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f 0 (w :: r) || (slack ≥ 1 && (f 0 (w :: a :: r) || f 0 (w :: b :: r))) ||
            (slack ≥ 2 && f 0 (w :: a :: b :: r)))
def next (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool := nextAux slack ws (fun _ => f)
theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (goal k) s ((if neg then id a else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (goal k) s ys → f t ys = true) :
    nextAux (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩

  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  simp only [id_eq,ite_self] at ht
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (goal k) s ys → f t ys = true) :
    nextAux (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (goal k) s ys → f t ys = true) :
    nextAux (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (goal k) s ys → f t ys = true) →
      nextAux (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def fit (p : Nat) : Nat → List Nat → Bool
  | 0, ws => ws == [goal p]
  | k+1, ws => decide (ws.length ≤ k+2) && (covUp p ws &&& lo p == lo p) &&
      nextAux (k+2-ws.length) ws (fun _ child => fit p k child)
theorem fit_true {p k ws} (h : NatRun (goal p) k ws) : fit p k ws=true := by
  induction k generalizing ws with
  | zero => simp [fit,zero_done h rfl]
  | succ k ih =>
    have l := MonoRun.run_len h
    simp only [fit,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨by omega,by simp [required_up h]⟩,
      next_complete h k rfl ws (List.Perm.refl _) _ (fun _ _ child => ih child)⟩
end MonoBar
def lowerTest (np cap : Nat) (ws : List Nat) :=
  ws.sublists.all fun s => (List.range cap).all fun k => !MonoBar.fit np k s
theorem not_run {np cap ws ds k} (h : lowerTest np cap ws=true) (hs : ds∈ws.sublists)
    (hk : k<cap) : ¬MonoBar.NatRun (MonoBar.goal np) k ds := by
  intro r
  have z := List.all_eq_true.mp (List.all_eq_true.mp h ds hs) k (List.mem_range.mpr hk)
  simp [MonoBar.fit_true r] at z
def xs0 : List Nat := [2094226,14709321,232301,1837933,14683574]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape0 : lowerTest 12 5 xs0=true := by decide +kernel
def xs1 : List Nat := [1099486732552,34085906060453,1090748823997539,1065176784631,34084888603482,1090715565061020]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape1 : lowerTest 25 7 xs1=true := by decide +kernel
def xs2 : List Nat := [(16777215 <<< 48 ||| 141289400074368),(4278190335 <<< 48 ||| 93824992236885),(1095216725760 <<< 48 ||| 56294995342131),(280375481794560 <<< 48 ||| 16557351571215),(4278190080 <<< 48 ||| 187649984473770),(1095216660480 <<< 48 ||| 225179981368524),(280375465082880 <<< 48 ||| 264917625139440)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape2 : lowerTest 48 8 xs2=true := by decide +kernel
def xs3 : List Nat := [(4095 <<< 48 ||| 278473135441172),(258048 <<< 48 ||| 279450479110306),(16515135 <<< 48 ||| 2303738648673),(4032 <<< 48 ||| 3001841269483),(1057222656 <<< 48 ||| 907533407053),(67662249984 <<< 48 ||| 977343669134),(68702699520 <<< 48 ||| 3350892579888)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape3 : lowerTest 42 9 xs3=true := by decide +kernel
def xs4 : List Nat := [4294268245,64440797320,252357290,4027230890,1095216870195,1030792989900]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape4 : lowerTest 20 6 xs4=true := by decide +kernel
def xs5 : List Nat := [32402,233033,29037,229814]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape5 : lowerTest 9 4 xs5=true := by decide +kernel
def xs6 : List Nat := [259218,1864265,232301,1838518,14680064]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape6 : lowerTest 12 5 xs6=true := by decide +kernel
def xs7 : List Nat := [2073746,14914121,1858413,14708150,117440512,939524096]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape7 : lowerTest 15 6 xs7=true := by decide +kernel
def xs8 : List Nat := [16746632,252663125,4042273587,251701930,4026584268]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape8 : lowerTest 16 5 xs8=true := by decide +kernel
def xs9 : List Nat := [267946120,4042610005,64676377395,4027230890,64425348300,1030792151040]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape9 : lowerTest 20 6 xs9=true := by decide +kernel
def xs10 : List Nat := [4287137928,64681760085,1034822038323,64435694250,1030805572812,16492674416640,263882790666240]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape10 : lowerTest 24 7 xs10=true := by decide +kernel
def xs11 : List Nat := [34337007946,1066213724820,34118151869605,1091780689890403,34084888603482,1090715565061020]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape11 : lowerTest 25 7 xs11=true := by decide +kernel
def xs12 : List Nat := [1098853527948,34118769920594,1091781275469361,34936982145766565,(3971 <<< 48 ||| 246290812442822),(4092 <<< 48 ||| 831283992)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem shape12 : lowerTest 30 8 xs12=true := by decide +kernel
end PEqualNP.Outside.L_meta_18187.Prices
