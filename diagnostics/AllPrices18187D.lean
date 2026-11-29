import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_18187
namespace Paid17719

inductive Reach {α : Type} (op : Bool → α → α → α) (goal : α) : Nat → Set α → Prop
  | out {k S} (h : goal ∈ S) : Reach op goal k S
  | gate {k S a b} (d : Bool) (ha : a ∈ S) (hb : b ∈ S)
      (h : Reach op goal k (insert (op d a b) S)) : Reach op goal (k+1) S

end Paid17719
end PEqualNP.Outside.L_meta_18187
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
def wd (ds : List Nat) : Nat := ds.foldl (fun x y => (x <<< 60) ||| y) 0
private def columnChunk0 : List (Nat × Nat) := [((wd [13107,230584300921369395,230584300921369395,230584300921369395,230584300921369395]),9),((wd [3855,67818912035696880,1085102592571150095,67818912035696880,1085102592571150095]),9),((wd [255,4486075893411855,1081144290312257280,1148435428713435120,71777214294589695]),9),((wd [1152903912689233920,72056494543077120,4503530908942320,281470681808895]),9),((wd [17592186040320,1099511627520,68719476720,4294967295]),9),((wd [255,1152921504606846975,1152921504606846975]),9),((wd [21845,384307168202282325,384307168202282325,384307168202282325,384307168202282325]),8),((wd [230580782537846784,14411298908615424,900706181788464,56294136361779]),8),((wd [1034834472960,64677154560,4042322160,252645135]),8),((wd [4095,1152921504606846720,15,1152921504606846975]),8),((wd [1148435428713435120,71777214294589695]),8),((wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),7),((wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),7),((wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),7),((wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),7),((wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),7),((wd [65535,1152921504606846975,1152921504606846720,0,0]),7),((wd [384301304229744640,24018831514359040,1501176969647440,93823560602965]),7),((wd [67817877217013760,4238617326063360,264913582878960,16557098929935]),7),((wd [4486007442370560,280375465148160,17523466571760,1095216660735]),7),((wd [5864062013440,366503875840,22906492240,1431655765]),7),((wd [3518437208064,219902325504,13743895344,858993459]),7),((wd [68452085760,4278255360,267390960,16711935]),7),((wd [819,230584300921369344,3,230584300921369395]),7)]
private def columnChunk1 : List (Nat × Nat) := [((wd [240,1085102592571150080,0,1085102592571150095]),7),((wd [15,1081144290312257280,0,71777214294589695]),7),((wd [85,384307168202282325,384307168202282325]),7),((wd [51,230584300921369395,230584300921369395]),7),((wd [15,67818912035696880,1085102592571150095]),7),((wd [21845,5863972537685,360288336687923285,382805991232634885,384213344641679360]),6),((wd [21845,384301304140268885,384306801698406485,384307145295790085,384307166770626560]),6),((wd [21845,384307168202282325,384307168202282240,0,0]),6),((wd [12336,217020518514230019,13563782407139376,217020518514230019,13563782407139376]),6),((wd [13056,229687085742687024,14355442858917939,897215178682371,216228858062451456]),6),((wd [13107,3518383522611,216173002012753971,229683594739580931,230528006785007616]),6),((wd [3084,54255129628557504,868082074056920076,54255129628557504,868082074056920076]),6),((wd [3840,67555025218437360,4222189076152335,263886817259520,1080880403494997760]),6),((wd [3855,67817877201223920,1085102527893995535,67818907993374720,1085102592318504960]),6),((wd [771,13563782407139376,217020518514230019,13563782407139376,217020518514230019]),6),((wd [204,3588860714729484,864915432249805824,918748342970748096,57421771435671756]),6),((wd [240,4222189076152335,263886817259520,1080880403494997760,67555025218437360]),6),((wd [255,4486075893411855,1081144290312257280,0,0]),6),((wd [51,897215178682371,216228858062451456,229687085742687024,14355442858917939]),6),((wd [15,263886817259520,1080880403494997760,67555025218437360,4222189076152335]),6),((wd [922323130151387136,57645195634461696,3602824727153856,225176545447116]),6),((wd [1152903912420802560,72056494526300160,4503530907893760,281470681743360]),6),((wd [1152903912689233920,72056494543077120,0,0]),6),((wd [16557351567360,1034834472960,64677154560,4042322160]),6)]
private def columnChunk2 : List (Nat × Nat) := [((wd [17591917608960,1099494850560,68718428160,4294901760]),6),((wd [17592186040320,1099511627520,0,0]),6),((wd [268431360,16776960,1048560,65535]),6),((wd [3276,922337203685477376,12,922337203685477580]),6),((wd [3855,67818912035696640,15,67818912035696880]),6),((wd [4080,71777214294589440,15,1081144290312257280]),6),((wd [255,4486075893411855,1081144290312257280]),6),((wd [255,1148417973697904655,1152640033925038080]),6),((wd [255,1152921435887370255,1152921500311879680]),6),((wd [4503530908942320,281470681808895]),6),((wd [68719476720,4294967295]),6),((wd [4369,76861433640456465,76861433640456465,76861433640456465,76861433640456465]),5),((wd [4369,1172794507537,72057667337584657,76561198246526977,76842668928335872]),5),((wd [1285,22605959067074640,361700842631331845,22606302664458240,361700864106168320]),5),((wd [85,1495358631137285,360381430104085760,0,0]),5),((wd [384301304140267520,24018831508766720,1501176969297920,93823560581120]),5),((wd [384301304229744640,24018831514359040,0,0]),5),((wd [76860260845948928,4803766302871808,300235393929488,18764712120593]),5),((wd [54254301773611008,3390893860850688,211930866303168,13245679143948]),5),((wd [67817877201223680,4238617325076480,264913582817280,16557098926080]),5),((wd [13563575443402752,847723465212672,52982716575792,3311419785987]),5),((wd [3588805953896448,224300372118528,14018773257408,876173328588]),5),((wd [4486007442370560,280375465148160,0,0]),5),((wd [5863972536320,366498283520,22906142720,1431633920]),5)]
private def columnChunk3 : List (Nat × Nat) := [((wd [5864062013440,366503875840,0,0]),5),((wd [3311470313472,206966894592,12935430912,808464432]),5),((wd [3518383521792,219898970112,13743685632,858980352]),5),((wd [344944824320,21559051520,1347440720,84215045]),5),((wd [206966894592,12935430912,808464432,50529027]),5),((wd [64425492480,4026593280,251662080,15728880]),5),((wd [68452085760,4278255360,0,0]),5),((wd [89477120,5592320,349520,21845]),5),((wd [15790080,986880,61680,3855]),5),((wd [771,13563782407139328,3,13563782407139376]),5),((wd [816,14355442858917888,3,216228858062451456]),5),((wd [192,868082074056920064,0,868082074056920076]),5),((wd [240,4222189076152320,0,1080880403494997760]),5),((wd [48,217020518514230016,0,217020518514230019]),5),((wd [12,864915432249805824,0,57421771435671756]),5),((wd [15,263886817259520,0,67555025218437360]),5),((wd [3,216228858062451456,0,14355442858917939]),5),((wd [1080880403494997760,0,4222189076152335]),5),((wd [72056494543077120,0,281470681808895]),5),((wd [57645195634461696,0,225176545447116]),5),((wd [1034834472960,0,4042322160]),5),((wd [85,382805991232634885,384213344641679360]),5),((wd [85,384307145295790085,384307166770626560]),5),((wd [51,897215178682371,216228858062451456]),5)]
private def columnChunk4 : List (Nat × Nat) := [((wd [51,229683594739580931,230528006785007616]),5),((wd [15,263886817259520,1080880403494997760]),5),((wd [15,67818907993374720,1085102592318504960]),5),((wd [1501176969647440,93823560602965]),5),((wd [15,1081144290312257280]),5),((wd [22605959072337920,1412872442021120,88304527626320,5519032976645]),4),((wd [22605959067074560,1412872441692160,88304527605760,5519032975360]),4),((wd [1495335814123520,93458488382720,0,0]),4),((wd [1172812402688,73300775168,4581298448,286331153]),4),((wd [1172794507264,73299656704,4581228544,286326784]),4),((wd [3158016,197376,12336,771]),4),((wd [3390893860850688,0,13245679143948]),4),((wd [224300372118528,0,876173328588]),4),((wd [206966894592,0,808464432]),4),((wd [17,76861433640456465,76861433640456465]),4),((wd [17,76561198246526977,76842668928335872]),4),((wd [5,22606302664458240,361700864106168320]),4),((wd [1080880403494997760]),4)]
def column (i : Nat) : (Nat × Nat) := (if i < 48 then (if i < 24 then columnChunk0 else columnChunk1) else (if i < 72 then columnChunk2 else (if i < 96 then columnChunk3 else columnChunk4))).getD (i%24) (0,0)
def raws : List Nat := [(wd [43690,768614336404564650,768614336404564650,768614336404564650,768614336404564650]),(wd [52428,922337203685477580,922337203685477580,922337203685477580,922337203685477580]),(wd [61680,1085102592571150095,67818912035696880,1085102592571150095,67818912035696880]),(wd [65280,1148435428713435120,71777214294589695,4486075893411855,1081144290312257280]),(wd [65535,17591917613055,1080865010063769855,1148417973697904655,1152640033925038080]),(wd [65535,1152903912420806655,1152920405095219455,1152921435887370255,1152921500311879680]),(wd [65535,1152921504606842880,255,1152921504606846960,0]),(wd [65535,1152921504606846975,1152921504606846720,0,0])]
def goal : Nat := (wd [65534,1152903912152363007,1080858412725545727,1148417836258951119,1080576916272840704])
def full : Nat := (wd [65535,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975])
def pack (b : Nat → Bool) : List (Nat) → Nat
  | [] => 0
  | i :: is => Nat.bit (b i) (pack b is)

theorem packbit (b : Nat → Bool) : ∀ (l : List (Nat)) (j : Nat),
    (pack b l).testBit j = (l.map b).getD j false
  | [], j => by simp [pack]
  | i::is, 0 => by simp [pack]
  | i::is, j+1 => by simp [pack,Nat.testBit_bit_succ,packbit b is j]

theorem packop (d : Bool) (a b : Nat → Bool) (l : List (Nat)) :
    pack (fun i => if d then a i && b i else a i || b i) l =
      if d then pack a l &&& pack b l else pack a l ||| pack b l := by
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and,Nat.testBit_or,packbit]
    by_cases h : j<l.length
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega),List.getD_eq_default _ _ (by simp; omega)]
      rfl


def conj (d : Bool) (a b : Nat) := if d then a &&& b else a ||| b
def obs (rs : List Nat) (v : Nat) := pack (fun i => v.testBit i) rs
def top (rs : List Nat) := pack (fun _ => true) rs
theorem obs_gate (rs : List Nat) (d : Bool) (a b : Nat) :
    obs rs (conj d a b)=conj d (obs rs a) (obs rs b) := by
  cases d
  · simpa only [conj,obs,Bool.false_eq_true,if_false,Nat.testBit_or] using
      packop false (fun i => a.testBit i) (fun i => b.testBit i) rs
  · simpa only [conj,obs,if_true,Nat.testBit_and] using
      packop true (fun i => a.testBit i) (fun i => b.testBit i) rs
theorem top_rules (rs : List Nat) (a : Nat) :
    obs rs a &&& top rs = obs rs a ∧ obs rs a ||| top rs = top rs := by
  constructor
  · simpa only [obs,top,if_true,Bool.and_true] using
      (packop true (fun i => a.testBit i) (fun _ => true) rs).symm
  · simpa only [obs,top,Bool.false_eq_true,if_false,Bool.or_true] using
      (packop false (fun i => a.testBit i) (fun _ => true) rs).symm
structure Chart where
  pairs : Nat
  price : Nat
  inputs : List Nat
  samples : List Nat
deriving Inhabited
def xs0 : List Nat := [2094226,14709321,232301,1837933,14683574]
def xs1 : List Nat := [1099486732552,34085906060453,1090748823997539,1065176784631,34084888603482,1090715565061020]
def xs2 : List Nat := [(16777215 <<< 48 ||| 141289400074368),(4278190335 <<< 48 ||| 93824992236885),(1095216725760 <<< 48 ||| 56294995342131),(280375481794560 <<< 48 ||| 16557351571215),(4278190080 <<< 48 ||| 187649984473770),(1095216660480 <<< 48 ||| 225179981368524),(280375465082880 <<< 48 ||| 264917625139440)]
def xs3 : List Nat := [(4095 <<< 48 ||| 278473135441172),(258048 <<< 48 ||| 279450479110306),(16515135 <<< 48 ||| 2303738648673),(4032 <<< 48 ||| 3001841269483),(1057222656 <<< 48 ||| 907533407053),(67662249984 <<< 48 ||| 977343669134),(68702699520 <<< 48 ||| 3350892579888)]
def xs4 : List Nat := [4294268245,64440797320,252357290,4027230890,1095216870195,1030792989900]
def xs5 : List Nat := [32402,233033,29037,229814]
def xs6 : List Nat := [259218,1864265,232301,1838518,14680064]
def xs7 : List Nat := [2073746,14914121,1858413,14708150,117440512,939524096]
def xs8 : List Nat := [16746632,252663125,4042273587,251701930,4026584268]
def xs9 : List Nat := [267946120,4042610005,64676377395,4027230890,64425348300,1030792151040]
def xs10 : List Nat := [4287137928,64681760085,1034822038323,64435694250,1030805572812,16492674416640,263882790666240]
def xs11 : List Nat := [34337007946,1066213724820,34118151869605,1091780689890403,34084888603482,1090715565061020]
def xs12 : List Nat := [1098853527948,34118769920594,1091781275469361,34936982145766565,(3971 <<< 48 ||| 246290812442822),(4092 <<< 48 ||| 831283992)]
def chart : Nat → Chart
  | 0 => ⟨12,5,xs0,[14,17,28,14,17,28,14,17,28,14,17,28,3,3,3,5,5,5,9,9,9,18,18,18]⟩
  | 1 => ⟨25,7,xs1,[14,28,42,49,56,14,28,42,49,56,14,28,42,49,56,14,28,42,49,56,14,28,42,49,56,3,3,3,3,3,5,5,5,5,5,9,9,9,9,9,18,18,18,18,18,36,36,36,36,36]⟩
  | 2 => ⟨48,8,xs2,[14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,14,28,42,56,70,84,98,113,3,3,3,3,3,3,3,3,5,5,5,5,5,5,5,5,9,9,9,9,9,9,9,9,18,18,18,18,18,18,18,18,36,36,36,36,36,36,36,36,72,72,72,72,72,72,72,72]⟩
  | 3 => ⟨42,9,xs3,[28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,28,42,49,56,65,78,3,3,3,3,3,3,5,5,5,5,5,5,9,9,9,9,9,9,18,18,18,18,18,18,36,36,36,36,36,36,80,80,80,80,80,80,96,96,96,96,96,96]⟩
  | 4 => ⟨20,6,xs4,[17,28,33,46,17,28,33,46,17,28,33,46,17,28,33,46,17,28,33,46,3,3,3,3,5,5,5,5,9,9,9,9,18,18,18,18,48,48,48,48]⟩
  | 5 => ⟨9,4,xs5,[6,9,12,6,9,12,6,9,12,3,3,3,5,5,5,10,10,10]⟩
  | 6 => ⟨12,5,xs6,[6,9,12,6,9,12,6,9,12,6,9,12,3,3,3,5,5,5,10,10,10,16,16,16]⟩
  | 7 => ⟨15,6,xs7,[6,9,12,6,9,12,6,9,12,6,9,12,6,9,12,3,3,3,5,5,5,10,10,10,16,16,16,32,32,32]⟩
  | 8 => ⟨16,5,xs8,[6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,3,3,3,3,5,5,5,5,10,10,10,10,20,20,20,20]⟩
  | 9 => ⟨20,6,xs9,[6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,3,3,3,3,5,5,5,5,10,10,10,10,20,20,20,20,32,32,32,32]⟩
  | 10 => ⟨24,7,xs10,[6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,6,12,18,25,3,3,3,3,5,5,5,5,10,10,10,10,20,20,20,20,32,32,32,32,64,64,64,64]⟩
  | 11 => ⟨25,7,xs11,[12,25,38,49,50,12,25,38,49,50,12,25,38,49,50,12,25,38,49,50,12,25,38,49,50,3,3,3,3,3,5,5,5,5,5,10,10,10,10,10,20,20,20,20,20,40,40,40,40,40]⟩
  | 12 => ⟨30,8,xs12,[12,18,25,33,38,12,18,25,33,38,12,18,25,33,38,12,18,25,33,38,12,18,25,33,38,12,18,25,33,38,3,3,3,3,3,5,5,5,5,5,10,10,10,10,10,20,20,20,20,20,40,40,40,40,40,48,48,48,48,48]⟩
  | _ => default
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape0 : lowerTest 12 5 xs0=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape1 : lowerTest 25 7 xs1=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape2 : lowerTest 48 8 xs2=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape3 : lowerTest 42 9 xs3=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape4 : lowerTest 20 6 xs4=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape5 : lowerTest 9 4 xs5=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape6 : lowerTest 12 5 xs6=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape7 : lowerTest 15 6 xs7=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape8 : lowerTest 16 5 xs8=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape9 : lowerTest 20 6 xs9=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape10 : lowerTest 24 7 xs10=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape11 : lowerTest 25 7 xs11=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shape12 : lowerTest 30 8 xs12=true := by decide +kernel
def metadata : Nat → Nat × Nat × List Nat
  | 0 => (3,0,[1,32,128,16,4,8,64])
  | 1 => (3,0,[1,16,128,32,2,8,64])
  | 2 => (3,0,[1,16,32,128,2,4,64])
  | 3 => (3,0,[64,4,8,2,32,128,1])
  | 4 => (3,0,[64,2,8,4,16,128,1])
  | 5 => (3,0,[64,2,4,8,16,32,1])
  | 6 => (2,0,[64,2,4,8,16,32,128])
  | 7 => (12,0,[1,32,128,4,8,64])
  | 8 => (12,0,[1,16,128,2,8,64])
  | 9 => (2,0,[1,16,32,128,2,4,8])
  | 10 => (12,0,[1,16,32,2,4,64])
  | 11 => (10,2,[1,32,128,4,8,16,64])
  | 12 => (10,4,[1,16,128,2,8,32,64])
  | 13 => (10,8,[1,16,32,2,4,64,128])
  | 14 => (10,16,[64,4,8,32,128,1,2])
  | 15 => (10,32,[64,2,8,16,128,1,4])
  | 16 => (10,128,[64,2,4,16,32,1,8])
  | 17 => (1,0,[64,4,8,2,32,128])
  | 18 => (11,0,[8,128,64,1,2,32])
  | 19 => (11,0,[4,32,64,1,2,128])
  | 20 => (1,0,[64,2,8,4,16,128])
  | 21 => (11,0,[8,128,64,1,4,16])
  | 22 => (11,0,[2,16,64,1,4,128])
  | 23 => (1,0,[1,32,128,16,4,8])
  | 24 => (1,0,[1,16,128,32,2,8])
  | 25 => (1,0,[1,16,32,128,2,4])
  | 26 => (1,0,[64,2,4,8,16,32])
  | 27 => (11,0,[4,32,64,1,8,16])
  | 28 => (11,0,[2,16,64,1,8,32])
  | 29 => (9,16,[64,4,8,32,128,2])
  | 30 => (9,32,[64,2,8,16,128,4])
  | 31 => (9,128,[64,2,4,16,32,8])
  | 32 => (7,4,[1,128,16,8,32,64])
  | 33 => (7,8,[1,32,16,4,64,128])
  | 34 => (9,16,[64,4,8,32,128,1])
  | 35 => (7,2,[1,128,32,8,16,64])
  | 36 => (7,8,[1,16,32,2,64,128])
  | 37 => (9,32,[64,2,8,16,128,1])
  | 38 => (4,0,[1,128,16,32,8,64])
  | 39 => (7,2,[1,32,128,4,16,64])
  | 40 => (7,4,[1,16,128,2,32,64])
  | 41 => (9,128,[64,2,4,16,32,1])
  | 42 => (4,0,[1,32,16,128,4,64])
  | 43 => (4,0,[1,16,32,128,2,64])
  | 44 => (9,2,[1,32,128,4,8,64])
  | 45 => (7,32,[8,64,128,2,1,4])
  | 46 => (7,128,[4,64,32,2,1,8])
  | 47 => (9,4,[1,16,128,2,8,64])
  | 48 => (7,16,[8,64,128,4,1,2])
  | 49 => (7,128,[2,64,16,4,1,8])
  | 50 => (4,0,[64,8,2,4,128,1])
  | 51 => (9,2,[1,32,128,4,8,16])
  | 52 => (9,4,[1,16,128,2,8,32])
  | 53 => (9,8,[1,16,32,2,4,128])
  | 54 => (9,8,[1,16,32,2,4,64])
  | 55 => (7,16,[4,64,32,8,1,2])
  | 56 => (7,32,[2,64,16,8,1,4])
  | 57 => (4,0,[64,4,2,8,32,1])
  | 58 => (4,0,[64,2,4,8,16,1])
  | 59 => (8,0,[64,4,8,32,128])
  | 60 => (8,16,[64,4,8,32,128])
  | 61 => (8,32,[64,2,8,16,128])
  | 62 => (8,128,[64,2,4,16,32])
  | 63 => (6,32,[8,64,128,2,4])
  | 64 => (6,128,[4,64,32,2,8])
  | 65 => (8,0,[64,4,8,32,128])
  | 66 => (6,2,[1,128,32,8,64])
  | 67 => (6,32,[8,64,128,2,1])
  | 68 => (8,0,[128,1,8,32,64])
  | 69 => (6,2,[1,32,128,4,64])
  | 70 => (6,128,[4,64,32,2,1])
  | 71 => (6,16,[8,64,128,4,2])
  | 72 => (6,128,[2,64,16,4,8])
  | 73 => (6,4,[1,128,16,8,64])
  | 74 => (6,16,[8,64,128,4,1])
  | 75 => (8,0,[64,2,8,16,128])
  | 76 => (8,0,[128,1,8,16,64])
  | 77 => (6,4,[1,16,128,2,64])
  | 78 => (6,128,[2,64,16,4,1])
  | 79 => (0,0,[64,8,2,4,128])
  | 80 => (8,0,[8,64,128,2,1])
  | 81 => (6,4,[1,128,16,8,32])
  | 82 => (6,8,[1,32,16,4,128])
  | 83 => (6,2,[1,128,32,8,16])
  | 84 => (6,8,[1,16,32,2,128])
  | 85 => (0,0,[1,128,16,32,8])
  | 86 => (6,2,[1,32,128,4,16])
  | 87 => (6,4,[1,16,128,2,32])
  | 88 => (0,0,[1,32,16,128,4])
  | 89 => (0,0,[1,16,32,128,2])
  | 90 => (8,0,[1,32,128,4,8])
  | 91 => (8,2,[1,32,128,4,8])
  | 92 => (8,4,[1,16,128,2,8])
  | 93 => (6,16,[4,64,32,8,2])
  | 94 => (6,32,[2,64,16,8,4])
  | 95 => (6,8,[1,32,16,4,64])
  | 96 => (6,16,[4,64,32,8,1])
  | 97 => (6,8,[1,16,32,2,64])
  | 98 => (6,32,[2,64,16,8,1])
  | 99 => (0,0,[64,4,2,8,32])
  | 100 => (8,8,[1,16,32,2,4])
  | 101 => (5,0,[8,64,128,2])
  | 102 => (5,32,[8,64,128,2])
  | 103 => (5,128,[4,64,32,2])
  | 104 => (5,0,[8,64,128,4])
  | 105 => (5,16,[8,64,128,4])
  | 106 => (5,0,[8,128,64,1])
  | 107 => (5,2,[1,128,32,8])
  | 108 => (5,2,[1,32,128,4])
  | 109 => (5,4,[1,128,16,8])
  | 110 => (5,0,[4,64,32,8])
  | 111 => (5,16,[4,64,32,8])
  | 112 => (5,32,[2,64,16,8])
  | 113 => (5,8,[1,16,32,2])
  | _ => (0,0,[])

def embed (pins : List Nat) (v : Nat) : Nat :=
  pins.zipIdx.foldl (fun acc (item : Nat × Nat) => if v.testBit item.2 then acc ||| item.1 else acc) 0
def sample (j : Nat) :=
  let m := metadata j
  (chart m.1).samples.map (fun v => m.2.1 ||| embed m.2.2 v)
def supplied (j : Nat) := 0 :: (column j).1 :: raws.map (fun v => v &&& (column j).1)
def checked (j : Nat) : Bool :=
  let c := chart (metadata j).1
  let rs := sample j
  let y := obs rs (goal &&& (column j).1)
  (decide ((metadata j).1<13) && (column j).2==c.price) &&
    (y==((2^c.pairs-1)<<<c.pairs)) && y != 0 && y != top rs && decide c.inputs.Nodup &&
      (supplied j).all (fun w => let v:=obs rs w; v==0 || v==top rs || c.inputs.contains v)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps0 : (List.range 8).all (fun i => checked (0+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps8 : (List.range 8).all (fun i => checked (8+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps16 : (List.range 8).all (fun i => checked (16+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps24 : (List.range 8).all (fun i => checked (24+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps32 : (List.range 8).all (fun i => checked (32+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps40 : (List.range 8).all (fun i => checked (40+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps48 : (List.range 8).all (fun i => checked (48+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps56 : (List.range 8).all (fun i => checked (56+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps64 : (List.range 8).all (fun i => checked (64+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps72 : (List.range 8).all (fun i => checked (72+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps80 : (List.range 8).all (fun i => checked (80+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps88 : (List.range 8).all (fun i => checked (88+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps96 : (List.range 8).all (fun i => checked (96+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps104 : (List.range 8).all (fun i => checked (104+i))=true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem maps112 : (List.range 2).all (fun i => checked (112+i))=true := by decide +kernel
theorem maps (i : Fin 114) : checked i.val=true := by
  by_cases b0 : i.val < 8
  · have hh := List.all_eq_true.mp maps0 (i.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(i.val-0)=i.val by omega] using hh
  by_cases b8 : i.val < 16
  · have hh := List.all_eq_true.mp maps8 (i.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(i.val-8)=i.val by omega] using hh
  by_cases b16 : i.val < 24
  · have hh := List.all_eq_true.mp maps16 (i.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(i.val-16)=i.val by omega] using hh
  by_cases b24 : i.val < 32
  · have hh := List.all_eq_true.mp maps24 (i.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(i.val-24)=i.val by omega] using hh
  by_cases b32 : i.val < 40
  · have hh := List.all_eq_true.mp maps32 (i.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(i.val-32)=i.val by omega] using hh
  by_cases b40 : i.val < 48
  · have hh := List.all_eq_true.mp maps40 (i.val-40) (List.mem_range.mpr (by omega))
    simpa only [show 40+(i.val-40)=i.val by omega] using hh
  by_cases b48 : i.val < 56
  · have hh := List.all_eq_true.mp maps48 (i.val-48) (List.mem_range.mpr (by omega))
    simpa only [show 48+(i.val-48)=i.val by omega] using hh
  by_cases b56 : i.val < 64
  · have hh := List.all_eq_true.mp maps56 (i.val-56) (List.mem_range.mpr (by omega))
    simpa only [show 56+(i.val-56)=i.val by omega] using hh
  by_cases b64 : i.val < 72
  · have hh := List.all_eq_true.mp maps64 (i.val-64) (List.mem_range.mpr (by omega))
    simpa only [show 64+(i.val-64)=i.val by omega] using hh
  by_cases b72 : i.val < 80
  · have hh := List.all_eq_true.mp maps72 (i.val-72) (List.mem_range.mpr (by omega))
    simpa only [show 72+(i.val-72)=i.val by omega] using hh
  by_cases b80 : i.val < 88
  · have hh := List.all_eq_true.mp maps80 (i.val-80) (List.mem_range.mpr (by omega))
    simpa only [show 80+(i.val-80)=i.val by omega] using hh
  by_cases b88 : i.val < 96
  · have hh := List.all_eq_true.mp maps88 (i.val-88) (List.mem_range.mpr (by omega))
    simpa only [show 88+(i.val-88)=i.val by omega] using hh
  by_cases b96 : i.val < 104
  · have hh := List.all_eq_true.mp maps96 (i.val-96) (List.mem_range.mpr (by omega))
    simpa only [show 96+(i.val-96)=i.val by omega] using hh
  by_cases b104 : i.val < 112
  · have hh := List.all_eq_true.mp maps104 (i.val-104) (List.mem_range.mpr (by omega))
    simpa only [show 104+(i.val-104)=i.val by omega] using hh
  by_cases b112 : i.val < 114
  · have hh := List.all_eq_true.mp maps112 (i.val-112) (List.mem_range.mpr (by omega))
    simpa only [show 112+(i.val-112)=i.val by omega] using hh
  omega
section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, available => goal ⊆ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, 
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : Finset α) : ℕ → Finset α → Prop
  | 0, s => s = goal
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s,  ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨goal, h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + goal.card := by
  induction k generalizing s with
  | zero => change s = goal at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : Finset α} (D : α → Prop)
    (hd : ∃ w ∈ goal, D w) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = goal at h; simpa only [h] using hd
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : Finset α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = goal ∨
    ∃ a ∈ s, ∃ b ∈ s,  ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : Nat) (r : List Nat) : List (List Nat) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List Nat} {a b : Nat} {needed : Finset Nat}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind


def ordinary (a b : Nat) : Finset Nat := {a &&& b,a ||| b}
theorem id_op (a b z : Nat) (hz : z∈ordinary a b) : z=a &&& b ∨ z=a ||| b := by simpa [ordinary] using hz

open MonoRun
theorem run_of_live {y k} {ws : List Nat} (hn : ws.Nodup) (h : live ordinary {y} k ws.toFinset) :
    ∃ q≤k, MonoBar.NatRun y q ws := by
  induction k generalizing ws with
  | zero =>
    change ws.toFinset={y} at h
    have hc := List.toFinset_card_of_nodup hn
    rw [h] at hc
    obtain rfl : ws=[y] := by
      cases ws with
      | nil => simp at hc
      | cons w ws =>
        cases ws with
        | nil => simpa using h
        | cons => simp at hc
    exact ⟨0,by omega,Run.done⟩
  | succ k ih =>
    rcases h with sk|⟨a,ha,b,hb,z,hz,hout,r,hs,tail⟩
    · obtain ⟨q,hq,run⟩ := ih hn sk
      exact ⟨q,by omega,run⟩
    · have distinct : a≠b := by
        rintro rfl
        rcases id_op _ _ _ hz with eq|eq <;> simp_all
      obtain ⟨xs,_,perm⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) distinct
      obtain ⟨l,mem,nd,he⟩ := recover_kept perm hn hs
      have nz : z∉l := by
        intro m
        rw [hs] at hout
        exact hout (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (he ▸ List.mem_toFinset.mpr m)))
      obtain ⟨q,hq,run⟩ := ih (List.nodup_cons.mpr ⟨nz,nd⟩) (by simpa only [List.toFinset_cons,he] using tail)
      refine ⟨q+1,by omega,Run.perm perm.symm ?_⟩
      simp only [keepChoices,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases id_op _ _ _ hz with rfl | rfl <;> rcases mem with rfl|rfl|rfl|rfl
      · exact Run.two true false false run
      · exact Run.two true true false run
      · exact Run.two true false true run
      · exact Run.two true true true run
      · exact Run.two false false false run
      · exact Run.two false true false run
      · exact Run.two false false true run
      · exact Run.two false true true run

theorem cost_chart (j : Nat) (hj : j<13) : lowerTest (chart j).pairs (chart j).price (chart j).inputs = true := by
  by_cases h0 : j=0
  · subst j; exact shape0
  by_cases h1 : j=1
  · subst j; exact shape1
  by_cases h2 : j=2
  · subst j; exact shape2
  by_cases h3 : j=3
  · subst j; exact shape3
  by_cases h4 : j=4
  · subst j; exact shape4
  by_cases h5 : j=5
  · subst j; exact shape5
  by_cases h6 : j=6
  · subst j; exact shape6
  by_cases h7 : j=7
  · subst j; exact shape7
  by_cases h8 : j=8
  · subst j; exact shape8
  by_cases h9 : j=9
  · subst j; exact shape9
  by_cases h10 : j=10
  · subst j; exact shape10
  by_cases h11 : j=11
  · subst j; exact shape11
  by_cases h12 : j=12
  · subst j; exact shape12
  omega

theorem from_projected (rs : List Nat) {g : Nat} (nz : obs rs g ≠ 0) (nt : obs rs g ≠ top rs)
    {n S} (h : Paid17719.Reach conj g n S) {t : Finset Nat}
    (av : ∀ a∈S, obs rs a=0 ∨ obs rs a=top rs ∨ obs rs a∈t) :
    build ordinary {obs rs g} n t := by
  induction h generalizing t with
  | @out k S hg =>
    have m := ((av _ hg).resolve_left nz).resolve_left nt
    induction k with
    | zero => simpa only [build,Finset.singleton_subset_iff] using m
    | succ k ih => exact Or.inl ih
  | @gate k S a b d ha hb tail ih =>
    let z := conj d a b
    by_cases cheap : obs rs z=0 ∨ obs rs z=top rs ∨ obs rs z∈t
    · apply Or.inl
      apply ih
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl|old
      · exact cheap
      · exact av _ old
    · let A := obs rs a
      let B := obs rs b
      have trA := top_rules rs a
      have trB := top_rules rs b
      have va := av _ ha
      have vb := av _ hb
      have combine : obs rs z = conj d A B := obs_gate _ _ _ _
      have work : A∈t ∧ B∈t := by
        dsimp [A,B] at combine ⊢
        rcases va with a0|atop|ain <;> rcases vb with b0|btop|bin <;> cases d <;>
          simp_all [conj,Nat.and_comm,Nat.or_comm]
      have hop : obs rs z∈ordinary A B := by cases d <;> simp_all [ordinary,conj]
      refine Or.inr ⟨_, work.1,_,work.2,_,hop,ih ?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|old
      · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
      · exact (av _ old).imp_right (Or.imp_right (Finset.mem_insert_of_mem))

theorem priced (j : Fin 114) {k : Nat}
    (run : Paid17719.Reach conj (goal &&& (column j.val).1) k {x | x∈supplied j.val}) :
    (column j.val).2 ≤ k := by
  let i := (metadata j.val).1
  let rs := sample j.val
  let c := chart i
  let y := obs rs (goal &&& (column j.val).1)
  have check := maps j
  change (decide (i<13) && ((column j.val).2==c.price) && (y==MonoBar.goal c.pairs) &&
    (y != 0) && (y != top rs) && decide c.inputs.Nodup &&
    (supplied j.val).all (fun w => (obs rs w==0 || obs rs w==top rs) || c.inputs.contains (obs rs w))) = true at check
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,List.all_eq_true,
    Bool.or_eq_true,List.contains_iff_mem] at check
  obtain ⟨⟨⟨⟨⟨⟨index,ep⟩,eg⟩,nz⟩,nt⟩,nd⟩,av⟩ := check
  have built := from_projected rs nz nt run (t:=c.inputs.toFinset) (by
    intro a ha
    rcases av _ ha with (zero|one)|wire
    · exact Or.inl zero
    · exact Or.inr (Or.inl one)
    · exact Or.inr (Or.inr (List.mem_toFinset.mpr wire)))
  change build ordinary {y} k c.inputs.toFinset at built
  rw [eg] at built
  obtain ⟨t,sub,live⟩ := compress built
  let xs := c.inputs.filter (fun v => decide (v∈t))
  have eq : xs.toFinset=t := by
    ext v
    simp only [xs,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.2,fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  rw [← eq] at live
  obtain ⟨n,hn,lo⟩ := run_of_live (ws:=xs) (nd.filter _) live
  by_contra! small
  have hx : xs∈c.inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have cheaper : n<c.price := by omega
  exact not_run (cost_chart i index) hx cheaper lo
end PEqualNP.Outside.L_meta_18187.Prices
