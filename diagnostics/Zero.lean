import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_754_aux.Certificate
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def row : Fin 17 → Finset (Fin 8) := ![{1,2},{2,3},{2,4},{3,4},{2,5},{3,5},{4,5},{0,6},{1,6},{3,6},{4,6},{5,6},{0,7},{1,7},{3,7},{4,7},{5,7}]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def col : Fin 4 → Finset (Fin 8) := ![{0,1,3},{0,1,4},{0,1,5},{2,6,7}]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def tag : Fin 17 → Fin 4 → Nat := ![![3,3,3,2],![3,0,0,4],![0,3,0,5],![5,4,0,0],![0,0,3,6],![6,0,4,0],![0,6,5,0],![7,7,7,1],![7,7,7,2],![7,0,0,4],![0,7,0,5],![0,0,7,6],![8,8,8,1],![8,8,8,2],![8,0,0,4],![0,8,0,5],![0,0,8,6]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def links : List (Finset (Fin 8)) := [{0,2},{1,2},{2,3},{2,4},{3,4},{2,5},{3,5},{4,5},{0,6},{1,6},{3,6},{4,6},{5,6},{0,7},{1,7},{3,7},{4,7},{5,7}]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def andGate (j : ℕ) : Bool := (![false,false,true,true,false,false,false,false,true,false,false,false,true,true,true,false] : Fin 16 → Bool) ⟨j%16,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def literal (j : ℕ) : Fin 8 := (![2,2,6,7,0,1,4,5,3,3,4,5,0,1,4,5] : Fin 16 → Fin 8) ⟨j%16,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def polarity (j : ℕ) : Bool := (![true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,true] : Fin 16 → Bool) ⟨j%16,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def truth (S : Finset (Fin 8)) : Nat → Nat → Bool
  | 0,j => if polarity j then decide (literal j ∈ S) else !decide (literal j ∈ S)
  | k+1,j => if andGate j then truth S k (2*j) && truth S k (2*j+1)
                            else truth S k (2*j) || truth S k (2*j+1)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def levels (j : Nat) := if j<2 then 4 else if j<4 then 3 else if j<8 then 2 else if j<16 then 1 else 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def value (S : Finset (Fin 8)) (j : Nat) : Prop := truth S (levels j) j = true
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def graph (S : Finset (Fin 8)) : Prop := ∃e∈links, e⊆S
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem graphMono {S T : Finset (Fin 8)} (sub : S⊆T) (h : graph S) : graph T := by
  obtain ⟨e,hm,hs⟩ := h
  exact ⟨e,hm,hs.trans sub⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem nodeFacts (j : Nat) (hj : 1≤j) (hu : j<16) :
    levels j = levels (2*j)+1 ∧ levels (2*j) = levels (2*j+1) := by
  interval_cases j <;> decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem gates (S : Finset (Fin 8)) (j : Nat) (hj : 1≤j) (hu : j<2^4) :
  value S j ↔ ((andGate j=true ∧ value S (2*j) ∧ value S (2*j+1)) ∨
   (¬ andGate j=true ∧ (value S (2*j) ∨ value S (2*j+1)))) := by
  obtain ⟨a,b⟩ := nodeFacts j hj (by omega)
  unfold value
  rw [a]
  simp only [truth,←b]
  cases h : andGate j <;> simp [h]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem leaves (S : Finset (Fin 8)) (j : Nat) (hj : 2^4≤j) (_ : j<2^(4+1)) :
    value S j ↔ (literal j ∈ S ↔ polarity j=true) := by
  have h : levels j=0 := by simp [levels,show ¬j<2 by omega,show ¬j<4 by omega,
    show ¬j<8 by omega,show ¬j<16 by omega]
  unfold value
  rw [h]
  cases eq : polarity j <;> simp [truth,eq]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def graphBit (S : Finset (Fin 8)) := links.any (fun e => decide (e⊆S))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem graphBit_iff (S : Finset (Fin 8)) : graphBit S=true ↔ graph S := by simp [graphBit,graph]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bandCheck : ∀ S : Finset (Fin 8), 2≤S.card → S.card≤3 → truth S 4 1 = graphBit S := by
  decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem agree (S : Finset (Fin 8)) (a : 2≤S.card) (b : S.card≤2+1) : value S 1 ↔ graph S := by
  change truth S 4 1 = true ↔ graph S
  rw [bandCheck S a b,graphBit_iff]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem rowFacts : ∀r, (row r).card=2 ∧ graphBit (row r)=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem colFacts : ∀c, (col c).card=3 ∧ graphBit (col c)=false := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem cellFacts : ∀r c, tag r c≠0 → (row r \ col c).card=1 ∧
    ∀ z : Fin 8, z∈row r → z∉col c → tag r c=z.val+1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def OnLocal {I J : Type} {d : ℕ} (τ : I → J → Fin d → Bool) (R : I → Prop) (C : J → Prop) :=
  ∀ (t : Fin d) (w : Fin d → Bool),
    (∀ r y y', R r → C y → C y' → (∀ u<t,τ r y u=w u) → (∀ u<t,τ r y' u=w u) →
       τ r y t=τ r y' t) ∨
    (∀ x x' c, R x → R x' → C c → (∀ u<t,τ x c u=w u) → (∀ u<t,τ x' c u=w u) →
       τ x c t=τ x' c t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
inductive Plays {I J O : Type} (W : I → J → O → Prop) :
    ℕ → (I → Prop) → (J → Prop) → Prop
  | leaf {R C} (z : O) (win : ∀i j,R i → C j → W i j z) : Plays W 0 R C
  | alice {k R C} (b : I → Bool)
      (zero : Plays W k (fun i => R i ∧ b i=false) C)
      (one : Plays W k (fun i => R i ∧ b i=true) C) : Plays W (k+1) R C
  | bob {k R C} (b : J → Bool)
      (zero : Plays W k R (fun j => C j ∧ b j=false))
      (one : Plays W k R (fun j => C j ∧ b j=true)) : Plays W (k+1) R C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem tailLocal {I J : Type} {k : ℕ} {τ : I → J → Fin (k+1) → Bool}
    {R R' : I → Prop} {C C' : J → Prop} {b : Bool} (locality : OnLocal τ R C)
    (rr : ∀i,R' i → R i) (cc : ∀j,C' j → C j)
    (head : ∀i j,R' i → C' j → τ i j 0=b) :
    OnLocal (fun i j => Fin.tail (τ i j)) R' C' := by
  intro t w
  let w' : Fin (k+1) → Bool := Fin.cons b w
  have past {i : I} {j : J} (ri : R' i) (cj : C' j)
      (hp : ∀u<t,Fin.tail (τ i j) u=w u) : ∀u<t.succ,τ i j u=w' u := by
    intro u
    refine Fin.cases ?_ (fun v => ?_) u
    · intro _;exact head i j ri cj
    · intro vlt
      exact hp v (Fin.succ_lt_succ_iff.mp vlt)
  rcases locality t.succ w' with ha|hb
  · left; intro r y y' ri cy cy' h h'
    exact ha r y y' (rr _ ri) (cc _ cy) (cc _ cy') (past ri cy h) (past ri cy' h')
  · right; intro x x' c rx rx' cj h h'
    exact hb x x' c (rr _ rx) (rr _ rx') (cc _ cj) (past rx cj h) (past rx' cj h')

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem emptyPlay {I J O : Type} {W : I → J → O → Prop} (z : O) (k : ℕ)
    (R : I → Prop) (C : J → Prop) (empty : ∀i j,R i → C j → False) : Plays W k R C := by
  induction k generalizing R C with
  | zero => exact .leaf z (fun i j ri cj => (empty i j ri cj).elim)
  | succ k ih =>
    exact .alice (fun _ => false)
      (ih _ _ (fun i j ri cj => empty i j ri.1 cj))
      (ih _ _ (fun i j ri cj => empty i j ri.1 cj))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem toPlays {I J O : Type} (z : O) (W : I → J → O → Prop) {d : ℕ}
    (R : I → Prop) (C : J → Prop) (τ : I → J → Fin d → Bool) (o : (Fin d → Bool) → O)
    (locality : OnLocal τ R C) (correct : ∀i j,R i → C j → W i j (o (τ i j))) :
    Plays W d R C := by
  classical
  induction d generalizing R C with
  | zero =>
    apply Plays.leaf (o Fin.elim0)
    intro i j ri cj
    have eq : τ i j = Fin.elim0 := funext (fun t => t.elim0)
    simpa only [eq] using correct i j ri cj
  | succ k ih =>
    by_cases er : ∃i,R i
    · by_cases ec : ∃j,C j
      · obtain ⟨r,rr⟩ := er
        obtain ⟨c,cc⟩ := ec
        rcases locality 0 (fun _ => false) with ha|hb
        · let p (i : I) := τ i c 0
          have a (i : I) (j : J) (ri : R i) (cj : C j) : τ i j 0=p i :=
            ha i j c ri cj cc (by intro u h; have hn : u.val < (0 : Fin (k+1)).val := h; rw [Fin.val_zero] at hn;exact (Nat.not_lt_zero u.val hn).elim)
              (by intro u h; have hn : u.val < (0 : Fin (k+1)).val := h; rw [Fin.val_zero] at hn;exact (Nat.not_lt_zero u.val hn).elim)
          have branch (b : Bool) : Plays W k (fun i => R i ∧ p i=b) C := by
            have hd (i : I) (j : J) (ri : R i ∧ p i=b) (cj : C j) : τ i j 0=b :=
              (a _ _ ri.1 cj).trans ri.2
            apply ih _ _ (fun i j => Fin.tail (τ i j)) (fun w => o (Fin.cons b w))
              (tailLocal locality (fun _ h => h.1) (fun _ h => h) hd)
            intro i j ri cj
            have eta : Fin.cons b (Fin.tail (τ i j))=τ i j := by
              funext t; refine Fin.cases ?_ (fun _ => rfl) t;exact (hd i j ri cj).symm
            simpa only [eta] using correct i j ri.1 cj
          exact .alice p (branch false) (branch true)
        · let p (j : J) := τ r j 0
          have a (i : I) (j : J) (ri : R i) (cj : C j) : τ i j 0=p j :=
            hb i r j ri rr cj (by intro u h; have hn : u.val < (0 : Fin (k+1)).val := h; rw [Fin.val_zero] at hn;exact (Nat.not_lt_zero u.val hn).elim)
              (by intro u h; have hn : u.val < (0 : Fin (k+1)).val := h; rw [Fin.val_zero] at hn;exact (Nat.not_lt_zero u.val hn).elim)
          have branch (b : Bool) : Plays W k R (fun j => C j ∧ p j=b) := by
            have hd (i : I) (j : J) (ri : R i) (cj : C j ∧ p j=b) : τ i j 0=b :=
              (a _ _ ri cj.1).trans cj.2
            apply ih _ _ (fun i j => Fin.tail (τ i j)) (fun w => o (Fin.cons b w))
              (tailLocal locality (fun _ h => h) (fun _ h => h.1) hd)
            intro i j ri cj
            have eta : Fin.cons b (Fin.tail (τ i j))=τ i j := by
              funext t;refine Fin.cases ?_ (fun _ => rfl) t;exact (hd i j ri cj).symm
            simpa only [eta] using correct i j ri cj.1
          exact .bob p (branch false) (branch true)
      · exact emptyPlay z _ R C (fun _ j _ cj => ec ⟨j,cj⟩)
    · exact emptyPlay z _ R C (fun i _ ri _ => er ⟨i,ri⟩)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
abbrev RM := BitVec 17
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
abbrev CM := Fin 16
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rbit (a : RM) (r : Fin 17) : Bool := a.getLsbD r.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def cbit (c : CM) (j : Fin 4) : Bool := c.val.testBit j.val
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def sub (a b : RM) := decide (a &&& b = a)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def bits4 (b : Fin 4 → Bool) : CM := ⟨((b 0).toNat+2*(b 1).toNat+4*(b 2).toNat+8*(b 3).toNat)%16,
  Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def slice (c q : CM) (k : Bool) : CM := bits4 (fun j => cbit c j && (cbit q j == k))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bits_get (b : Fin 4 → Bool) (i : Fin 4) : cbit (bits4 b) i=b i := by
  have table : ∀ (p q r s : Bool) (j : Fin 4), cbit (bits4 ![p,q,r,s]) j=(![p,q,r,s] : Fin 4 → Bool) j := by decide +kernel
  have eq : b = ![b 0,b 1,b 2,b 3] := by funext j;fin_cases j <;> rfl
  calc
    cbit (bits4 b) i = cbit (bits4 ![b 0,b 1,b 2,b 3]) i := by rw [←eq]
    _ = b i := (table _ _ _ _ i).trans (congrFun eq.symm i)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem slice_get (c q : CM) (k : Bool) (j : Fin 4) :
    cbit (slice c q k) j = (cbit c j && (cbit q j == k)) := bits_get _ _
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def bankData : Array (Array RM) := #[
#[131071,131071,131071,131071,131071,131071,131071,131071],
#[101460,101460,101463,101460,101468,101492,102356,130132],
#[84530,84530,84535,84538,84530,84594,85938,129586],
#[67600,67600,67607,67600,67600,67696,69520,129040],
#[50702,50702,50719,50734,50766,50702,53134,128526],
#[33796,33796,33815,33796,33868,33796,36740,128004],
#[16898,16898,16919,16938,16898,16898,20354,127490],
#[0,0,23,0,0,0,3968,126976],
#[4328,8553,104,17002,33900,67704,104,104],
#[64,64,64,64,33868,67696,64,64],
#[32,32,32,16938,32,67696,32,32],
#[0,0,0,0,0,67696,0,0],
#[8,8,8,16938,33868,8,8,8],
#[0,0,0,0,33868,0,0,0],
#[0,0,0,16938,0,0,0,0],
#[0,0,0,0,0,0,0,0],
#[131071],
#[101471,101495,101500,102359,102364,102388,130135,130140,130164,131028],
#[92863,93050,94135,94138,94194,96887,129595,129847,129906,130994],
#[67864,77808,79991,81815,129136,129431,130961],
#[50798,50879,50911,53151,53166,53198,128543,128558,128590,130958],
#[33828,36759,36812,37983,128023,128076,130948],
#[16959,16962,20375,20394,127511,127530,130946],
#[8,32,64,3991,126999,130944],
#[12777,21226,25451,38124,42349,50798,71928,76153,84602,101500],
#[200,577,6240,8258,9024,24896,101500],
#[44,168,4648,9504,25129,41248,84602],
#[136,257,1632,8960,20482,24584,36868,40964,67696],
#[168,16408,16680,18440,20488,32841,50798,73736],
#[258,544,2176,2576,4352,16385,33868,41984,81992],
#[68,320,2320,8193,16938,33920,37888,68608,73744],
#[1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536],
#[131071],
#[102399,130175,131039,131063,131068],
#[98303,130047,131007,131063,131067],
#[77817,80255,114591,129503,129532,130971,131063],
#[53247,128767,131007,131039,131054],
#[36791,54399,61420,128055,128108,130980,131039],
#[17279,20439,20459,127575,127594,131007,131010],
#[3999,4023,4055,126780,126810,126822,127007,127031,127063,130952,130967,130976,131008],
#[63471,97275,114173,122622,126847],
#[3947,4073,4078,31224,31585,31728,55020,59086,59213,60523,61029,63305,64105,64634,65126,89072,93027,93041,105596,109694,110205,110332,110460,117466,118358,126332,126952],
#[3949,4075,4076,26539,30634,48618,59181,59182,61046,63275,64108,64633,77297,88698,92795,94074,104944,108389,109041,109937,109940,113969,117374,117498,125818],
#[4074,4076,5995,63243,63245,63246,63369,63370,63372,63456,64109,64619,65126,67832,77172,84594,88178,89784,92276,92529,97881,97882,104564,109424,109684,110192,110264,125048,126737,126780,126810,126822,126952],
#[3961,4090,29610,50799,50814,51054,52846,54894,59118,59277,63243,63372,64619,80808,81352,84666,91983,93529,97880,110125,117225,118302,119164,123001,124526,126780,126810],
#[4073,4074,4088,33916,36444,36460,36556,38220,44109,50765,50766,58446,64619,64633,65125,65126,87754,97059,97073,97074,97185,97200,97224,97881,97882,108389,114004,114116,114236,116046,119164,126780,126822,126952],
#[4088,25198,25514,28267,28522,32172,50987,53806,54827,59050,64109,64633,65126,83626,87778,91979,92986,93994,97882,102201,113989,114001,114004,114090,114113,114116,114128,114221,114236,117450,120504,122989,123004,123690,126780,126810,126822,126952],
#[33,60,65,90,102,138,160,192,288,320,385,642,771,1033,1156,1285,1542,1632,2192,2321,2578,2632,3092,3112,4104,4128,4160,8224,8256,12289,12672,16648,20482,21120,24579,24584,25344,36868,38016,40965,42240,49158,49248,50688,69648,71808,73745,76032,81938,81992,84480,98324,98344,101376],
#[131071],
#[131071],
#[131071],
#[131071],
#[131071],
#[131071],
#[131071],
#[131070,131063,131039,131007,130943,126975],
#[131071],
#[131070,131069,131067,131055,130943,126975],
#[131070,131069,131067,131055,130943,126975],
#[131070,131069,131067,131055,130943],
#[131070,131069,131067,131055,130943,126975],
#[131070,131069,131067,131055,130943],
#[131070,131069,131067,131055,130943],
#[4095,123135,126952,119166,97203,63375,114133,97883,114237,65127,122593,114090,122569,126780,126810,126822,61174,93533,110270,108405,91983,63456,117470,97224,64109,117225,5999,64635,89788,87798,48602,53095,118063,102203,122086,120508,87774,6457,32188,93498,105690,52209,126743,15846,122518]
]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def bank (d : Nat) (c : CM) : Array RM := bankData[16*d+c.val]?.getD #[]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def covered (d : Nat) (c : CM) (a : RM) : Bool := (bank (d+1) c).any fun v => sub a v
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def checkA (d : Nat) (c : CM) :=
  (bank d c).all fun a => (bank d c).all fun b => covered d c (a ||| b)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def checkB (d : Nat) (c q : CM) :=
  (bank d (slice c q false)).all fun a => (bank d (slice c q true)).all fun b => covered d c (a &&& b)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def checkRootA :=
  (bank 3 15).all fun a => (bank 3 15).all fun b => decide (a ||| b ≠ 131071)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def checkRootB (q : CM) :=
  (bank 3 (slice 15 q false)).all fun a => (bank 3 (slice 15 q true)).all fun b => decide (a &&& b ≠ 131071)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Valid (r : Fin 17) (c : Fin 4) (z : Fin 8) := tag r c=0 ∨ tag r c=z.val+1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def baseRow (c : CM) (z : Fin 8) := (bank 0 c)[z.val]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem baseMem : ∀ c z, baseRow c z∈bank 0 c := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem baseSound : ∀ (c : CM) (z : Fin 8) (r : Fin 17),
    (∀ j : Fin 4, cbit c j=true → tag r j=0 ∨ tag r j=z.val+1) →
    rbit (baseRow c z) r=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem listedAll {α : Type} (s : Array α) (p : α → Bool) (h : s.all p=true) :
    ∀v∈s,p v=true := by
  have indices : ∀(i : Nat)(hi : i<s.size),p s[i]=true := by simpa using h
  intro v hv
  have found : ∃ (i : Nat) (hi : i<s.size), s[i]=v := by
    first
    | exact Array.mem_iff_getElem.mp hv
    | simpa using List.mem_iff_getElem.mp (show v∈s.toList by simpa using hv)
    | exact?
  obtain ⟨i,hi,eq⟩ := found
  simpa only [eq] using indices i hi

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem selected {d : Nat} {c : CM} {a : RM} (h : covered d c a=true) :
    ∃v∈bank (d+1) c, a &&& v=a := by
  first
  | simpa [covered,sub] using h
  | have found : ∃(i : Nat)(hi : i<(bank (d+1) c).size),
        sub a ((bank (d+1) c)[i])=true := by simpa [covered] using h
    obtain ⟨i,hi,ok⟩ := found
    exact ⟨_,Array.getElem_mem hi,of_decide_eq_true ok⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem passBit (a b : RM) (h : a &&& b=a) (r : Fin 17) (on : rbit a r=true) :
    rbit b r=true := by
  have eq := congrArg (fun w : RM => w.getLsbD r.val) h
  change a.getLsbD r.val=true at on
  simpa [rbit,BitVec.getLsbD_and,on] using eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem unionBit (a b : RM) (r : Fin 17) (h : rbit a r=true ∨ rbit b r=true) :
    rbit (a ||| b) r=true := by simpa [rbit,BitVec.getLsbD_or] using h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem interBit (a b : RM) (r : Fin 17) (ha : rbit a r=true) (hb : rbit b r=true) :
    rbit (a &&& b) r=true := by simpa [rbit,BitVec.getLsbD_and] using And.intro ha hb

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem side {C : Fin 4 → Prop} {c : CM}
    (hc : ∀j,C j ↔ cbit c j=true) (p : Fin 4→Bool) (b : Bool) (j : Fin 4) :
    (C j ∧ p j=b) ↔ cbit (slice c (bits4 p) b) j=true := by
  simp [slice_get,bits_get,hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def CheckedA := ∀d : ℕ,d<3 → ∀c : CM,checkA d c=true
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def CheckedB := ∀d : ℕ,d<3 → ∀c q : CM,checkB d c q=true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem bankSound (ca : CheckedA) (cb : CheckedB) {d : Nat} {R : Fin 17→Prop} {C : Fin 4→Prop}
    (tree : Plays Valid d R C) : ∀c : CM,d≤3 → (∀j,C j ↔ cbit c j=true) →
    ∃v∈bank d c, ∀r,R r → rbit v r=true := by
  induction tree with
  | leaf z win =>
    intro c _ hc
    exact ⟨baseRow c z,baseMem c z,fun r hr => baseSound c z r (fun j hj => win r j hr ((hc j).mpr hj))⟩
  | @alice k R C p t0 t1 ih0 ih1 =>
    intro c hk hc
    obtain ⟨a,ha,wa⟩ := ih0 c (by omega) hc
    obtain ⟨b,hb,wb⟩ := ih1 c (by omega) hc
    have chk := listedAll _ _ (listedAll _ _ (ca k (by omega) c) a ha) b hb
    obtain ⟨v,hv,sub⟩ := selected chk
    refine ⟨v,hv,fun r hr => passBit _ _ sub r (unionBit a b r ?_)⟩
    cases he : p r with
    | false => exact Or.inl (wa r ⟨hr,he⟩)
    | true => exact Or.inr (wb r ⟨hr,he⟩)
  | @bob k R C p t0 t1 ih0 ih1 =>
    intro c hk hc
    obtain ⟨a,ha,wa⟩ := ih0 (slice c (bits4 p) false) (by omega) (side hc p false)
    obtain ⟨b,hb,wb⟩ := ih1 (slice c (bits4 p) true) (by omega) (side hc p true)
    have chk := listedAll _ _ (listedAll _ _ (cb k (by omega) c (bits4 p)) a ha) b hb
    obtain ⟨v,hv,sub⟩ := selected chk
    exact ⟨v,hv,fun r hr => passBit _ _ sub r (interBit a b r (wa r hr) (wb r hr))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem fullCol : ∀j : Fin 4,True ↔ cbit 15 j=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem fullRow : ∀i : Fin 17,rbit 131071 i=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem whole (a : RM) (ha : ∀i,rbit a i=true) : a=131071 :=
  BitVec.eq_of_getLsbD_eq fun i hi => (ha ⟨i,hi⟩).trans (fullRow ⟨i,hi⟩).symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem noFour (ca : CheckedA) (cb : CheckedB) (cra : checkRootA=true) (crb : ∀q,checkRootB q=true)
    (tree : Plays Valid 4 (fun _ => True) (fun _ => True)) : False := by
  cases tree with
  | alice p t0 t1 =>
    obtain ⟨a,ha,wa⟩ := bankSound ca cb t0 15 (by decide) fullCol
    obtain ⟨b,hb,wb⟩ := bankSound ca cb t1 15 (by decide) fullCol
    have neq : a ||| b ≠ 131071 := of_decide_eq_true (listedAll _ _ (listedAll _ _ cra a ha) b hb)
    apply neq (whole _ ?_)
    intro r
    apply unionBit
    cases h : p r with
    | false => exact Or.inl (wa _ ⟨True.intro,h⟩)
    | true => exact Or.inr (wb _ ⟨True.intro,h⟩)
  | bob p t0 t1 =>
    obtain ⟨a,ha,wa⟩ := bankSound ca cb t0 (slice 15 (bits4 p) false) (by decide) (side fullCol p false)
    obtain ⟨b,hb,wb⟩ := bankSound ca cb t1 (slice 15 (bits4 p) true) (by decide) (side fullCol p true)
    have neq : a &&& b ≠ 131071 := of_decide_eq_true
      (listedAll _ _ (listedAll _ _ (crb (bits4 p)) a ha) b hb)
    exact neq (whole _ (fun r => interBit _ _ r (wa r True.intro) (wb r True.intro)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem slice_norm : ∀(c q : CM) (k : Bool),slice c q k=slice c (slice c q true) k := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem normB (d : Nat) (c q : CM) : checkB d c (slice c q true)=checkB d c q := by
  unfold checkB
  exact congrArg₂ (fun u v : CM => (bank d u).all fun a => (bank d v).all fun b => covered d c (a &&& b))
    (slice_norm c q false).symm (slice_norm c q true).symm
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_0 : checkA 0 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c0s0 : checkB 0 0 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_0 : ∀q : CM,checkB 0 0 q=true := by
  intro q;fin_cases q
  · exact (normB 0 0 0).symm.trans (b0c0s0)
  · exact (normB 0 0 1).symm.trans (b0c0s0)
  · exact (normB 0 0 2).symm.trans (b0c0s0)
  · exact (normB 0 0 3).symm.trans (b0c0s0)
  · exact (normB 0 0 4).symm.trans (b0c0s0)
  · exact (normB 0 0 5).symm.trans (b0c0s0)
  · exact (normB 0 0 6).symm.trans (b0c0s0)
  · exact (normB 0 0 7).symm.trans (b0c0s0)
  · exact (normB 0 0 8).symm.trans (b0c0s0)
  · exact (normB 0 0 9).symm.trans (b0c0s0)
  · exact (normB 0 0 10).symm.trans (b0c0s0)
  · exact (normB 0 0 11).symm.trans (b0c0s0)
  · exact (normB 0 0 12).symm.trans (b0c0s0)
  · exact (normB 0 0 13).symm.trans (b0c0s0)
  · exact (normB 0 0 14).symm.trans (b0c0s0)
  · exact (normB 0 0 15).symm.trans (b0c0s0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_1 : checkA 0 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c1s0 : checkB 0 1 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c1s1 : checkB 0 1 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_1 : ∀q : CM,checkB 0 1 q=true := by
  intro q;fin_cases q
  · exact (normB 0 1 0).symm.trans (b0c1s0)
  · exact (normB 0 1 1).symm.trans (b0c1s1)
  · exact (normB 0 1 2).symm.trans (b0c1s0)
  · exact (normB 0 1 3).symm.trans (b0c1s1)
  · exact (normB 0 1 4).symm.trans (b0c1s0)
  · exact (normB 0 1 5).symm.trans (b0c1s1)
  · exact (normB 0 1 6).symm.trans (b0c1s0)
  · exact (normB 0 1 7).symm.trans (b0c1s1)
  · exact (normB 0 1 8).symm.trans (b0c1s0)
  · exact (normB 0 1 9).symm.trans (b0c1s1)
  · exact (normB 0 1 10).symm.trans (b0c1s0)
  · exact (normB 0 1 11).symm.trans (b0c1s1)
  · exact (normB 0 1 12).symm.trans (b0c1s0)
  · exact (normB 0 1 13).symm.trans (b0c1s1)
  · exact (normB 0 1 14).symm.trans (b0c1s0)
  · exact (normB 0 1 15).symm.trans (b0c1s1)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_2 : checkA 0 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c2s0 : checkB 0 2 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c2s2 : checkB 0 2 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_2 : ∀q : CM,checkB 0 2 q=true := by
  intro q;fin_cases q
  · exact (normB 0 2 0).symm.trans (b0c2s0)
  · exact (normB 0 2 1).symm.trans (b0c2s0)
  · exact (normB 0 2 2).symm.trans (b0c2s2)
  · exact (normB 0 2 3).symm.trans (b0c2s2)
  · exact (normB 0 2 4).symm.trans (b0c2s0)
  · exact (normB 0 2 5).symm.trans (b0c2s0)
  · exact (normB 0 2 6).symm.trans (b0c2s2)
  · exact (normB 0 2 7).symm.trans (b0c2s2)
  · exact (normB 0 2 8).symm.trans (b0c2s0)
  · exact (normB 0 2 9).symm.trans (b0c2s0)
  · exact (normB 0 2 10).symm.trans (b0c2s2)
  · exact (normB 0 2 11).symm.trans (b0c2s2)
  · exact (normB 0 2 12).symm.trans (b0c2s0)
  · exact (normB 0 2 13).symm.trans (b0c2s0)
  · exact (normB 0 2 14).symm.trans (b0c2s2)
  · exact (normB 0 2 15).symm.trans (b0c2s2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_3 : checkA 0 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c3s0 : checkB 0 3 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c3s1 : checkB 0 3 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c3s2 : checkB 0 3 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c3s3 : checkB 0 3 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_3 : ∀q : CM,checkB 0 3 q=true := by
  intro q;fin_cases q
  · exact (normB 0 3 0).symm.trans (b0c3s0)
  · exact (normB 0 3 1).symm.trans (b0c3s1)
  · exact (normB 0 3 2).symm.trans (b0c3s2)
  · exact (normB 0 3 3).symm.trans (b0c3s3)
  · exact (normB 0 3 4).symm.trans (b0c3s0)
  · exact (normB 0 3 5).symm.trans (b0c3s1)
  · exact (normB 0 3 6).symm.trans (b0c3s2)
  · exact (normB 0 3 7).symm.trans (b0c3s3)
  · exact (normB 0 3 8).symm.trans (b0c3s0)
  · exact (normB 0 3 9).symm.trans (b0c3s1)
  · exact (normB 0 3 10).symm.trans (b0c3s2)
  · exact (normB 0 3 11).symm.trans (b0c3s3)
  · exact (normB 0 3 12).symm.trans (b0c3s0)
  · exact (normB 0 3 13).symm.trans (b0c3s1)
  · exact (normB 0 3 14).symm.trans (b0c3s2)
  · exact (normB 0 3 15).symm.trans (b0c3s3)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_4 : checkA 0 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c4s0 : checkB 0 4 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c4s4 : checkB 0 4 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_4 : ∀q : CM,checkB 0 4 q=true := by
  intro q;fin_cases q
  · exact (normB 0 4 0).symm.trans (b0c4s0)
  · exact (normB 0 4 1).symm.trans (b0c4s0)
  · exact (normB 0 4 2).symm.trans (b0c4s0)
  · exact (normB 0 4 3).symm.trans (b0c4s0)
  · exact (normB 0 4 4).symm.trans (b0c4s4)
  · exact (normB 0 4 5).symm.trans (b0c4s4)
  · exact (normB 0 4 6).symm.trans (b0c4s4)
  · exact (normB 0 4 7).symm.trans (b0c4s4)
  · exact (normB 0 4 8).symm.trans (b0c4s0)
  · exact (normB 0 4 9).symm.trans (b0c4s0)
  · exact (normB 0 4 10).symm.trans (b0c4s0)
  · exact (normB 0 4 11).symm.trans (b0c4s0)
  · exact (normB 0 4 12).symm.trans (b0c4s4)
  · exact (normB 0 4 13).symm.trans (b0c4s4)
  · exact (normB 0 4 14).symm.trans (b0c4s4)
  · exact (normB 0 4 15).symm.trans (b0c4s4)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_5 : checkA 0 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c5s0 : checkB 0 5 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c5s1 : checkB 0 5 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c5s4 : checkB 0 5 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c5s5 : checkB 0 5 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_5 : ∀q : CM,checkB 0 5 q=true := by
  intro q;fin_cases q
  · exact (normB 0 5 0).symm.trans (b0c5s0)
  · exact (normB 0 5 1).symm.trans (b0c5s1)
  · exact (normB 0 5 2).symm.trans (b0c5s0)
  · exact (normB 0 5 3).symm.trans (b0c5s1)
  · exact (normB 0 5 4).symm.trans (b0c5s4)
  · exact (normB 0 5 5).symm.trans (b0c5s5)
  · exact (normB 0 5 6).symm.trans (b0c5s4)
  · exact (normB 0 5 7).symm.trans (b0c5s5)
  · exact (normB 0 5 8).symm.trans (b0c5s0)
  · exact (normB 0 5 9).symm.trans (b0c5s1)
  · exact (normB 0 5 10).symm.trans (b0c5s0)
  · exact (normB 0 5 11).symm.trans (b0c5s1)
  · exact (normB 0 5 12).symm.trans (b0c5s4)
  · exact (normB 0 5 13).symm.trans (b0c5s5)
  · exact (normB 0 5 14).symm.trans (b0c5s4)
  · exact (normB 0 5 15).symm.trans (b0c5s5)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_6 : checkA 0 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c6s0 : checkB 0 6 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c6s2 : checkB 0 6 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c6s4 : checkB 0 6 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c6s6 : checkB 0 6 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_6 : ∀q : CM,checkB 0 6 q=true := by
  intro q;fin_cases q
  · exact (normB 0 6 0).symm.trans (b0c6s0)
  · exact (normB 0 6 1).symm.trans (b0c6s0)
  · exact (normB 0 6 2).symm.trans (b0c6s2)
  · exact (normB 0 6 3).symm.trans (b0c6s2)
  · exact (normB 0 6 4).symm.trans (b0c6s4)
  · exact (normB 0 6 5).symm.trans (b0c6s4)
  · exact (normB 0 6 6).symm.trans (b0c6s6)
  · exact (normB 0 6 7).symm.trans (b0c6s6)
  · exact (normB 0 6 8).symm.trans (b0c6s0)
  · exact (normB 0 6 9).symm.trans (b0c6s0)
  · exact (normB 0 6 10).symm.trans (b0c6s2)
  · exact (normB 0 6 11).symm.trans (b0c6s2)
  · exact (normB 0 6 12).symm.trans (b0c6s4)
  · exact (normB 0 6 13).symm.trans (b0c6s4)
  · exact (normB 0 6 14).symm.trans (b0c6s6)
  · exact (normB 0 6 15).symm.trans (b0c6s6)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_7 : checkA 0 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c7s0 : checkB 0 7 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c7s1 : checkB 0 7 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c7s2 : checkB 0 7 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c7s3 : checkB 0 7 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c7s4 : checkB 0 7 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c7s5 : checkB 0 7 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c7s6 : checkB 0 7 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c7s7 : checkB 0 7 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_7 : ∀q : CM,checkB 0 7 q=true := by
  intro q;fin_cases q
  · exact (normB 0 7 0).symm.trans (b0c7s0)
  · exact (normB 0 7 1).symm.trans (b0c7s1)
  · exact (normB 0 7 2).symm.trans (b0c7s2)
  · exact (normB 0 7 3).symm.trans (b0c7s3)
  · exact (normB 0 7 4).symm.trans (b0c7s4)
  · exact (normB 0 7 5).symm.trans (b0c7s5)
  · exact (normB 0 7 6).symm.trans (b0c7s6)
  · exact (normB 0 7 7).symm.trans (b0c7s7)
  · exact (normB 0 7 8).symm.trans (b0c7s0)
  · exact (normB 0 7 9).symm.trans (b0c7s1)
  · exact (normB 0 7 10).symm.trans (b0c7s2)
  · exact (normB 0 7 11).symm.trans (b0c7s3)
  · exact (normB 0 7 12).symm.trans (b0c7s4)
  · exact (normB 0 7 13).symm.trans (b0c7s5)
  · exact (normB 0 7 14).symm.trans (b0c7s6)
  · exact (normB 0 7 15).symm.trans (b0c7s7)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_8 : checkA 0 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c8s0 : checkB 0 8 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c8s8 : checkB 0 8 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_8 : ∀q : CM,checkB 0 8 q=true := by
  intro q;fin_cases q
  · exact (normB 0 8 0).symm.trans (b0c8s0)
  · exact (normB 0 8 1).symm.trans (b0c8s0)
  · exact (normB 0 8 2).symm.trans (b0c8s0)
  · exact (normB 0 8 3).symm.trans (b0c8s0)
  · exact (normB 0 8 4).symm.trans (b0c8s0)
  · exact (normB 0 8 5).symm.trans (b0c8s0)
  · exact (normB 0 8 6).symm.trans (b0c8s0)
  · exact (normB 0 8 7).symm.trans (b0c8s0)
  · exact (normB 0 8 8).symm.trans (b0c8s8)
  · exact (normB 0 8 9).symm.trans (b0c8s8)
  · exact (normB 0 8 10).symm.trans (b0c8s8)
  · exact (normB 0 8 11).symm.trans (b0c8s8)
  · exact (normB 0 8 12).symm.trans (b0c8s8)
  · exact (normB 0 8 13).symm.trans (b0c8s8)
  · exact (normB 0 8 14).symm.trans (b0c8s8)
  · exact (normB 0 8 15).symm.trans (b0c8s8)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_9 : checkA 0 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c9s0 : checkB 0 9 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c9s1 : checkB 0 9 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c9s8 : checkB 0 9 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c9s9 : checkB 0 9 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_9 : ∀q : CM,checkB 0 9 q=true := by
  intro q;fin_cases q
  · exact (normB 0 9 0).symm.trans (b0c9s0)
  · exact (normB 0 9 1).symm.trans (b0c9s1)
  · exact (normB 0 9 2).symm.trans (b0c9s0)
  · exact (normB 0 9 3).symm.trans (b0c9s1)
  · exact (normB 0 9 4).symm.trans (b0c9s0)
  · exact (normB 0 9 5).symm.trans (b0c9s1)
  · exact (normB 0 9 6).symm.trans (b0c9s0)
  · exact (normB 0 9 7).symm.trans (b0c9s1)
  · exact (normB 0 9 8).symm.trans (b0c9s8)
  · exact (normB 0 9 9).symm.trans (b0c9s9)
  · exact (normB 0 9 10).symm.trans (b0c9s8)
  · exact (normB 0 9 11).symm.trans (b0c9s9)
  · exact (normB 0 9 12).symm.trans (b0c9s8)
  · exact (normB 0 9 13).symm.trans (b0c9s9)
  · exact (normB 0 9 14).symm.trans (b0c9s8)
  · exact (normB 0 9 15).symm.trans (b0c9s9)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_10 : checkA 0 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c10s0 : checkB 0 10 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c10s2 : checkB 0 10 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c10s8 : checkB 0 10 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c10s10 : checkB 0 10 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_10 : ∀q : CM,checkB 0 10 q=true := by
  intro q;fin_cases q
  · exact (normB 0 10 0).symm.trans (b0c10s0)
  · exact (normB 0 10 1).symm.trans (b0c10s0)
  · exact (normB 0 10 2).symm.trans (b0c10s2)
  · exact (normB 0 10 3).symm.trans (b0c10s2)
  · exact (normB 0 10 4).symm.trans (b0c10s0)
  · exact (normB 0 10 5).symm.trans (b0c10s0)
  · exact (normB 0 10 6).symm.trans (b0c10s2)
  · exact (normB 0 10 7).symm.trans (b0c10s2)
  · exact (normB 0 10 8).symm.trans (b0c10s8)
  · exact (normB 0 10 9).symm.trans (b0c10s8)
  · exact (normB 0 10 10).symm.trans (b0c10s10)
  · exact (normB 0 10 11).symm.trans (b0c10s10)
  · exact (normB 0 10 12).symm.trans (b0c10s8)
  · exact (normB 0 10 13).symm.trans (b0c10s8)
  · exact (normB 0 10 14).symm.trans (b0c10s10)
  · exact (normB 0 10 15).symm.trans (b0c10s10)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_11 : checkA 0 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c11s0 : checkB 0 11 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c11s1 : checkB 0 11 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c11s2 : checkB 0 11 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c11s3 : checkB 0 11 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c11s8 : checkB 0 11 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c11s9 : checkB 0 11 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c11s10 : checkB 0 11 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c11s11 : checkB 0 11 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_11 : ∀q : CM,checkB 0 11 q=true := by
  intro q;fin_cases q
  · exact (normB 0 11 0).symm.trans (b0c11s0)
  · exact (normB 0 11 1).symm.trans (b0c11s1)
  · exact (normB 0 11 2).symm.trans (b0c11s2)
  · exact (normB 0 11 3).symm.trans (b0c11s3)
  · exact (normB 0 11 4).symm.trans (b0c11s0)
  · exact (normB 0 11 5).symm.trans (b0c11s1)
  · exact (normB 0 11 6).symm.trans (b0c11s2)
  · exact (normB 0 11 7).symm.trans (b0c11s3)
  · exact (normB 0 11 8).symm.trans (b0c11s8)
  · exact (normB 0 11 9).symm.trans (b0c11s9)
  · exact (normB 0 11 10).symm.trans (b0c11s10)
  · exact (normB 0 11 11).symm.trans (b0c11s11)
  · exact (normB 0 11 12).symm.trans (b0c11s8)
  · exact (normB 0 11 13).symm.trans (b0c11s9)
  · exact (normB 0 11 14).symm.trans (b0c11s10)
  · exact (normB 0 11 15).symm.trans (b0c11s11)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_12 : checkA 0 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c12s0 : checkB 0 12 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c12s4 : checkB 0 12 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c12s8 : checkB 0 12 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c12s12 : checkB 0 12 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_12 : ∀q : CM,checkB 0 12 q=true := by
  intro q;fin_cases q
  · exact (normB 0 12 0).symm.trans (b0c12s0)
  · exact (normB 0 12 1).symm.trans (b0c12s0)
  · exact (normB 0 12 2).symm.trans (b0c12s0)
  · exact (normB 0 12 3).symm.trans (b0c12s0)
  · exact (normB 0 12 4).symm.trans (b0c12s4)
  · exact (normB 0 12 5).symm.trans (b0c12s4)
  · exact (normB 0 12 6).symm.trans (b0c12s4)
  · exact (normB 0 12 7).symm.trans (b0c12s4)
  · exact (normB 0 12 8).symm.trans (b0c12s8)
  · exact (normB 0 12 9).symm.trans (b0c12s8)
  · exact (normB 0 12 10).symm.trans (b0c12s8)
  · exact (normB 0 12 11).symm.trans (b0c12s8)
  · exact (normB 0 12 12).symm.trans (b0c12s12)
  · exact (normB 0 12 13).symm.trans (b0c12s12)
  · exact (normB 0 12 14).symm.trans (b0c12s12)
  · exact (normB 0 12 15).symm.trans (b0c12s12)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_13 : checkA 0 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c13s0 : checkB 0 13 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c13s1 : checkB 0 13 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c13s4 : checkB 0 13 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c13s5 : checkB 0 13 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c13s8 : checkB 0 13 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c13s9 : checkB 0 13 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c13s12 : checkB 0 13 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c13s13 : checkB 0 13 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_13 : ∀q : CM,checkB 0 13 q=true := by
  intro q;fin_cases q
  · exact (normB 0 13 0).symm.trans (b0c13s0)
  · exact (normB 0 13 1).symm.trans (b0c13s1)
  · exact (normB 0 13 2).symm.trans (b0c13s0)
  · exact (normB 0 13 3).symm.trans (b0c13s1)
  · exact (normB 0 13 4).symm.trans (b0c13s4)
  · exact (normB 0 13 5).symm.trans (b0c13s5)
  · exact (normB 0 13 6).symm.trans (b0c13s4)
  · exact (normB 0 13 7).symm.trans (b0c13s5)
  · exact (normB 0 13 8).symm.trans (b0c13s8)
  · exact (normB 0 13 9).symm.trans (b0c13s9)
  · exact (normB 0 13 10).symm.trans (b0c13s8)
  · exact (normB 0 13 11).symm.trans (b0c13s9)
  · exact (normB 0 13 12).symm.trans (b0c13s12)
  · exact (normB 0 13 13).symm.trans (b0c13s13)
  · exact (normB 0 13 14).symm.trans (b0c13s12)
  · exact (normB 0 13 15).symm.trans (b0c13s13)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_14 : checkA 0 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c14s0 : checkB 0 14 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c14s2 : checkB 0 14 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c14s4 : checkB 0 14 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c14s6 : checkB 0 14 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c14s8 : checkB 0 14 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c14s10 : checkB 0 14 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c14s12 : checkB 0 14 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c14s14 : checkB 0 14 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_14 : ∀q : CM,checkB 0 14 q=true := by
  intro q;fin_cases q
  · exact (normB 0 14 0).symm.trans (b0c14s0)
  · exact (normB 0 14 1).symm.trans (b0c14s0)
  · exact (normB 0 14 2).symm.trans (b0c14s2)
  · exact (normB 0 14 3).symm.trans (b0c14s2)
  · exact (normB 0 14 4).symm.trans (b0c14s4)
  · exact (normB 0 14 5).symm.trans (b0c14s4)
  · exact (normB 0 14 6).symm.trans (b0c14s6)
  · exact (normB 0 14 7).symm.trans (b0c14s6)
  · exact (normB 0 14 8).symm.trans (b0c14s8)
  · exact (normB 0 14 9).symm.trans (b0c14s8)
  · exact (normB 0 14 10).symm.trans (b0c14s10)
  · exact (normB 0 14 11).symm.trans (b0c14s10)
  · exact (normB 0 14 12).symm.trans (b0c14s12)
  · exact (normB 0 14 13).symm.trans (b0c14s12)
  · exact (normB 0 14 14).symm.trans (b0c14s14)
  · exact (normB 0 14 15).symm.trans (b0c14s14)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_0_15 : checkA 0 15=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s0 : checkB 0 15 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s1 : checkB 0 15 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s2 : checkB 0 15 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s3 : checkB 0 15 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s4 : checkB 0 15 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s5 : checkB 0 15 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s6 : checkB 0 15 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s7 : checkB 0 15 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s8 : checkB 0 15 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s9 : checkB 0 15 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s10 : checkB 0 15 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s11 : checkB 0 15 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s12 : checkB 0 15 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s13 : checkB 0 15 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s14 : checkB 0 15 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b0c15s15 : checkB 0 15 15=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_0_15 : ∀q : CM,checkB 0 15 q=true := by
  intro q;fin_cases q
  · exact (normB 0 15 0).symm.trans (b0c15s0)
  · exact (normB 0 15 1).symm.trans (b0c15s1)
  · exact (normB 0 15 2).symm.trans (b0c15s2)
  · exact (normB 0 15 3).symm.trans (b0c15s3)
  · exact (normB 0 15 4).symm.trans (b0c15s4)
  · exact (normB 0 15 5).symm.trans (b0c15s5)
  · exact (normB 0 15 6).symm.trans (b0c15s6)
  · exact (normB 0 15 7).symm.trans (b0c15s7)
  · exact (normB 0 15 8).symm.trans (b0c15s8)
  · exact (normB 0 15 9).symm.trans (b0c15s9)
  · exact (normB 0 15 10).symm.trans (b0c15s10)
  · exact (normB 0 15 11).symm.trans (b0c15s11)
  · exact (normB 0 15 12).symm.trans (b0c15s12)
  · exact (normB 0 15 13).symm.trans (b0c15s13)
  · exact (normB 0 15 14).symm.trans (b0c15s14)
  · exact (normB 0 15 15).symm.trans (b0c15s15)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_0 : checkA 1 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c0s0 : checkB 1 0 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_0 : ∀q : CM,checkB 1 0 q=true := by
  intro q;fin_cases q
  · exact (normB 1 0 0).symm.trans (b1c0s0)
  · exact (normB 1 0 1).symm.trans (b1c0s0)
  · exact (normB 1 0 2).symm.trans (b1c0s0)
  · exact (normB 1 0 3).symm.trans (b1c0s0)
  · exact (normB 1 0 4).symm.trans (b1c0s0)
  · exact (normB 1 0 5).symm.trans (b1c0s0)
  · exact (normB 1 0 6).symm.trans (b1c0s0)
  · exact (normB 1 0 7).symm.trans (b1c0s0)
  · exact (normB 1 0 8).symm.trans (b1c0s0)
  · exact (normB 1 0 9).symm.trans (b1c0s0)
  · exact (normB 1 0 10).symm.trans (b1c0s0)
  · exact (normB 1 0 11).symm.trans (b1c0s0)
  · exact (normB 1 0 12).symm.trans (b1c0s0)
  · exact (normB 1 0 13).symm.trans (b1c0s0)
  · exact (normB 1 0 14).symm.trans (b1c0s0)
  · exact (normB 1 0 15).symm.trans (b1c0s0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_1 : checkA 1 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c1s0 : checkB 1 1 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c1s1 : checkB 1 1 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_1 : ∀q : CM,checkB 1 1 q=true := by
  intro q;fin_cases q
  · exact (normB 1 1 0).symm.trans (b1c1s0)
  · exact (normB 1 1 1).symm.trans (b1c1s1)
  · exact (normB 1 1 2).symm.trans (b1c1s0)
  · exact (normB 1 1 3).symm.trans (b1c1s1)
  · exact (normB 1 1 4).symm.trans (b1c1s0)
  · exact (normB 1 1 5).symm.trans (b1c1s1)
  · exact (normB 1 1 6).symm.trans (b1c1s0)
  · exact (normB 1 1 7).symm.trans (b1c1s1)
  · exact (normB 1 1 8).symm.trans (b1c1s0)
  · exact (normB 1 1 9).symm.trans (b1c1s1)
  · exact (normB 1 1 10).symm.trans (b1c1s0)
  · exact (normB 1 1 11).symm.trans (b1c1s1)
  · exact (normB 1 1 12).symm.trans (b1c1s0)
  · exact (normB 1 1 13).symm.trans (b1c1s1)
  · exact (normB 1 1 14).symm.trans (b1c1s0)
  · exact (normB 1 1 15).symm.trans (b1c1s1)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_2 : checkA 1 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c2s0 : checkB 1 2 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c2s2 : checkB 1 2 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_2 : ∀q : CM,checkB 1 2 q=true := by
  intro q;fin_cases q
  · exact (normB 1 2 0).symm.trans (b1c2s0)
  · exact (normB 1 2 1).symm.trans (b1c2s0)
  · exact (normB 1 2 2).symm.trans (b1c2s2)
  · exact (normB 1 2 3).symm.trans (b1c2s2)
  · exact (normB 1 2 4).symm.trans (b1c2s0)
  · exact (normB 1 2 5).symm.trans (b1c2s0)
  · exact (normB 1 2 6).symm.trans (b1c2s2)
  · exact (normB 1 2 7).symm.trans (b1c2s2)
  · exact (normB 1 2 8).symm.trans (b1c2s0)
  · exact (normB 1 2 9).symm.trans (b1c2s0)
  · exact (normB 1 2 10).symm.trans (b1c2s2)
  · exact (normB 1 2 11).symm.trans (b1c2s2)
  · exact (normB 1 2 12).symm.trans (b1c2s0)
  · exact (normB 1 2 13).symm.trans (b1c2s0)
  · exact (normB 1 2 14).symm.trans (b1c2s2)
  · exact (normB 1 2 15).symm.trans (b1c2s2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_3 : checkA 1 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c3s0 : checkB 1 3 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c3s1 : checkB 1 3 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c3s2 : checkB 1 3 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c3s3 : checkB 1 3 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_3 : ∀q : CM,checkB 1 3 q=true := by
  intro q;fin_cases q
  · exact (normB 1 3 0).symm.trans (b1c3s0)
  · exact (normB 1 3 1).symm.trans (b1c3s1)
  · exact (normB 1 3 2).symm.trans (b1c3s2)
  · exact (normB 1 3 3).symm.trans (b1c3s3)
  · exact (normB 1 3 4).symm.trans (b1c3s0)
  · exact (normB 1 3 5).symm.trans (b1c3s1)
  · exact (normB 1 3 6).symm.trans (b1c3s2)
  · exact (normB 1 3 7).symm.trans (b1c3s3)
  · exact (normB 1 3 8).symm.trans (b1c3s0)
  · exact (normB 1 3 9).symm.trans (b1c3s1)
  · exact (normB 1 3 10).symm.trans (b1c3s2)
  · exact (normB 1 3 11).symm.trans (b1c3s3)
  · exact (normB 1 3 12).symm.trans (b1c3s0)
  · exact (normB 1 3 13).symm.trans (b1c3s1)
  · exact (normB 1 3 14).symm.trans (b1c3s2)
  · exact (normB 1 3 15).symm.trans (b1c3s3)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_4 : checkA 1 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c4s0 : checkB 1 4 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c4s4 : checkB 1 4 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_4 : ∀q : CM,checkB 1 4 q=true := by
  intro q;fin_cases q
  · exact (normB 1 4 0).symm.trans (b1c4s0)
  · exact (normB 1 4 1).symm.trans (b1c4s0)
  · exact (normB 1 4 2).symm.trans (b1c4s0)
  · exact (normB 1 4 3).symm.trans (b1c4s0)
  · exact (normB 1 4 4).symm.trans (b1c4s4)
  · exact (normB 1 4 5).symm.trans (b1c4s4)
  · exact (normB 1 4 6).symm.trans (b1c4s4)
  · exact (normB 1 4 7).symm.trans (b1c4s4)
  · exact (normB 1 4 8).symm.trans (b1c4s0)
  · exact (normB 1 4 9).symm.trans (b1c4s0)
  · exact (normB 1 4 10).symm.trans (b1c4s0)
  · exact (normB 1 4 11).symm.trans (b1c4s0)
  · exact (normB 1 4 12).symm.trans (b1c4s4)
  · exact (normB 1 4 13).symm.trans (b1c4s4)
  · exact (normB 1 4 14).symm.trans (b1c4s4)
  · exact (normB 1 4 15).symm.trans (b1c4s4)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_5 : checkA 1 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c5s0 : checkB 1 5 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c5s1 : checkB 1 5 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c5s4 : checkB 1 5 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c5s5 : checkB 1 5 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_5 : ∀q : CM,checkB 1 5 q=true := by
  intro q;fin_cases q
  · exact (normB 1 5 0).symm.trans (b1c5s0)
  · exact (normB 1 5 1).symm.trans (b1c5s1)
  · exact (normB 1 5 2).symm.trans (b1c5s0)
  · exact (normB 1 5 3).symm.trans (b1c5s1)
  · exact (normB 1 5 4).symm.trans (b1c5s4)
  · exact (normB 1 5 5).symm.trans (b1c5s5)
  · exact (normB 1 5 6).symm.trans (b1c5s4)
  · exact (normB 1 5 7).symm.trans (b1c5s5)
  · exact (normB 1 5 8).symm.trans (b1c5s0)
  · exact (normB 1 5 9).symm.trans (b1c5s1)
  · exact (normB 1 5 10).symm.trans (b1c5s0)
  · exact (normB 1 5 11).symm.trans (b1c5s1)
  · exact (normB 1 5 12).symm.trans (b1c5s4)
  · exact (normB 1 5 13).symm.trans (b1c5s5)
  · exact (normB 1 5 14).symm.trans (b1c5s4)
  · exact (normB 1 5 15).symm.trans (b1c5s5)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_6 : checkA 1 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c6s0 : checkB 1 6 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c6s2 : checkB 1 6 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c6s4 : checkB 1 6 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c6s6 : checkB 1 6 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_6 : ∀q : CM,checkB 1 6 q=true := by
  intro q;fin_cases q
  · exact (normB 1 6 0).symm.trans (b1c6s0)
  · exact (normB 1 6 1).symm.trans (b1c6s0)
  · exact (normB 1 6 2).symm.trans (b1c6s2)
  · exact (normB 1 6 3).symm.trans (b1c6s2)
  · exact (normB 1 6 4).symm.trans (b1c6s4)
  · exact (normB 1 6 5).symm.trans (b1c6s4)
  · exact (normB 1 6 6).symm.trans (b1c6s6)
  · exact (normB 1 6 7).symm.trans (b1c6s6)
  · exact (normB 1 6 8).symm.trans (b1c6s0)
  · exact (normB 1 6 9).symm.trans (b1c6s0)
  · exact (normB 1 6 10).symm.trans (b1c6s2)
  · exact (normB 1 6 11).symm.trans (b1c6s2)
  · exact (normB 1 6 12).symm.trans (b1c6s4)
  · exact (normB 1 6 13).symm.trans (b1c6s4)
  · exact (normB 1 6 14).symm.trans (b1c6s6)
  · exact (normB 1 6 15).symm.trans (b1c6s6)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_7 : checkA 1 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c7s0 : checkB 1 7 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c7s1 : checkB 1 7 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c7s2 : checkB 1 7 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c7s3 : checkB 1 7 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c7s4 : checkB 1 7 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c7s5 : checkB 1 7 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c7s6 : checkB 1 7 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c7s7 : checkB 1 7 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_7 : ∀q : CM,checkB 1 7 q=true := by
  intro q;fin_cases q
  · exact (normB 1 7 0).symm.trans (b1c7s0)
  · exact (normB 1 7 1).symm.trans (b1c7s1)
  · exact (normB 1 7 2).symm.trans (b1c7s2)
  · exact (normB 1 7 3).symm.trans (b1c7s3)
  · exact (normB 1 7 4).symm.trans (b1c7s4)
  · exact (normB 1 7 5).symm.trans (b1c7s5)
  · exact (normB 1 7 6).symm.trans (b1c7s6)
  · exact (normB 1 7 7).symm.trans (b1c7s7)
  · exact (normB 1 7 8).symm.trans (b1c7s0)
  · exact (normB 1 7 9).symm.trans (b1c7s1)
  · exact (normB 1 7 10).symm.trans (b1c7s2)
  · exact (normB 1 7 11).symm.trans (b1c7s3)
  · exact (normB 1 7 12).symm.trans (b1c7s4)
  · exact (normB 1 7 13).symm.trans (b1c7s5)
  · exact (normB 1 7 14).symm.trans (b1c7s6)
  · exact (normB 1 7 15).symm.trans (b1c7s7)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_8 : checkA 1 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c8s0 : checkB 1 8 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c8s8 : checkB 1 8 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_8 : ∀q : CM,checkB 1 8 q=true := by
  intro q;fin_cases q
  · exact (normB 1 8 0).symm.trans (b1c8s0)
  · exact (normB 1 8 1).symm.trans (b1c8s0)
  · exact (normB 1 8 2).symm.trans (b1c8s0)
  · exact (normB 1 8 3).symm.trans (b1c8s0)
  · exact (normB 1 8 4).symm.trans (b1c8s0)
  · exact (normB 1 8 5).symm.trans (b1c8s0)
  · exact (normB 1 8 6).symm.trans (b1c8s0)
  · exact (normB 1 8 7).symm.trans (b1c8s0)
  · exact (normB 1 8 8).symm.trans (b1c8s8)
  · exact (normB 1 8 9).symm.trans (b1c8s8)
  · exact (normB 1 8 10).symm.trans (b1c8s8)
  · exact (normB 1 8 11).symm.trans (b1c8s8)
  · exact (normB 1 8 12).symm.trans (b1c8s8)
  · exact (normB 1 8 13).symm.trans (b1c8s8)
  · exact (normB 1 8 14).symm.trans (b1c8s8)
  · exact (normB 1 8 15).symm.trans (b1c8s8)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_9 : checkA 1 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c9s0 : checkB 1 9 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c9s1 : checkB 1 9 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c9s8 : checkB 1 9 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c9s9 : checkB 1 9 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_9 : ∀q : CM,checkB 1 9 q=true := by
  intro q;fin_cases q
  · exact (normB 1 9 0).symm.trans (b1c9s0)
  · exact (normB 1 9 1).symm.trans (b1c9s1)
  · exact (normB 1 9 2).symm.trans (b1c9s0)
  · exact (normB 1 9 3).symm.trans (b1c9s1)
  · exact (normB 1 9 4).symm.trans (b1c9s0)
  · exact (normB 1 9 5).symm.trans (b1c9s1)
  · exact (normB 1 9 6).symm.trans (b1c9s0)
  · exact (normB 1 9 7).symm.trans (b1c9s1)
  · exact (normB 1 9 8).symm.trans (b1c9s8)
  · exact (normB 1 9 9).symm.trans (b1c9s9)
  · exact (normB 1 9 10).symm.trans (b1c9s8)
  · exact (normB 1 9 11).symm.trans (b1c9s9)
  · exact (normB 1 9 12).symm.trans (b1c9s8)
  · exact (normB 1 9 13).symm.trans (b1c9s9)
  · exact (normB 1 9 14).symm.trans (b1c9s8)
  · exact (normB 1 9 15).symm.trans (b1c9s9)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_10 : checkA 1 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c10s0 : checkB 1 10 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c10s2 : checkB 1 10 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c10s8 : checkB 1 10 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c10s10 : checkB 1 10 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_10 : ∀q : CM,checkB 1 10 q=true := by
  intro q;fin_cases q
  · exact (normB 1 10 0).symm.trans (b1c10s0)
  · exact (normB 1 10 1).symm.trans (b1c10s0)
  · exact (normB 1 10 2).symm.trans (b1c10s2)
  · exact (normB 1 10 3).symm.trans (b1c10s2)
  · exact (normB 1 10 4).symm.trans (b1c10s0)
  · exact (normB 1 10 5).symm.trans (b1c10s0)
  · exact (normB 1 10 6).symm.trans (b1c10s2)
  · exact (normB 1 10 7).symm.trans (b1c10s2)
  · exact (normB 1 10 8).symm.trans (b1c10s8)
  · exact (normB 1 10 9).symm.trans (b1c10s8)
  · exact (normB 1 10 10).symm.trans (b1c10s10)
  · exact (normB 1 10 11).symm.trans (b1c10s10)
  · exact (normB 1 10 12).symm.trans (b1c10s8)
  · exact (normB 1 10 13).symm.trans (b1c10s8)
  · exact (normB 1 10 14).symm.trans (b1c10s10)
  · exact (normB 1 10 15).symm.trans (b1c10s10)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_11 : checkA 1 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c11s0 : checkB 1 11 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c11s1 : checkB 1 11 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c11s2 : checkB 1 11 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c11s3 : checkB 1 11 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c11s8 : checkB 1 11 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c11s9 : checkB 1 11 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c11s10 : checkB 1 11 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c11s11 : checkB 1 11 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_11 : ∀q : CM,checkB 1 11 q=true := by
  intro q;fin_cases q
  · exact (normB 1 11 0).symm.trans (b1c11s0)
  · exact (normB 1 11 1).symm.trans (b1c11s1)
  · exact (normB 1 11 2).symm.trans (b1c11s2)
  · exact (normB 1 11 3).symm.trans (b1c11s3)
  · exact (normB 1 11 4).symm.trans (b1c11s0)
  · exact (normB 1 11 5).symm.trans (b1c11s1)
  · exact (normB 1 11 6).symm.trans (b1c11s2)
  · exact (normB 1 11 7).symm.trans (b1c11s3)
  · exact (normB 1 11 8).symm.trans (b1c11s8)
  · exact (normB 1 11 9).symm.trans (b1c11s9)
  · exact (normB 1 11 10).symm.trans (b1c11s10)
  · exact (normB 1 11 11).symm.trans (b1c11s11)
  · exact (normB 1 11 12).symm.trans (b1c11s8)
  · exact (normB 1 11 13).symm.trans (b1c11s9)
  · exact (normB 1 11 14).symm.trans (b1c11s10)
  · exact (normB 1 11 15).symm.trans (b1c11s11)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_12 : checkA 1 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c12s0 : checkB 1 12 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c12s4 : checkB 1 12 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c12s8 : checkB 1 12 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c12s12 : checkB 1 12 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_12 : ∀q : CM,checkB 1 12 q=true := by
  intro q;fin_cases q
  · exact (normB 1 12 0).symm.trans (b1c12s0)
  · exact (normB 1 12 1).symm.trans (b1c12s0)
  · exact (normB 1 12 2).symm.trans (b1c12s0)
  · exact (normB 1 12 3).symm.trans (b1c12s0)
  · exact (normB 1 12 4).symm.trans (b1c12s4)
  · exact (normB 1 12 5).symm.trans (b1c12s4)
  · exact (normB 1 12 6).symm.trans (b1c12s4)
  · exact (normB 1 12 7).symm.trans (b1c12s4)
  · exact (normB 1 12 8).symm.trans (b1c12s8)
  · exact (normB 1 12 9).symm.trans (b1c12s8)
  · exact (normB 1 12 10).symm.trans (b1c12s8)
  · exact (normB 1 12 11).symm.trans (b1c12s8)
  · exact (normB 1 12 12).symm.trans (b1c12s12)
  · exact (normB 1 12 13).symm.trans (b1c12s12)
  · exact (normB 1 12 14).symm.trans (b1c12s12)
  · exact (normB 1 12 15).symm.trans (b1c12s12)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_13 : checkA 1 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c13s0 : checkB 1 13 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c13s1 : checkB 1 13 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c13s4 : checkB 1 13 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c13s5 : checkB 1 13 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c13s8 : checkB 1 13 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c13s9 : checkB 1 13 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c13s12 : checkB 1 13 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c13s13 : checkB 1 13 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_13 : ∀q : CM,checkB 1 13 q=true := by
  intro q;fin_cases q
  · exact (normB 1 13 0).symm.trans (b1c13s0)
  · exact (normB 1 13 1).symm.trans (b1c13s1)
  · exact (normB 1 13 2).symm.trans (b1c13s0)
  · exact (normB 1 13 3).symm.trans (b1c13s1)
  · exact (normB 1 13 4).symm.trans (b1c13s4)
  · exact (normB 1 13 5).symm.trans (b1c13s5)
  · exact (normB 1 13 6).symm.trans (b1c13s4)
  · exact (normB 1 13 7).symm.trans (b1c13s5)
  · exact (normB 1 13 8).symm.trans (b1c13s8)
  · exact (normB 1 13 9).symm.trans (b1c13s9)
  · exact (normB 1 13 10).symm.trans (b1c13s8)
  · exact (normB 1 13 11).symm.trans (b1c13s9)
  · exact (normB 1 13 12).symm.trans (b1c13s12)
  · exact (normB 1 13 13).symm.trans (b1c13s13)
  · exact (normB 1 13 14).symm.trans (b1c13s12)
  · exact (normB 1 13 15).symm.trans (b1c13s13)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_14 : checkA 1 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c14s0 : checkB 1 14 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c14s2 : checkB 1 14 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c14s4 : checkB 1 14 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c14s6 : checkB 1 14 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c14s8 : checkB 1 14 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c14s10 : checkB 1 14 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c14s12 : checkB 1 14 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c14s14 : checkB 1 14 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_14 : ∀q : CM,checkB 1 14 q=true := by
  intro q;fin_cases q
  · exact (normB 1 14 0).symm.trans (b1c14s0)
  · exact (normB 1 14 1).symm.trans (b1c14s0)
  · exact (normB 1 14 2).symm.trans (b1c14s2)
  · exact (normB 1 14 3).symm.trans (b1c14s2)
  · exact (normB 1 14 4).symm.trans (b1c14s4)
  · exact (normB 1 14 5).symm.trans (b1c14s4)
  · exact (normB 1 14 6).symm.trans (b1c14s6)
  · exact (normB 1 14 7).symm.trans (b1c14s6)
  · exact (normB 1 14 8).symm.trans (b1c14s8)
  · exact (normB 1 14 9).symm.trans (b1c14s8)
  · exact (normB 1 14 10).symm.trans (b1c14s10)
  · exact (normB 1 14 11).symm.trans (b1c14s10)
  · exact (normB 1 14 12).symm.trans (b1c14s12)
  · exact (normB 1 14 13).symm.trans (b1c14s12)
  · exact (normB 1 14 14).symm.trans (b1c14s14)
  · exact (normB 1 14 15).symm.trans (b1c14s14)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_1_15 : checkA 1 15=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s0 : checkB 1 15 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s1 : checkB 1 15 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s2 : checkB 1 15 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s3 : checkB 1 15 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s4 : checkB 1 15 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s5 : checkB 1 15 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s6 : checkB 1 15 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s7 : checkB 1 15 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s8 : checkB 1 15 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s9 : checkB 1 15 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s10 : checkB 1 15 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s11 : checkB 1 15 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s12 : checkB 1 15 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s13 : checkB 1 15 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s14 : checkB 1 15 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b1c15s15 : checkB 1 15 15=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_1_15 : ∀q : CM,checkB 1 15 q=true := by
  intro q;fin_cases q
  · exact (normB 1 15 0).symm.trans (b1c15s0)
  · exact (normB 1 15 1).symm.trans (b1c15s1)
  · exact (normB 1 15 2).symm.trans (b1c15s2)
  · exact (normB 1 15 3).symm.trans (b1c15s3)
  · exact (normB 1 15 4).symm.trans (b1c15s4)
  · exact (normB 1 15 5).symm.trans (b1c15s5)
  · exact (normB 1 15 6).symm.trans (b1c15s6)
  · exact (normB 1 15 7).symm.trans (b1c15s7)
  · exact (normB 1 15 8).symm.trans (b1c15s8)
  · exact (normB 1 15 9).symm.trans (b1c15s9)
  · exact (normB 1 15 10).symm.trans (b1c15s10)
  · exact (normB 1 15 11).symm.trans (b1c15s11)
  · exact (normB 1 15 12).symm.trans (b1c15s12)
  · exact (normB 1 15 13).symm.trans (b1c15s13)
  · exact (normB 1 15 14).symm.trans (b1c15s14)
  · exact (normB 1 15 15).symm.trans (b1c15s15)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_0 : checkA 2 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c0s0 : checkB 2 0 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_0 : ∀q : CM,checkB 2 0 q=true := by
  intro q;fin_cases q
  · exact (normB 2 0 0).symm.trans (b2c0s0)
  · exact (normB 2 0 1).symm.trans (b2c0s0)
  · exact (normB 2 0 2).symm.trans (b2c0s0)
  · exact (normB 2 0 3).symm.trans (b2c0s0)
  · exact (normB 2 0 4).symm.trans (b2c0s0)
  · exact (normB 2 0 5).symm.trans (b2c0s0)
  · exact (normB 2 0 6).symm.trans (b2c0s0)
  · exact (normB 2 0 7).symm.trans (b2c0s0)
  · exact (normB 2 0 8).symm.trans (b2c0s0)
  · exact (normB 2 0 9).symm.trans (b2c0s0)
  · exact (normB 2 0 10).symm.trans (b2c0s0)
  · exact (normB 2 0 11).symm.trans (b2c0s0)
  · exact (normB 2 0 12).symm.trans (b2c0s0)
  · exact (normB 2 0 13).symm.trans (b2c0s0)
  · exact (normB 2 0 14).symm.trans (b2c0s0)
  · exact (normB 2 0 15).symm.trans (b2c0s0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_1 : checkA 2 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c1s0 : checkB 2 1 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c1s1 : checkB 2 1 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_1 : ∀q : CM,checkB 2 1 q=true := by
  intro q;fin_cases q
  · exact (normB 2 1 0).symm.trans (b2c1s0)
  · exact (normB 2 1 1).symm.trans (b2c1s1)
  · exact (normB 2 1 2).symm.trans (b2c1s0)
  · exact (normB 2 1 3).symm.trans (b2c1s1)
  · exact (normB 2 1 4).symm.trans (b2c1s0)
  · exact (normB 2 1 5).symm.trans (b2c1s1)
  · exact (normB 2 1 6).symm.trans (b2c1s0)
  · exact (normB 2 1 7).symm.trans (b2c1s1)
  · exact (normB 2 1 8).symm.trans (b2c1s0)
  · exact (normB 2 1 9).symm.trans (b2c1s1)
  · exact (normB 2 1 10).symm.trans (b2c1s0)
  · exact (normB 2 1 11).symm.trans (b2c1s1)
  · exact (normB 2 1 12).symm.trans (b2c1s0)
  · exact (normB 2 1 13).symm.trans (b2c1s1)
  · exact (normB 2 1 14).symm.trans (b2c1s0)
  · exact (normB 2 1 15).symm.trans (b2c1s1)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_2 : checkA 2 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c2s0 : checkB 2 2 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c2s2 : checkB 2 2 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_2 : ∀q : CM,checkB 2 2 q=true := by
  intro q;fin_cases q
  · exact (normB 2 2 0).symm.trans (b2c2s0)
  · exact (normB 2 2 1).symm.trans (b2c2s0)
  · exact (normB 2 2 2).symm.trans (b2c2s2)
  · exact (normB 2 2 3).symm.trans (b2c2s2)
  · exact (normB 2 2 4).symm.trans (b2c2s0)
  · exact (normB 2 2 5).symm.trans (b2c2s0)
  · exact (normB 2 2 6).symm.trans (b2c2s2)
  · exact (normB 2 2 7).symm.trans (b2c2s2)
  · exact (normB 2 2 8).symm.trans (b2c2s0)
  · exact (normB 2 2 9).symm.trans (b2c2s0)
  · exact (normB 2 2 10).symm.trans (b2c2s2)
  · exact (normB 2 2 11).symm.trans (b2c2s2)
  · exact (normB 2 2 12).symm.trans (b2c2s0)
  · exact (normB 2 2 13).symm.trans (b2c2s0)
  · exact (normB 2 2 14).symm.trans (b2c2s2)
  · exact (normB 2 2 15).symm.trans (b2c2s2)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_3 : checkA 2 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c3s0 : checkB 2 3 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c3s1 : checkB 2 3 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c3s2 : checkB 2 3 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c3s3 : checkB 2 3 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_3 : ∀q : CM,checkB 2 3 q=true := by
  intro q;fin_cases q
  · exact (normB 2 3 0).symm.trans (b2c3s0)
  · exact (normB 2 3 1).symm.trans (b2c3s1)
  · exact (normB 2 3 2).symm.trans (b2c3s2)
  · exact (normB 2 3 3).symm.trans (b2c3s3)
  · exact (normB 2 3 4).symm.trans (b2c3s0)
  · exact (normB 2 3 5).symm.trans (b2c3s1)
  · exact (normB 2 3 6).symm.trans (b2c3s2)
  · exact (normB 2 3 7).symm.trans (b2c3s3)
  · exact (normB 2 3 8).symm.trans (b2c3s0)
  · exact (normB 2 3 9).symm.trans (b2c3s1)
  · exact (normB 2 3 10).symm.trans (b2c3s2)
  · exact (normB 2 3 11).symm.trans (b2c3s3)
  · exact (normB 2 3 12).symm.trans (b2c3s0)
  · exact (normB 2 3 13).symm.trans (b2c3s1)
  · exact (normB 2 3 14).symm.trans (b2c3s2)
  · exact (normB 2 3 15).symm.trans (b2c3s3)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_4 : checkA 2 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c4s0 : checkB 2 4 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c4s4 : checkB 2 4 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_4 : ∀q : CM,checkB 2 4 q=true := by
  intro q;fin_cases q
  · exact (normB 2 4 0).symm.trans (b2c4s0)
  · exact (normB 2 4 1).symm.trans (b2c4s0)
  · exact (normB 2 4 2).symm.trans (b2c4s0)
  · exact (normB 2 4 3).symm.trans (b2c4s0)
  · exact (normB 2 4 4).symm.trans (b2c4s4)
  · exact (normB 2 4 5).symm.trans (b2c4s4)
  · exact (normB 2 4 6).symm.trans (b2c4s4)
  · exact (normB 2 4 7).symm.trans (b2c4s4)
  · exact (normB 2 4 8).symm.trans (b2c4s0)
  · exact (normB 2 4 9).symm.trans (b2c4s0)
  · exact (normB 2 4 10).symm.trans (b2c4s0)
  · exact (normB 2 4 11).symm.trans (b2c4s0)
  · exact (normB 2 4 12).symm.trans (b2c4s4)
  · exact (normB 2 4 13).symm.trans (b2c4s4)
  · exact (normB 2 4 14).symm.trans (b2c4s4)
  · exact (normB 2 4 15).symm.trans (b2c4s4)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_5 : checkA 2 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c5s0 : checkB 2 5 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c5s1 : checkB 2 5 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c5s4 : checkB 2 5 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c5s5 : checkB 2 5 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_5 : ∀q : CM,checkB 2 5 q=true := by
  intro q;fin_cases q
  · exact (normB 2 5 0).symm.trans (b2c5s0)
  · exact (normB 2 5 1).symm.trans (b2c5s1)
  · exact (normB 2 5 2).symm.trans (b2c5s0)
  · exact (normB 2 5 3).symm.trans (b2c5s1)
  · exact (normB 2 5 4).symm.trans (b2c5s4)
  · exact (normB 2 5 5).symm.trans (b2c5s5)
  · exact (normB 2 5 6).symm.trans (b2c5s4)
  · exact (normB 2 5 7).symm.trans (b2c5s5)
  · exact (normB 2 5 8).symm.trans (b2c5s0)
  · exact (normB 2 5 9).symm.trans (b2c5s1)
  · exact (normB 2 5 10).symm.trans (b2c5s0)
  · exact (normB 2 5 11).symm.trans (b2c5s1)
  · exact (normB 2 5 12).symm.trans (b2c5s4)
  · exact (normB 2 5 13).symm.trans (b2c5s5)
  · exact (normB 2 5 14).symm.trans (b2c5s4)
  · exact (normB 2 5 15).symm.trans (b2c5s5)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_6 : checkA 2 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c6s0 : checkB 2 6 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c6s2 : checkB 2 6 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c6s4 : checkB 2 6 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c6s6 : checkB 2 6 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_6 : ∀q : CM,checkB 2 6 q=true := by
  intro q;fin_cases q
  · exact (normB 2 6 0).symm.trans (b2c6s0)
  · exact (normB 2 6 1).symm.trans (b2c6s0)
  · exact (normB 2 6 2).symm.trans (b2c6s2)
  · exact (normB 2 6 3).symm.trans (b2c6s2)
  · exact (normB 2 6 4).symm.trans (b2c6s4)
  · exact (normB 2 6 5).symm.trans (b2c6s4)
  · exact (normB 2 6 6).symm.trans (b2c6s6)
  · exact (normB 2 6 7).symm.trans (b2c6s6)
  · exact (normB 2 6 8).symm.trans (b2c6s0)
  · exact (normB 2 6 9).symm.trans (b2c6s0)
  · exact (normB 2 6 10).symm.trans (b2c6s2)
  · exact (normB 2 6 11).symm.trans (b2c6s2)
  · exact (normB 2 6 12).symm.trans (b2c6s4)
  · exact (normB 2 6 13).symm.trans (b2c6s4)
  · exact (normB 2 6 14).symm.trans (b2c6s6)
  · exact (normB 2 6 15).symm.trans (b2c6s6)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_7 : checkA 2 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c7s0 : checkB 2 7 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c7s1 : checkB 2 7 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c7s2 : checkB 2 7 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c7s3 : checkB 2 7 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c7s4 : checkB 2 7 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c7s5 : checkB 2 7 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c7s6 : checkB 2 7 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c7s7 : checkB 2 7 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_7 : ∀q : CM,checkB 2 7 q=true := by
  intro q;fin_cases q
  · exact (normB 2 7 0).symm.trans (b2c7s0)
  · exact (normB 2 7 1).symm.trans (b2c7s1)
  · exact (normB 2 7 2).symm.trans (b2c7s2)
  · exact (normB 2 7 3).symm.trans (b2c7s3)
  · exact (normB 2 7 4).symm.trans (b2c7s4)
  · exact (normB 2 7 5).symm.trans (b2c7s5)
  · exact (normB 2 7 6).symm.trans (b2c7s6)
  · exact (normB 2 7 7).symm.trans (b2c7s7)
  · exact (normB 2 7 8).symm.trans (b2c7s0)
  · exact (normB 2 7 9).symm.trans (b2c7s1)
  · exact (normB 2 7 10).symm.trans (b2c7s2)
  · exact (normB 2 7 11).symm.trans (b2c7s3)
  · exact (normB 2 7 12).symm.trans (b2c7s4)
  · exact (normB 2 7 13).symm.trans (b2c7s5)
  · exact (normB 2 7 14).symm.trans (b2c7s6)
  · exact (normB 2 7 15).symm.trans (b2c7s7)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_8 : checkA 2 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c8s0 : checkB 2 8 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c8s8 : checkB 2 8 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_8 : ∀q : CM,checkB 2 8 q=true := by
  intro q;fin_cases q
  · exact (normB 2 8 0).symm.trans (b2c8s0)
  · exact (normB 2 8 1).symm.trans (b2c8s0)
  · exact (normB 2 8 2).symm.trans (b2c8s0)
  · exact (normB 2 8 3).symm.trans (b2c8s0)
  · exact (normB 2 8 4).symm.trans (b2c8s0)
  · exact (normB 2 8 5).symm.trans (b2c8s0)
  · exact (normB 2 8 6).symm.trans (b2c8s0)
  · exact (normB 2 8 7).symm.trans (b2c8s0)
  · exact (normB 2 8 8).symm.trans (b2c8s8)
  · exact (normB 2 8 9).symm.trans (b2c8s8)
  · exact (normB 2 8 10).symm.trans (b2c8s8)
  · exact (normB 2 8 11).symm.trans (b2c8s8)
  · exact (normB 2 8 12).symm.trans (b2c8s8)
  · exact (normB 2 8 13).symm.trans (b2c8s8)
  · exact (normB 2 8 14).symm.trans (b2c8s8)
  · exact (normB 2 8 15).symm.trans (b2c8s8)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_9 : checkA 2 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c9s0 : checkB 2 9 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c9s1 : checkB 2 9 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c9s8 : checkB 2 9 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c9s9 : checkB 2 9 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_9 : ∀q : CM,checkB 2 9 q=true := by
  intro q;fin_cases q
  · exact (normB 2 9 0).symm.trans (b2c9s0)
  · exact (normB 2 9 1).symm.trans (b2c9s1)
  · exact (normB 2 9 2).symm.trans (b2c9s0)
  · exact (normB 2 9 3).symm.trans (b2c9s1)
  · exact (normB 2 9 4).symm.trans (b2c9s0)
  · exact (normB 2 9 5).symm.trans (b2c9s1)
  · exact (normB 2 9 6).symm.trans (b2c9s0)
  · exact (normB 2 9 7).symm.trans (b2c9s1)
  · exact (normB 2 9 8).symm.trans (b2c9s8)
  · exact (normB 2 9 9).symm.trans (b2c9s9)
  · exact (normB 2 9 10).symm.trans (b2c9s8)
  · exact (normB 2 9 11).symm.trans (b2c9s9)
  · exact (normB 2 9 12).symm.trans (b2c9s8)
  · exact (normB 2 9 13).symm.trans (b2c9s9)
  · exact (normB 2 9 14).symm.trans (b2c9s8)
  · exact (normB 2 9 15).symm.trans (b2c9s9)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_10 : checkA 2 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c10s0 : checkB 2 10 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c10s2 : checkB 2 10 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c10s8 : checkB 2 10 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c10s10 : checkB 2 10 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_10 : ∀q : CM,checkB 2 10 q=true := by
  intro q;fin_cases q
  · exact (normB 2 10 0).symm.trans (b2c10s0)
  · exact (normB 2 10 1).symm.trans (b2c10s0)
  · exact (normB 2 10 2).symm.trans (b2c10s2)
  · exact (normB 2 10 3).symm.trans (b2c10s2)
  · exact (normB 2 10 4).symm.trans (b2c10s0)
  · exact (normB 2 10 5).symm.trans (b2c10s0)
  · exact (normB 2 10 6).symm.trans (b2c10s2)
  · exact (normB 2 10 7).symm.trans (b2c10s2)
  · exact (normB 2 10 8).symm.trans (b2c10s8)
  · exact (normB 2 10 9).symm.trans (b2c10s8)
  · exact (normB 2 10 10).symm.trans (b2c10s10)
  · exact (normB 2 10 11).symm.trans (b2c10s10)
  · exact (normB 2 10 12).symm.trans (b2c10s8)
  · exact (normB 2 10 13).symm.trans (b2c10s8)
  · exact (normB 2 10 14).symm.trans (b2c10s10)
  · exact (normB 2 10 15).symm.trans (b2c10s10)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_11 : checkA 2 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c11s0 : checkB 2 11 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c11s1 : checkB 2 11 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c11s2 : checkB 2 11 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c11s3 : checkB 2 11 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c11s8 : checkB 2 11 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c11s9 : checkB 2 11 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c11s10 : checkB 2 11 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c11s11 : checkB 2 11 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_11 : ∀q : CM,checkB 2 11 q=true := by
  intro q;fin_cases q
  · exact (normB 2 11 0).symm.trans (b2c11s0)
  · exact (normB 2 11 1).symm.trans (b2c11s1)
  · exact (normB 2 11 2).symm.trans (b2c11s2)
  · exact (normB 2 11 3).symm.trans (b2c11s3)
  · exact (normB 2 11 4).symm.trans (b2c11s0)
  · exact (normB 2 11 5).symm.trans (b2c11s1)
  · exact (normB 2 11 6).symm.trans (b2c11s2)
  · exact (normB 2 11 7).symm.trans (b2c11s3)
  · exact (normB 2 11 8).symm.trans (b2c11s8)
  · exact (normB 2 11 9).symm.trans (b2c11s9)
  · exact (normB 2 11 10).symm.trans (b2c11s10)
  · exact (normB 2 11 11).symm.trans (b2c11s11)
  · exact (normB 2 11 12).symm.trans (b2c11s8)
  · exact (normB 2 11 13).symm.trans (b2c11s9)
  · exact (normB 2 11 14).symm.trans (b2c11s10)
  · exact (normB 2 11 15).symm.trans (b2c11s11)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_12 : checkA 2 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c12s0 : checkB 2 12 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c12s4 : checkB 2 12 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c12s8 : checkB 2 12 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c12s12 : checkB 2 12 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_12 : ∀q : CM,checkB 2 12 q=true := by
  intro q;fin_cases q
  · exact (normB 2 12 0).symm.trans (b2c12s0)
  · exact (normB 2 12 1).symm.trans (b2c12s0)
  · exact (normB 2 12 2).symm.trans (b2c12s0)
  · exact (normB 2 12 3).symm.trans (b2c12s0)
  · exact (normB 2 12 4).symm.trans (b2c12s4)
  · exact (normB 2 12 5).symm.trans (b2c12s4)
  · exact (normB 2 12 6).symm.trans (b2c12s4)
  · exact (normB 2 12 7).symm.trans (b2c12s4)
  · exact (normB 2 12 8).symm.trans (b2c12s8)
  · exact (normB 2 12 9).symm.trans (b2c12s8)
  · exact (normB 2 12 10).symm.trans (b2c12s8)
  · exact (normB 2 12 11).symm.trans (b2c12s8)
  · exact (normB 2 12 12).symm.trans (b2c12s12)
  · exact (normB 2 12 13).symm.trans (b2c12s12)
  · exact (normB 2 12 14).symm.trans (b2c12s12)
  · exact (normB 2 12 15).symm.trans (b2c12s12)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_13 : checkA 2 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c13s0 : checkB 2 13 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c13s1 : checkB 2 13 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c13s4 : checkB 2 13 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c13s5 : checkB 2 13 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c13s8 : checkB 2 13 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c13s9 : checkB 2 13 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c13s12 : checkB 2 13 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c13s13 : checkB 2 13 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_13 : ∀q : CM,checkB 2 13 q=true := by
  intro q;fin_cases q
  · exact (normB 2 13 0).symm.trans (b2c13s0)
  · exact (normB 2 13 1).symm.trans (b2c13s1)
  · exact (normB 2 13 2).symm.trans (b2c13s0)
  · exact (normB 2 13 3).symm.trans (b2c13s1)
  · exact (normB 2 13 4).symm.trans (b2c13s4)
  · exact (normB 2 13 5).symm.trans (b2c13s5)
  · exact (normB 2 13 6).symm.trans (b2c13s4)
  · exact (normB 2 13 7).symm.trans (b2c13s5)
  · exact (normB 2 13 8).symm.trans (b2c13s8)
  · exact (normB 2 13 9).symm.trans (b2c13s9)
  · exact (normB 2 13 10).symm.trans (b2c13s8)
  · exact (normB 2 13 11).symm.trans (b2c13s9)
  · exact (normB 2 13 12).symm.trans (b2c13s12)
  · exact (normB 2 13 13).symm.trans (b2c13s13)
  · exact (normB 2 13 14).symm.trans (b2c13s12)
  · exact (normB 2 13 15).symm.trans (b2c13s13)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_14 : checkA 2 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c14s0 : checkB 2 14 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c14s2 : checkB 2 14 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c14s4 : checkB 2 14 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c14s6 : checkB 2 14 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c14s8 : checkB 2 14 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c14s10 : checkB 2 14 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c14s12 : checkB 2 14 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c14s14 : checkB 2 14 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_14 : ∀q : CM,checkB 2 14 q=true := by
  intro q;fin_cases q
  · exact (normB 2 14 0).symm.trans (b2c14s0)
  · exact (normB 2 14 1).symm.trans (b2c14s0)
  · exact (normB 2 14 2).symm.trans (b2c14s2)
  · exact (normB 2 14 3).symm.trans (b2c14s2)
  · exact (normB 2 14 4).symm.trans (b2c14s4)
  · exact (normB 2 14 5).symm.trans (b2c14s4)
  · exact (normB 2 14 6).symm.trans (b2c14s6)
  · exact (normB 2 14 7).symm.trans (b2c14s6)
  · exact (normB 2 14 8).symm.trans (b2c14s8)
  · exact (normB 2 14 9).symm.trans (b2c14s8)
  · exact (normB 2 14 10).symm.trans (b2c14s10)
  · exact (normB 2 14 11).symm.trans (b2c14s10)
  · exact (normB 2 14 12).symm.trans (b2c14s12)
  · exact (normB 2 14 13).symm.trans (b2c14s12)
  · exact (normB 2 14 14).symm.trans (b2c14s14)
  · exact (normB 2 14 15).symm.trans (b2c14s14)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkA_2_15 : checkA 2 15=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s0 : checkB 2 15 0=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s1 : checkB 2 15 1=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s2 : checkB 2 15 2=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s3 : checkB 2 15 3=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s4 : checkB 2 15 4=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s5 : checkB 2 15 5=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s6 : checkB 2 15 6=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s7 : checkB 2 15 7=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s8 : checkB 2 15 8=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s9 : checkB 2 15 9=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s10 : checkB 2 15 10=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s11 : checkB 2 15 11=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s12 : checkB 2 15 12=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s13 : checkB 2 15 13=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s14 : checkB 2 15 14=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem b2c15s15 : checkB 2 15 15=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkB_2_15 : ∀q : CM,checkB 2 15 q=true := by
  intro q;fin_cases q
  · exact (normB 2 15 0).symm.trans (b2c15s0)
  · exact (normB 2 15 1).symm.trans (b2c15s1)
  · exact (normB 2 15 2).symm.trans (b2c15s2)
  · exact (normB 2 15 3).symm.trans (b2c15s3)
  · exact (normB 2 15 4).symm.trans (b2c15s4)
  · exact (normB 2 15 5).symm.trans (b2c15s5)
  · exact (normB 2 15 6).symm.trans (b2c15s6)
  · exact (normB 2 15 7).symm.trans (b2c15s7)
  · exact (normB 2 15 8).symm.trans (b2c15s8)
  · exact (normB 2 15 9).symm.trans (b2c15s9)
  · exact (normB 2 15 10).symm.trans (b2c15s10)
  · exact (normB 2 15 11).symm.trans (b2c15s11)
  · exact (normB 2 15 12).symm.trans (b2c15s12)
  · exact (normB 2 15 13).symm.trans (b2c15s13)
  · exact (normB 2 15 14).symm.trans (b2c15s14)
  · exact (normB 2 15 15).symm.trans (b2c15s15)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem rootA : checkRootA=true := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem rootB : ∀q : CM,checkRootB q=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkedA : CheckedA := by
  intro d hd c
  interval_cases d <;> fin_cases c
  · exact checkA_0_0
  · exact checkA_0_1
  · exact checkA_0_2
  · exact checkA_0_3
  · exact checkA_0_4
  · exact checkA_0_5
  · exact checkA_0_6
  · exact checkA_0_7
  · exact checkA_0_8
  · exact checkA_0_9
  · exact checkA_0_10
  · exact checkA_0_11
  · exact checkA_0_12
  · exact checkA_0_13
  · exact checkA_0_14
  · exact checkA_0_15
  · exact checkA_1_0
  · exact checkA_1_1
  · exact checkA_1_2
  · exact checkA_1_3
  · exact checkA_1_4
  · exact checkA_1_5
  · exact checkA_1_6
  · exact checkA_1_7
  · exact checkA_1_8
  · exact checkA_1_9
  · exact checkA_1_10
  · exact checkA_1_11
  · exact checkA_1_12
  · exact checkA_1_13
  · exact checkA_1_14
  · exact checkA_1_15
  · exact checkA_2_0
  · exact checkA_2_1
  · exact checkA_2_2
  · exact checkA_2_3
  · exact checkA_2_4
  · exact checkA_2_5
  · exact checkA_2_6
  · exact checkA_2_7
  · exact checkA_2_8
  · exact checkA_2_9
  · exact checkA_2_10
  · exact checkA_2_11
  · exact checkA_2_12
  · exact checkA_2_13
  · exact checkA_2_14
  · exact checkA_2_15

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checkedB : CheckedB := by
  intro d hd c
  interval_cases d <;> fin_cases c
  · exact checkB_0_0
  · exact checkB_0_1
  · exact checkB_0_2
  · exact checkB_0_3
  · exact checkB_0_4
  · exact checkB_0_5
  · exact checkB_0_6
  · exact checkB_0_7
  · exact checkB_0_8
  · exact checkB_0_9
  · exact checkB_0_10
  · exact checkB_0_11
  · exact checkB_0_12
  · exact checkB_0_13
  · exact checkB_0_14
  · exact checkB_0_15
  · exact checkB_1_0
  · exact checkB_1_1
  · exact checkB_1_2
  · exact checkB_1_3
  · exact checkB_1_4
  · exact checkB_1_5
  · exact checkB_1_6
  · exact checkB_1_7
  · exact checkB_1_8
  · exact checkB_1_9
  · exact checkB_1_10
  · exact checkB_1_11
  · exact checkB_1_12
  · exact checkB_1_13
  · exact checkB_1_14
  · exact checkB_1_15
  · exact checkB_2_0
  · exact checkB_2_1
  · exact checkB_2_2
  · exact checkB_2_3
  · exact checkB_2_4
  · exact checkB_2_5
  · exact checkB_2_6
  · exact checkB_2_7
  · exact checkB_2_8
  · exact checkB_2_9
  · exact checkB_2_10
  · exact checkB_2_11
  · exact checkB_2_12
  · exact checkB_2_13
  · exact checkB_2_14
  · exact checkB_2_15
end PEqualNP.Outside.L_clb_754_aux.Certificate

open PEqualNP.Outside.L_clb_754_aux.Certificate in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem PEqualNP.Outside.L_clb_754_aux.Certificate.finiteGap : ∃ (n l g D : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → Prop) (lit : ℕ → Fin n)
    (val : Finset (Fin n) → ℕ → Prop),
  1 ≤ n ∧ n ≤ 8 ∧ (l = 1 ∨ l = 2) ∧ (g = 1 ∨ g = 2) ∧
  (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') ∧
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D →
    (val S j ↔ ((op j ∧ val S (2 * j) ∧ val S (2 * j + 1)) ∨
      (¬ op j ∧ (val S (2 * j) ∨ val S (2 * j + 1)))))) ∧
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D ≤ j → j < 2 ^ (D + 1) → (val S j ↔ (lit j ∈ S ↔ sgn j))) ∧
  (∀ S : Finset (Fin n), l ≤ S.card → S.card ≤ l + g → (val S 1 ↔ f S)) ∧
  ∀ (τ : Finset (Fin n) → Finset (Fin n) → Fin D → Bool) (o : (Fin D → Bool) → Fin n),
    (∀ t : Fin D, ∀ w : Fin D → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) →
    ∃ x y : Finset (Fin n), x.card = l ∧ y.card = l + g ∧ f x ∧ ¬ f y ∧ (x \ y).card = 1 ∧
      ¬ (o (τ x y) ∈ x ∧ o (τ x y) ∉ y) := by
  classical
  refine ⟨8,2,1,4,graph,(fun j => andGate j=true),(fun j => polarity j=true),literal,value,
    by decide,by decide,Or.inr rfl,Or.inl rfl,?_,gates,leaves,agree,?_⟩
  · intro s t st _ _ h
    exact graphMono st h
  · intro τ o loc
    by_contra no
    let σ (r : Fin 17) (c : Fin 4) := τ (row r) (col c)
    have localR : OnLocal σ (fun _ => True) (fun _ => True) := by
      intro t w
      rcases loc t w with h|h
      · left;intro r y y' _ _ _ hy hy'
        exact h (row r) (col y) (col y') hy hy'
      · right;intro r r' y _ _ _ hr hr'
        exact h (row r) (row r') (col y) hr hr'
    have correct : ∀ r c, True → True → Valid r c (o (σ r c)) := by
      intro r c _ _
      by_cases empty : tag r c=0
      · exact Or.inl empty
      obtain ⟨single,only⟩ := cellFacts r c empty
      obtain ⟨rc,rf⟩ := rowFacts r
      obtain ⟨cc,cf⟩ := colFacts c
      have rt := (graphBit_iff (row r)).mp rf
      have ct : ¬ graph (col c) := fun h => Bool.noConfusion (cf.symm.trans ((graphBit_iff _).mpr h))
      have answer : o (σ r c)∈row r ∧ o (σ r c)∉col c := by
        by_contra bad
        exact no ⟨row r,col c,rc,cc,rt,ct,single,bad⟩
      exact Or.inr (only _ answer.1 answer.2)
    exact noFour checkedA checkedB rootA rootB
      (toPlays (0 : Fin 8) Valid _ _ σ o localR correct)

namespace PEqualNP.Outside.L_clb_754_aux
open Finset
open scoped Classical

def Works (C : ℕ) : Prop := ∀ (n l g D₁ D₂ : ℕ) (X Y : Finset (Finset (Fin n))) (op₁ sgn₁ op₂ sgn₂ : ℕ → Prop)
    (lit₁ lit₂ : ℕ → Fin n) (val₁ val₂ : Finset (Fin n) → ℕ → Prop), 1 ≤ n → 1 ≤ l → 1 ≤ g →
  (∀ x ∈ X, x.card = l) → (∀ y ∈ Y, y.card = l + g) → (∀ x ∈ X, ∀ y ∈ Y, ¬ x ⊆ y) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D₁ →
    (val₁ S j ↔ ((op₁ j ∧ val₁ S (2 * j) ∧ val₁ S (2 * j + 1)) ∨
      (¬ op₁ j ∧ (val₁ S (2 * j) ∨ val₁ S (2 * j + 1)))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D₁ ≤ j → j < 2 ^ (D₁ + 1) → (val₁ S j ↔ (lit₁ j ∈ S ↔ sgn₁ j))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 1 ≤ j → j < 2 ^ D₂ →
    (val₂ S j ↔ ((op₂ j ∧ val₂ S (2 * j) ∧ val₂ S (2 * j + 1)) ∨
      (¬ op₂ j ∧ (val₂ S (2 * j) ∨ val₂ S (2 * j + 1)))))) →
  (∀ S : Finset (Fin n), ∀ j : ℕ, 2 ^ D₂ ≤ j → j < 2 ^ (D₂ + 1) → (val₂ S j ↔ (lit₂ j ∈ S ↔ sgn₂ j))) →
  (∀ x ∈ X, val₁ x 1) → (∀ y ∈ Y, ∀ s : Finset (Fin n), s ⊆ y → s.card = l → ¬ val₁ s 1) →
  (∀ y ∈ Y, ¬ val₂ y 1) → (∀ x ∈ X, ∀ s : Finset (Fin n), x ⊆ s → s.card = l + g → val₂ s 1) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ max D₁ D₂ + C * (g + Nat.log 2 n) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x ∈ X, ∀ y ∈ Y, (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y
private def EpLocal {A : Type*} {d : ℕ} (tr : A → A → Fin d → Bool) : Prop :=
  ∀t : Fin d,∀w : Fin d → Bool,
    (∀x y y',(∀u<t,tr x y u=w u) → (∀u<t,tr x y' u=w u) → tr x y t=tr x y' t) ∨
    (∀x x' y,(∀u<t,tr x y u=w u) → (∀u<t,tr x' y u=w u) → tr x y t=tr x' y t)

private theorem pad {A V : Type*} {d D : ℕ} (hd : d≤D) (tr : A → A → Fin d → Bool) (o : (Fin d → Bool) → V)
    (loc : EpLocal tr) : ∃(tr' : A → A → Fin D → Bool) (o' : (Fin D → Bool) → V),
     EpLocal tr' ∧ ∀x y,o' (tr' x y)=o (tr x y) := by
  let embed (t : Fin d) : Fin D := ⟨t.val,Nat.lt_of_lt_of_le t.isLt hd⟩
  let padTr (x y : A) (t : Fin D) := if h:t.val<d then tr x y ⟨t.val,h⟩ else false
  refine ⟨padTr,fun w=>o (fun t=>w (embed t)),?_,?_⟩
  · intro t w
    by_cases ht:t.val<d
    · let t' : Fin d := ⟨t.val,ht⟩
      have pull {x y : A} (pre:∀u<t,padTr x y u=w u) : ∀u<t',tr x y u=w (embed u) := by
        intro u hu
        have eq:=pre (embed u) hu
        simpa only [padTr,embed,dif_pos u.isLt] using eq
      rcases loc t' (fun u=>w (embed u)) with l|r
      · left;intro x y z p q
        simpa only [padTr,dif_pos ht,t'] using l x y z (pull p) (pull q)
      · right;intro x z y p q
        simpa only [padTr,dif_pos ht,t'] using r x z y (pull p) (pull q)
    · left;intro x y z _ _;simp only [padTr,dif_neg ht]
  · intro x y
    apply congrArg o
    funext t
    simp [padTr,embed,t.isLt]

theorem constantPositive {C : ℕ} (hc : Works C) : 0<C := by
  classical
  by_contra! z
  have h0:C=0 := by omega
  subst C
  obtain ⟨n,l,g,D,f,op,sgn,lit,val,hn,_,hl,hg,mono,gates,leaves,agree,deny⟩:=Certificate.finiteGap
  have lp : 1≤l := by rcases hl with h|h <;> omega
  have gp : 1≤g := by rcases hg with h|h <;> omega
  let X := univ.filter (fun x : Finset (Fin n)=>x.card=l ∧ f x)
  let Y := univ.filter (fun y : Finset (Fin n)=>y.card=l+g ∧ ¬f y)
  have left {x} (hx:x∈X) : x.card=l ∧ f x := (mem_filter.mp hx).2
  have right {y} (hy:y∈Y) : y.card=l+g ∧ ¬f y := (mem_filter.mp hy).2
  have xx (x) (hx:x∈X) : val x 1 := (agree x (by rw [(left hx).1]) (by rw [(left hx).1];omega)).mpr (left hx).2
  have yy (y) (hy:y∈Y) : ¬val y 1 := fun q=>(right hy).2 ((agree y (by rw [(right hy).1];omega) (by rw [(right hy).1])).mp q)
  obtain ⟨d,tr,o,hd,own,ok⟩:=hc n l g D D X Y op sgn op sgn lit lit val val hn lp gp
    (fun _ hx=>(left hx).1) (fun _ hy=>(right hy).1)
    (fun x hx y hy sub=>(right hy).2 (mono x y sub (left hx).1.ge (right hy).1.le (left hx).2))
    gates leaves gates leaves xx
    (fun y hy s sy hs v=>(right hy).2 (mono s y sy hs.ge (right hy).1.le ((agree s hs.ge (by omega)).mp v)))
    yy (fun x hx s sub hs=>(agree s (by omega) hs.le).mpr (mono x s sub (left hx).1.ge hs.le (left hx).2))
  have bound : d≤D := by simpa using hd
  obtain ⟨tr',o',own',same⟩:=pad bound tr o own
  obtain ⟨x,y,cx,cy,fx,fy,one,bad⟩:=deny tr' o' own'
  rw [same] at bad
  exact bad (ok x (mem_filter.mpr ⟨mem_univ _,cx,fx⟩) y (mem_filter.mpr ⟨mem_univ _,cy,fy⟩) one)

end PEqualNP.Outside.L_clb_754_aux
