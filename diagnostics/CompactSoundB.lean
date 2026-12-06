import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_694_aux
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
inductive Plays {I J O : Type} (W : I → J → O → Prop) :
    ℕ → (I → Prop) → (J → Prop) → Prop
  | leaf {R C} (z : O) (win : ∀i j,R i → C j → W i j z) : Plays W 0 R C
  | alice {k R C} (b : I → Bool)
      (zero : Plays W k (fun i => R i ∧ b i=false) C)
      (one : Plays W k (fun i => R i ∧ b i=true) C) : Plays W (k+1) R C
  | bob {k R C} (b : J → Bool)
      (zero : Plays W k R (fun j => C j ∧ b j=false))
      (one : Plays W k R (fun j => C j ∧ b j=true)) : Plays W (k+1) R C

def tag : Fin 17 → Fin 4 → Nat := ![![3,3,3,2],![3,0,0,4],![0,3,0,5],![5,4,0,0],![0,0,3,6],![6,0,4,0],![0,6,5,0],![7,7,7,1],![7,7,7,2],![7,0,0,4],![0,7,0,5],![0,0,7,6],![8,8,8,1],![8,8,8,2],![8,0,0,4],![0,8,0,5],![0,0,8,6]]
abbrev RM := BitVec 17
abbrev CM := Fin 16
def rbit (a : RM) (r : Fin 17) : Bool := a.getLsbD r.val
def cbit (c : CM) (j : Fin 4) : Bool := c.val.testBit j.val
def sub (a b : RM) := decide (a &&& b = a)
def bits4 (b : Fin 4 → Bool) : CM := ⟨((b 0).toNat+2*(b 1).toNat+4*(b 2).toNat+8*(b 3).toNat)%16,
  Nat.mod_lt _ (by decide)⟩
def slice (c q : CM) (k : Bool) : CM := bits4 (fun j => cbit c j && (cbit q j == k))
theorem bits_get (b : Fin 4 → Bool) (i : Fin 4) : cbit (bits4 b) i=b i := by
  have table : ∀ (p q r s : Bool) (j : Fin 4), cbit (bits4 ![p,q,r,s]) j=(![p,q,r,s] : Fin 4 → Bool) j := by decide +kernel
  have eq : b = ![b 0,b 1,b 2,b 3] := by funext j;fin_cases j <;> rfl
  calc
    cbit (bits4 b) i = cbit (bits4 ![b 0,b 1,b 2,b 3]) i := by rw [←eq]
    _ = b i := (table _ _ _ _ i).trans (congrFun eq.symm i)
theorem slice_get (c q : CM) (k : Bool) (j : Fin 4) :
    cbit (slice c q k) j = (cbit c j && (cbit q j == k)) := bits_get _ _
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
def bank (d : Nat) (c : CM) : Array RM := bankData[16*d+c.val]?.getD #[]
def covered (d : Nat) (c : CM) (a : RM) : Bool := (bank (d+1) c).any fun v => sub a v
def checkA (d : Nat) (c : CM) :=
  (bank d c).all fun a => (bank d c).all fun b => covered d c (a ||| b)
def checkB (d : Nat) (c q : CM) :=
  (bank d (slice c q false)).all fun a => (bank d (slice c q true)).all fun b => covered d c (a &&& b)
def checkRootA :=
  (bank 3 15).all fun a => (bank 3 15).all fun b => decide (a ||| b ≠ 131071)
def checkRootB (q : CM) :=
  (bank 3 (slice 15 q false)).all fun a => (bank 3 (slice 15 q true)).all fun b => decide (a &&& b ≠ 131071)
def Valid (r : Fin 17) (c : Fin 4) (z : Fin 8) := tag r c=0 ∨ tag r c=z.val+1
def baseRow (c : CM) (z : Fin 8) := (bank 0 c)[z.val]?.getD 0
theorem baseMem : ∀ c z, baseRow c z∈bank 0 c := by decide +kernel
theorem baseSound : ∀ (c : CM) (z : Fin 8) (r : Fin 17),
    (∀ j : Fin 4, cbit c j=true → tag r j=0 ∨ tag r j=z.val+1) →
    rbit (baseRow c z) r=true := by decide +kernel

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

private theorem selected {d : Nat} {c : CM} {a : RM} (h : covered d c a=true) :
    ∃v∈bank (d+1) c, a &&& v=a := by
  first
  | simpa [covered,sub] using h
  | have found : ∃(i : Nat)(hi : i<(bank (d+1) c).size),
        sub a ((bank (d+1) c)[i])=true := by simpa [covered] using h
    obtain ⟨i,hi,ok⟩ := found
    exact ⟨_,Array.getElem_mem hi,of_decide_eq_true ok⟩

private theorem passBit (a b : RM) (h : a &&& b=a) (r : Fin 17) (on : rbit a r=true) :
    rbit b r=true := by
  have eq := congrArg (fun w : RM => w.getLsbD r.val) h
  change a.getLsbD r.val=true at on
  simpa [rbit,BitVec.getLsbD_and,on] using eq

private theorem unionBit (a b : RM) (r : Fin 17) (h : rbit a r=true ∨ rbit b r=true) :
    rbit (a ||| b) r=true := by simpa [rbit,BitVec.getLsbD_or] using h
private theorem interBit (a b : RM) (r : Fin 17) (ha : rbit a r=true) (hb : rbit b r=true) :
    rbit (a &&& b) r=true := by simpa [rbit,BitVec.getLsbD_and] using And.intro ha hb

private theorem side {C : Fin 4 → Prop} {c : CM}
    (hc : ∀j,C j ↔ cbit c j=true) (p : Fin 4→Bool) (b : Bool) (j : Fin 4) :
    (C j ∧ p j=b) ↔ cbit (slice c (bits4 p) b) j=true := by
  simp [slice_get,bits_get,hc]

def CheckedA := ∀d : ℕ,d<3 → ∀c : CM,checkA d c=true
def CheckedB := ∀d : ℕ,d<3 → ∀c q : CM,checkB d c q=true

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

private theorem fullCol : ∀j : Fin 4,True ↔ cbit 15 j=true := by decide +kernel
private theorem fullRow : ∀i : Fin 17,rbit 131071 i=true := by decide +kernel
private theorem whole (a : RM) (ha : ∀i,rbit a i=true) : a=131071 :=
  BitVec.eq_of_getLsbD_eq fun i hi => (ha ⟨i,hi⟩).trans (fullRow ⟨i,hi⟩).symm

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
end PEqualNP.Outside.L_clb_694_aux
