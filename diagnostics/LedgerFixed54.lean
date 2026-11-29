import PEqualNP.Defs
namespace ModulePacking9829

def Represents (s : Finset Nat) (m : Nat) : Prop :=
  ∀ i, m.testBit i = true ↔ ∃ w ∈ s, w.testBit i = true
def Separate (s : Finset Nat) : Prop := ∀ w ∈ s, ∀ v ∈ s, w ≠ v →
  ∀ i, w.testBit i = true → v.testBit i = false

def search (bank : List Nat) : Nat → Nat → Bool
  | 0, m => m == 0
  | k+1, m =>
    if m.testBit m.log2 then bank.any fun w =>
      w.testBit m.log2 && decide ((w &&& m) = w) && search bank k (m ^^^ w)
    else true

theorem submask {s : Finset Nat} {m w : Nat} (hr : Represents s m) (hin : w ∈ s) :
    w &&& m = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : w.testBit i
  · rfl
  · rw [(hr i).2 ⟨w,hin,h⟩]
    rfl

theorem removeRep {s : Finset Nat} {m w : Nat} (hr : Represents s m) (hs : Separate s)
    (hin : w ∈ s) : Represents (s.erase w) (m ^^^ w) := by
  intro i
  rw [Nat.testBit_xor]
  cases h : w.testBit i
  · simpa [h] using (show m.testBit i = true ↔ ∃ v ∈ s.erase w, v.testBit i = true from by
      constructor
      · intro hit
        obtain ⟨v,hv,bit⟩ := (hr i).mp hit
        refine ⟨v,Finset.mem_erase.mpr ⟨?_,hv⟩,bit⟩
        rintro rfl
        simp [h] at bit
      · rintro ⟨v,hv,bit⟩
        exact (hr i).mpr ⟨v,(Finset.mem_erase.mp hv).2,bit⟩)
  · rw [(hr i).mpr ⟨w,hin,h⟩]
    constructor
    · intro bad; contradiction
    · rintro ⟨v,hv,bit⟩
      have vanished := hs w hin v (Finset.mem_erase.mp hv).2 (Ne.symm (Finset.mem_erase.mp hv).1) i h
      simp [vanished] at bit

theorem search_complete (bank : List Nat) (k : Nat) : ∀ (m : Nat) (s : Finset Nat),
    s.card = k → Represents s m → Separate s → (∀ w ∈ s, w ∈ bank) → search bank k m = true := by
  induction k with
  | zero =>
    intro m s count hr _ _
    have empty : s = ∅ := Finset.card_eq_zero.mp count
    have z : m = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have no : m.testBit i ≠ true := by
        intro yes
        obtain ⟨w,hw,_⟩ := (hr i).mp yes
        simpa [empty] using hw
      cases h : m.testBit i <;> simp_all
    simp [search,z]
  | succ k ih =>
    intro m s count hr hs member
    simp only [search]
    split
    next hit =>
      obtain ⟨w,hw,bit⟩ := (hr m.log2).mp hit
      apply List.any_eq_true.mpr
      refine ⟨w,member w hw,?_⟩
      have left : (s.erase w).card = k := by rw [Finset.card_erase_of_mem hw,count]; omega
      have nextSep : Separate (s.erase w) :=
        fun u hu v hv => hs u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
      have recAnswer := ih (m ^^^ w) (s.erase w) left (removeRep hr hs hw) nextSep
        (fun u hu => member u (Finset.mem_erase.mp hu).2)
      simp [bit,submask hr hw,recAnswer]
    next => rfl
def stars : List Nat := [245760,3932160,4231169,62914560,67698696,1006632960,1083179072,8740930560,68719493408,139854880768,309239742466,1030792151040,1099511892480,2220498223104,4947835879440,8796629893252,16492674416640]
def theta : List Nat := [908032,1917792,2988035,12632293,14270560,14522368,15728839,15996931,16351235,21028608,26478432,29410656,30678528,47808536,202196736,222414080,228328960,232357888,255950872,261619736,336443392,423640576,470560256,490844160,604094629,605634784,606699527,607649990,696255968,700448965,738280864,759267333,764936384,872525829,960507909,3235133440,3558615040,3653251072,3717726208,4095213760,4185915584,5370495072,5381472352,5383094272,6778236928,7528951808,7853506560,25790956800,25971344640,25992331264,31168036864,32682213376,33713815552,42978248192,42982178819,43153884672,43179835392,43641733127,43690491910,51542458371,56912183296,60150677507,60333686784,65526562816,206158494464,206494101504,206561095424,206628275456,207030927520,207097955744,210184962272,212601073664,212936638464,213674770528,343597432999,343600119811,343600349952,343600529638,343600792416,343601135712,386549417728,395137171459,395139825664,403727074560,412319234051,412655298560,413122179079,413191897094,415541504000,415877300224,455738916864,456206057478,471375806464,479291506688,481036398595,481038707456,481374584832,481841643686,484260708448,524388664576,539018543104,618513154072,618521477216,618529867008,618534012256,687651958784,687714861080,690462142464,690877366272,755952054272,756249870360,756367230208,759177412704,824679333912,824683003907,867637919747,867645259776,893355900952,893390995459,893398286432,936353203456,962110435331,962410840088,965338988544,1005475332096,3298535070464,3298535883520,3298535905280,3303905624064,3304977512448,3306052397056,3324304836352,3350077571072,3355446607872,3358666786304,5497601916952,5497605593088,5497612672512,5497618171392,6116083762944,6184790669312,6253472393984,6322194743320,6322237210624,6390913696512,6459633182720,6597107744792,6602484776960,6622894260224,6628266999808,7215545270296,7215582986240,7291822669824,7359426609152,7481883361280,7541962719232,7617124499456,7696582377496,7696619313152,7701993357312,7722401531392,8315056833280,8390218622976,8572757082112,9895605961696,9895607015431,9895608058054,9896210464960,9896211513350,9896275740576,9896343635456,9896409970693,9896477861888,9896544185856,10995116458149,10995720470688,10995720486917,11000485134560,11002431340544,11003437777088,11021624475648,11028268056576,11046656049159,11055916908550,12094628053920,12094628075525,12095232868352,12099997925568,12101875673088,12121068799488,12146169872390,13194185670853,13194865147909,13194869342400,13194928062488,13812656767200,13882206715928,13882324156416,13950859083936,14018811002887,14087492731046,14157017513990,14293688915973,14293694415040,14294255927320,14294372582912,14912126452640,14981651245056,15118287241222,15393200701445,15393766965272,15398573441216,15419654012928,16011638227104,16087605313536,16269336117254]
private def misses (a b : Nat) :=
  decide (a = b) || decide ((a &&& b) ≠ 0) || !search theta 4 (17592186044415 ^^^ (a ||| b))
private theorem row0 : stars.all (misses 245760) = true := by decide +kernel
private theorem row1 : stars.all (misses 3932160) = true := by decide +kernel
private theorem row2 : stars.all (misses 4231169) = true := by decide +kernel
private theorem row3 : stars.all (misses 62914560) = true := by decide +kernel
private theorem row4 : stars.all (misses 67698696) = true := by decide +kernel
private theorem row5 : stars.all (misses 1006632960) = true := by decide +kernel
private theorem row6 : stars.all (misses 1083179072) = true := by decide +kernel
private theorem row7 : stars.all (misses 8740930560) = true := by decide +kernel
private theorem row8 : stars.all (misses 68719493408) = true := by decide +kernel
private theorem row9 : stars.all (misses 139854880768) = true := by decide +kernel
private theorem row10 : stars.all (misses 309239742466) = true := by decide +kernel
private theorem row11 : stars.all (misses 1030792151040) = true := by decide +kernel
private theorem row12 : stars.all (misses 1099511892480) = true := by decide +kernel
private theorem row13 : stars.all (misses 2220498223104) = true := by decide +kernel
private theorem row14 : stars.all (misses 4947835879440) = true := by decide +kernel
private theorem row15 : stars.all (misses 8796629893252) = true := by decide +kernel
private theorem row16 : stars.all (misses 16492674416640) = true := by decide +kernel
private theorem table : stars.all (fun a => stars.all (misses a)) = true := by
  change (stars.all (misses 245760) && (stars.all (misses 3932160) && (stars.all (misses 4231169) && (stars.all (misses 62914560) && (stars.all (misses 67698696) && (stars.all (misses 1006632960) && (stars.all (misses 1083179072) && (stars.all (misses 8740930560) && (stars.all (misses 68719493408) && (stars.all (misses 139854880768) && (stars.all (misses 309239742466) && (stars.all (misses 1030792151040) && (stars.all (misses 1099511892480) && (stars.all (misses 2220498223104) && (stars.all (misses 4947835879440) && (stars.all (misses 8796629893252) && (stars.all (misses 16492674416640) && true))))))))))))))))) = true
  simp only [row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,Bool.true_and]
theorem remainder (a b : Nat) (ha : a ∈ stars) (hb : b ∈ stars)
    (ne : a ≠ b) (disj : a &&& b = 0) (s : Finset Nat) (four : s.card = 4)
    (hs : Separate s) (legal : ∀ w ∈ s, w ∈ theta) :
    ¬ Represents s (17592186044415 ^^^ (a ||| b)) := by
  intro cover
  have h := List.all_eq_true.mp (List.all_eq_true.mp table a ha) b hb
  have ok := search_complete theta 4 _ s four cover hs legal
  simp [misses,ne,disj,ok] at h
end ModulePacking9829
namespace ModulePacking9829

/-- An independently constructed OR of modules costs one less than the sum of the
numbers of gates plus one in each module. Each theta can overdraw the edge price
by one quarter. Every ordinary module except a full four-star has positive slack. -/
theorem tightCounts (cost t s other edgesOther : Nat)
    (thetaTokens : 11*t ≤ cost)
    (charged : 5*(9*t + 4*s + edgesOther) + other ≤ 4*cost+t)
    (covers : 44 ≤ 9*t+4*s+edgesOther)
    (empty : other=0 → edgesOther=0) (small : cost ≤ 54) :
    t=4 ∧ s=2 ∧ other=0 ∧ cost=54 ∧ 9*t+4*s+edgesOther=44 := by
  have narrow : t ≤ 4 := by omega
  have only : other=0 := by omega
  have noEdges := empty only
  omega

theorem independentPrice (g : Nat) (T S : Finset Nat) (other edgesOther : Nat)
    (thetaTokens : 11*T.card ≤ g+1)
    (charged : 5*(9*T.card + 4*S.card + edgesOther) + other ≤ 4*(g+1)+T.card)
    (covers : 44 ≤ 9*T.card+4*S.card+edgesOther) (empty : other=0 → edgesOther=0)
    (th : ∀ w ∈ T, w ∈ theta) (st : ∀ w ∈ S, w ∈ stars) (sep : Separate T)
    (partition : ∀ a b, S = {a,b} → a ≠ b → other=0 →
        (a &&& b) = 0 ∧ Represents T (17592186044415 ^^^ (a ||| b))) : 54 ≤ g := by
  by_contra! less
  obtain ⟨four,two,zero,_,_⟩ :=
    tightCounts (g+1) T.card S.card other edgesOther thetaTokens charged covers empty (by omega)
  obtain ⟨a,b,ne,hs⟩ := Finset.card_eq_two.mp two
  have h := partition a b hs ne zero
  have ha : a ∈ S := by simp [hs]
  have hb : b ∈ S := by simp [hs]
  exact remainder a b (st a ha) (st b hb) ne h.1 T four sep th h.2
end ModulePacking9829
