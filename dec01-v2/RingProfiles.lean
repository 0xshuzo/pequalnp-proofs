import Mathlib

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RingFrontier

abbrev Clause := Finset (ℕ × Bool)

def Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C

def Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))

def Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))

abbrev Bank := Array Clause

def resolv (P N : Clause) (x : ℕ) := P.erase (x,true) ∪ N.erase (x,false)

def clean (z : Clause) : Prop := ∀ p ∈ z, (p.1,!p.2) ∉ z

instance (z : Clause) : Decidable (clean z) := inferInstanceAs (Decidable (∀ p ∈ z, (p.1,!p.2) ∉ z))

def exec (w : ℕ) (P N : Clause) (x : ℕ) : Option Clause :=
  let c := resolv P N x
  if (x,true)∈P ∧ (x,false)∈N ∧ clean c ∧ c.card ≤ w then some c else none

def cmd (w : ℕ) (bank : Bank) (p n x : ℕ) : Option Bank := do
  let a ← bank[p]?
  let b ← bank[n]?
  let c ← exec w a b x
  return bank.push c

theorem exec_sound (w : ℕ) (P N c : Clause) (x : ℕ) (out : exec w P N x = some c)
    (R : Clause → Prop)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈resolv P N x ∧ (y,false)∈resolv P N x) →
      (resolv P N x).card ≤ w → R (resolv P N x)) (hp : R P) (hn : R N) : R c := by
  by_cases h : (x,true) ∈ P ∧ (x,false) ∈ N ∧ clean (resolv P N x) ∧ (resolv P N x).card ≤ w
  · have eq : resolv P N x = c := by simpa [exec,h] using out
    subst c
    rcases h with ⟨a,b,f,g⟩
    apply rule P N x hp hn a b _ g
    rintro ⟨v,h₁,h₂⟩
    exact f (v,true) h₁ h₂
  · simp [exec,h] at out

theorem cmd_sound (w i j x : ℕ) (a b : Bank) (out : cmd w a i j x = some b)
    (R : Clause → Prop) (old : ∀ c ∈ a, R c)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈resolv P N x ∧ (y,false)∈resolv P N x) →
      (resolv P N x).card ≤ w → R (resolv P N x)) : ∀ c ∈ b, R c := by
  cases ei : a[i]? with
  | none => simp [cmd,ei] at out
  | some P =>
    cases ej : a[j]? with
    | none => simp [cmd,ei,ej] at out
    | some N =>
      cases ec : exec w P N x with
      | none => simp [cmd,ei,ej,ec] at out
      | some z =>
        have eq : a.push z=b := by simpa [cmd,ei,ej,ec] using out
        subst b
        intro c hc
        rcases Array.mem_push.mp hc with h|h
        · exact old _ h
        · subst c
          exact exec_sound w P N z x ec R rule (old _ (Array.mem_of_getElem? ei)) (old _ (Array.mem_of_getElem? ej))

def decode (x : ℕ) := (x%65536,x/65536%65536,x/4294967296)

def applyOps (w : ℕ) : List ℕ → Bank → Option Bank
  | [],a => some a
  | t::ts,a => do
    let e:=decode t
    let b ← cmd w a e.1 e.2.1 e.2.2
    applyOps w ts b

def ended (w : ℕ) (F : List Clause) (ops : List ℕ) : Bool :=
  match applyOps w ops F.toArray with
  | some b => decide ((∅ : Clause) ∈ b)
  | none => false

theorem apply_sound (w : ℕ) (ts : List ℕ) (R : Clause → Prop)
    (rule : ∀ P N x, R P → R N → (x,true)∈P → (x,false)∈N →
      (¬ ∃ y : ℕ, (y,true)∈resolv P N x ∧ (y,false)∈resolv P N x) →
      (resolv P N x).card ≤ w → R (resolv P N x)) (a b : Bank)
    (out : applyOps w ts a=some b) (old : ∀c∈a,R c) : ∀c∈b,R c := by
  induction ts generalizing a with
  | nil =>
    have eq : a=b := by simpa [applyOps] using out
    subst b;exact old
  | cons t ts ih =>
    let e:=decode t
    cases h : cmd w a e.1 e.2.1 e.2.2 with
    | none =>
      change (cmd w a e.1 e.2.1 e.2.2 >>= applyOps w ts) = some b at out
      simp [h] at out
    | some a' =>
      have next : applyOps w ts a'=some b := by
        change (cmd w a e.1 e.2.1 e.2.2 >>= applyOps w ts) = some b at out
        simpa [h] using out
      exact ih a' next (cmd_sound w _ _ _ a a' h R old rule)


def goalsAccepted (w : ℕ) (F : List Clause) (ops : List ℕ) (goals : List (ℕ × Clause)) : Bool :=
  match applyOps w ops F.toArray with
  | none => false
  | some bank => goals.all fun g => decide (bank[g.1]? = some g.2)

theorem goals_sound (w : ℕ) (F : List Clause) (ops : List ℕ) (goals : List (ℕ × Clause))
    (ok : goalsAccepted w F ops goals = true) (g : ℕ × Clause) (hg : g ∈ goals) : Der F w g.2 := by
  intro R ax rule
  cases h : applyOps w ops F.toArray with
  | none => simp [goalsAccepted, h] at ok
  | some b =>
    have all := apply_sound w ops R rule F.toArray b h (fun c hc => ax c (by simpa using hc))
    have members : goals.all (fun e => decide (b[e.1]? = some e.2)) = true := by
      simpa [goalsAccepted, h] using ok
    have read : b[g.1]? = some g.2 := of_decide_eq_true (List.all_eq_true.mp members g hg)
    exact all g.2 (Array.mem_of_getElem? read)

def certificate : List ℕ := [21475295259,
  107389059279,
  111670984712,
  197582127332,
  42949738507,
  64438730949,
  150326280249,
  154631799002,
  13172736,
  38678691850,
  81617486194,
  34384052233,
  120272781685,
  77322453364,
  163233333287,
  30089281544,
  115977748857,
  73027420536,
  158938628134,
  25794576391,
  111682716029,
  197593530415,
  68732387708,
  154643988517,
  240533700993,
  240521970044,
  21499936774,
  107387683204,
  193299021870,
  64437354882,
  150349479972,
  236238668168,
  236240044418,
  17205428229,
  103092650379,
  189004513325,
  274893963661,
  193298628675,
  60142322057,
  146055102499,
  231943635345,
  317853925451,
  12910985220,
  98797617556,
  184710135852,
  270598930838,
  55847289235,
  141760659490,
  227648602521,
  313559482442,
  8616607747,
  94502584732,
  180415692843,
  266303898014,
  352214515795,
  51552256411,
  137466282017,
  223353569698,
  309265104969,
  395154882980,
  4322230274,
  90207551910,
  176121380906,
  262008865192,
  347920203858,
  47257223589,
  133171970080,
  219058536876,
  304970793032,
  390859850158,
  27918336,
  85913829808,
  171827068989,
  257715143090,
  343625891941,
  429516456372,
  42949738927,
  128877723679,
  214763504055,
  300676546631,
  386564817337,
  472475369583,
  81633018226,
  167518142908,
  253432234044,
  339319456190,
  425231056996,
  511120769472,
  38678692283,
  124583542814,
  210468471235,
  296382365766,
  382269784517,
  468181188718,
  163223110081,
  163233333697,
  249138053179,
  249137987643,
  335024423371,
  335024423370,
  420937007203,
  420936941667,
  506825736654,
  506825736655,
  592735895691,
  592735961227,
  120288903197,
  120288903541,
  206173438421,
  206173438420,
  292088578117,
  292088643653,
  377974751705,
  377974751704,
  463887597677,
  463887532141,
  549776064988,
  549776064989,
  120288903539,
  73045049810,
  158928077281,
  158938628577,
  244844724282,
  330729390564,
  416643612770,
  502530703846,
  588442435722,
  158938431954,
  163233137089,
  30096097759,
  115996295196,
  201878405612,
  287795118148,
  373679718894,
  459593941100,
  545481032176,
  115995443574,
  330729390561,
  111692939645,
  30089281900,
  115988038006,
  373679718898,
  201878405611,
  287795773508,
  115997147637,
  201896362489,
  287795970116,
  30097997832,
  373679718908,
  459594858604,
  459594924140,
  545481032191,
  545481032192,
  154643988848,
  73038627192,
  244844790147,
  244845838394,
  330729390597,
  158947607046,
  416645840994,
  416645906530,
  502530703881,
  502530703882,
  588444795018,
  588444860554,
  25803423751,
  25803489287,
  25803424106,
  111682716175,
  111701721617,
  197601264144,
  283502576015,
  197583372819,
  283502706755,
  369384686101,
  283502837827,
  369384686103,
  455301660779,
  369384686105,
  455301791851,
  541185999387,
  455301922923,
  541185999389,
  627100745875,
  541185999391,
  627100876947,
  627101008019,
  68732387854,
  68732387853,
  68743528973,
  154654867493,
  154654933480,
  240554148355,
  326443336232,
  240554410041,
  326434357802,
  412353232993,
  326434357804,
  412353364065,
  498235671086,
  412353495137,
  498235671088,
  584152318089,
  498235671090,
  584152449161,
  670036984372,
  584152580233,
  670036984374,
  670036984376]
def targets : List (ℕ × Clause) := [(0, {(0, true)}),
  (432, {(80, false), (40, false), (20, true), (60, true), (100, true)}),
  (416, {(81, false), (41, false), (1, false), (21, true), (61, true)}),
  (407, {(82, false), (42, false), (2, false), (22, true), (62, true)}),
  (398, {(43, false), (3, false), (23, true), (63, true)}),
  (390, {(44, false), (4, false), (24, true), (64, true)}),
  (383, {(45, false), (5, false), (25, true)}),
  (548, {(145, false), (105, false), (65, false), (25, false), (45, true), (85, true), (125, true)}),
  (545, {(145, false), (105, false), (65, false), (5, false), (25, true), (85, true), (125, true)}),
  (547, {(145, false), (105, false), (65, false), (5, false), (45, true), (85, true), (125, true)}),
  (378, {(46, false), (6, false), (26, true)}),
  (497, {(146, false), (106, false), (66, false), (26, false), (46, true), (86, true), (126, true)}),
  (513, {(146, false), (106, false), (66, false), (6, false), (26, true), (86, true), (126, true)}),
  (514, {(146, false), (106, false), (66, false), (6, false), (46, true), (86, true), (126, true)}),
  (374, {(7, false), (27, true)}),
  (491, {(107, false), (67, false), (27, false), (47, true), (87, true), (127, true)}),
  (498, {(107, false), (67, false), (7, false), (47, true), (87, true), (127, true)}),
  (371, {(8, false), (28, true)}),
  (455, {(108, false), (68, false), (28, false), (48, true), (88, true), (128, true)}),
  (480, {(108, false), (68, false), (8, false), (48, true), (88, true), (128, true)}),
  (366, {(9, false)}),
  (450, {(109, false), (69, false), (29, false), (49, true), (89, true)}),
  (1, {(10, false)}),
  (438, {(110, false), (70, false), (30, false), (50, true), (90, true)}),
  (421, {(71, false), (31, false), (11, true), (51, true), (91, true)}),
  (411, {(72, false), (32, false), (12, true), (52, true), (92, true)}),
  (403, {(73, false), (33, false), (13, true), (53, true)}),
  (393, {(74, false), (34, false), (14, true), (54, true)}),
  (386, {(35, false), (15, true), (55, true)}),
  (569, {(135, false), (95, false), (55, false), (15, true), (75, true), (115, true), (155, true)}),
  (570, {(135, false), (95, false), (55, false), (35, true), (75, true), (115, true), (155, true)}),
  (567, {(135, false), (95, false), (35, false), (15, true), (75, true), (115, true), (155, true)}),
  (380, {(36, false), (16, true), (56, true)}),
  (526, {(136, false), (96, false), (56, false), (16, true), (76, true), (116, true), (156, true)}),
  (488, {(136, false), (96, false), (56, false), (36, true), (76, true), (116, true), (156, true)}),
  (525, {(136, false), (96, false), (36, false), (16, true), (76, true), (116, true), (156, true)}),
  (376, {(37, false), (17, true)}),
  (489, {(137, false), (97, false), (57, false), (17, true), (77, true), (117, true)}),
  (481, {(137, false), (97, false), (57, false), (37, true), (77, true), (117, true)}),
  (372, {(38, false), (18, true)}),
  (490, {(138, false), (98, false), (58, false), (18, true), (78, true), (118, true)}),
  (449, {(138, false), (98, false), (58, false), (38, true), (78, true), (118, true)}),
  (370, {(19, true)}),
  (444, {(99, false), (59, false), (39, true), (79, true), (119, true)})]
private theorem certificate_valid : goalsAccepted 7 (Cls (Ring 9 20) 0 10) certificate targets = true := by decide +kernel

theorem physical_profiles (g : ℕ × Clause) (h : g ∈ targets) :
    Der (Cls (Ring 9 20) 0 10) 7 g.2 :=
  goals_sound 7 _ certificate targets certificate_valid g h

def allowed (c a : ℕ) : Bool := targets.all fun g =>
  decide (∃ l ∈ g.2, l.1 % 20 ≠ c ∨ a.testBit (l.1 / 20) = l.2)
def domains : Array ℕ := #[8938538619960207108431682684888752157467785154834826641892537713381353997344629374899803240942391002046482094284618885094519502574948581300167849829640874,
  13401261148725280524549309736509531537354428534663796573598914501019299520415576042429603599819676707339141035933680164099144718398542849401209729386020863,
  13401261148725280524549309736509531537354428534663796573598914501019299520415576042429603599819676707339141035933680164099144718398542849401209729386020863,
  13401261048829326891178719149423629188804164177100229547890843751401643537985924278957094257310241477439233338014639441353069971554603435892290277116739551,
  13401261048829326891178719149423629188804164177100229547890843751401643537985924278957094257310241477439233338014639441353069971554603435892290277116739551,
  11725259483832153541980421254654597299024292910328186329415554390730187325094637812150995538556371130748969112159312117838613974429978561882108873622413279,
  11725259483832153541980421254654597299024292910328186329415554390730187325094637812150995538556371130748969112159312117838613974429978561882108873622413279,
  11620100205950250819630821145236165662829330873560748067198892188699133544180601637395368760196120802983465595487087377805255415020944575764840695990181341,
  11620100205950250819630821145236165662829330873560748067198892188699133544180601637395368760196120802983465595487087377805255415020944575764840695990181341,
  4469266113310350176281963224687862851739896120587909530272664291286029428081016194908207371325566922786030792729929057606550793255782130775496875838887253,
  4469266113310350176281963224687862851739896120587909530272664291286029428081016194908207371325566922786030792729929057606550793255782130775496875838887253,
  13407804733272080831715126211456970973870906378558248555065297455956772592324690545681575337864976070892985524777182922979361983805885337661011176389082111,
  13407804733272080831715126211456970973870906378558248555065297455956772592324690545681575337864976070892985524777182922979361983805885337661011176389082111,
  13198307734317950430924237837174904089872913228843150823076595289477908283269620645768912990753721019664479212687394546831868722576966280213845748547058687,
  13198307734317950430924237837174904089872913228843150823076595289477908283269620645768912990753721019664479212687394546831868722576966280213845748547058687,
  13197489374178791654874824606077126972538513023406614666134310333308419319662703829428368634128157633336385097742206974101184972407781030517786458243988475,
  13197489374178791654874824606077126972538513023406614666134310333308419319662703829428368634128157633336385097742206974101184972407781030517786458243988475,
  9832392481955618102761117361145026550201328351706571879566112996316195444792471296922021717617300402848033117476259028863365810570354013115132321822653371,
  9832392481955618102761117361145026550201328351706571879566112996316195444792471296922021717617300402848033117476259028863365810570354013115132321822653371,
  8938538619960207108431682684888752157467785154834826641892537713381353997344629374899803240942391002046482094284618885094519502574948581300167849829640874]
private theorem domain0 : ∀ a : Fin 512, allowed 0 a.val = domains[0]!.testBit a.val := by decide +kernel
private theorem domain1 : ∀ a : Fin 512, allowed 1 a.val = domains[1]!.testBit a.val := by decide +kernel
private theorem domain2 : ∀ a : Fin 512, allowed 2 a.val = domains[2]!.testBit a.val := by decide +kernel
private theorem domain3 : ∀ a : Fin 512, allowed 3 a.val = domains[3]!.testBit a.val := by decide +kernel
private theorem domain4 : ∀ a : Fin 512, allowed 4 a.val = domains[4]!.testBit a.val := by decide +kernel
private theorem domain5 : ∀ a : Fin 512, allowed 5 a.val = domains[5]!.testBit a.val := by decide +kernel
private theorem domain6 : ∀ a : Fin 512, allowed 6 a.val = domains[6]!.testBit a.val := by decide +kernel
private theorem domain7 : ∀ a : Fin 512, allowed 7 a.val = domains[7]!.testBit a.val := by decide +kernel
private theorem domain8 : ∀ a : Fin 512, allowed 8 a.val = domains[8]!.testBit a.val := by decide +kernel
private theorem domain9 : ∀ a : Fin 512, allowed 9 a.val = domains[9]!.testBit a.val := by decide +kernel
private theorem domain10 : ∀ a : Fin 512, allowed 10 a.val = domains[10]!.testBit a.val := by decide +kernel
private theorem domain11 : ∀ a : Fin 512, allowed 11 a.val = domains[11]!.testBit a.val := by decide +kernel
private theorem domain12 : ∀ a : Fin 512, allowed 12 a.val = domains[12]!.testBit a.val := by decide +kernel
private theorem domain13 : ∀ a : Fin 512, allowed 13 a.val = domains[13]!.testBit a.val := by decide +kernel
private theorem domain14 : ∀ a : Fin 512, allowed 14 a.val = domains[14]!.testBit a.val := by decide +kernel
private theorem domain15 : ∀ a : Fin 512, allowed 15 a.val = domains[15]!.testBit a.val := by decide +kernel
private theorem domain16 : ∀ a : Fin 512, allowed 16 a.val = domains[16]!.testBit a.val := by decide +kernel
private theorem domain17 : ∀ a : Fin 512, allowed 17 a.val = domains[17]!.testBit a.val := by decide +kernel
private theorem domain18 : ∀ a : Fin 512, allowed 18 a.val = domains[18]!.testBit a.val := by decide +kernel
private theorem domain19 : ∀ a : Fin 512, allowed 19 a.val = domains[19]!.testBit a.val := by decide +kernel
theorem exact_profiles (c : Fin 20) (a : Fin 512) :
    allowed c.val a.val = domains[c.val]!.testBit a.val := by
  fin_cases c
  · exact domain0 a
  · exact domain1 a
  · exact domain2 a
  · exact domain3 a
  · exact domain4 a
  · exact domain5 a
  · exact domain6 a
  · exact domain7 a
  · exact domain8 a
  · exact domain9 a
  · exact domain10 a
  · exact domain11 a
  · exact domain12 a
  · exact domain13 a
  · exact domain14 a
  · exact domain15 a
  · exact domain16 a
  · exact domain17 a
  · exact domain18 a
  · exact domain19 a

end RingFrontier
