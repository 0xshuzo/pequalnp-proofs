import Mathlib

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RingEscapeCost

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

def sat (assignment : ℕ) (c : Clause) : Prop :=
  ∃ l ∈ c, assignment.testBit l.1 = l.2

instance (assignment : ℕ) (c : Clause) : Decidable (sat assignment c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, assignment.testBit l.1 = l.2))

theorem resolution_sound (F : List Clause) (w : ℕ) (c : Clause) (m : ℕ)
    (ok : ∀ a ∈ F, sat m a) (der : Der F w c) : sat m c := by
  apply der (sat m) ok
  intro p n x hp hn _ _ _ _
  cases hx : m.testBit x
  · obtain ⟨l,hl,he⟩ := hp
    have ne : l ≠ (x,true) := by
      intro h
      subst l
      simp [hx] at he
    exact ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩
  · obtain ⟨l,hl,he⟩ := hn
    have ne : l ≠ (x,false) := by
      intro h
      subst l
      simp [hx] at he
    exact ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,hl⟩), he⟩





def gs : List Clause := [{(20, true), (40, false), (60, true), (80, false), (120, true), (140, false), (160, true)}, {(20, true), (40, false), (60, true), (100, false), (120, true), (140, false), (160, true)}, {(20, true), (40, false), (80, true), (100, false), (120, true), (140, false), (160, true)}, {(20, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)}, {(40, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)}]

def boundary : List Clause := [{(0, true)}, {(80, false), (40, false), (20, true), (60, true), (100, true)}, {(81, false), (41, false), (1, false), (21, true), (61, true)}, {(82, false), (42, false), (2, false), (22, true), (62, true)}, {(43, false), (3, false), (23, true), (63, true)}, {(44, false), (4, false), (24, true), (64, true)}, {(45, false), (5, false), (25, true)}, {(145, false), (105, false), (65, false), (25, false), (45, true), (85, true), (125, true)}, {(145, false), (105, false), (65, false), (5, false), (25, true), (85, true), (125, true)}, {(145, false), (105, false), (65, false), (5, false), (45, true), (85, true), (125, true)}, {(46, false), (6, false), (26, true)}, {(146, false), (106, false), (66, false), (26, false), (46, true), (86, true), (126, true)}, {(146, false), (106, false), (66, false), (6, false), (26, true), (86, true), (126, true)}, {(146, false), (106, false), (66, false), (6, false), (46, true), (86, true), (126, true)}, {(7, false), (27, true)}, {(107, false), (67, false), (27, false), (47, true), (87, true), (127, true)}, {(107, false), (67, false), (7, false), (47, true), (87, true), (127, true)}, {(8, false), (28, true)}, {(108, false), (68, false), (28, false), (48, true), (88, true), (128, true)}, {(108, false), (68, false), (8, false), (48, true), (88, true), (128, true)}, {(9, false)}, {(109, false), (69, false), (29, false), (49, true), (89, true)}, {(10, false)}, {(110, false), (70, false), (30, false), (50, true), (90, true)}, {(71, false), (31, false), (11, true), (51, true), (91, true)}, {(72, false), (32, false), (12, true), (52, true), (92, true)}, {(73, false), (33, false), (13, true), (53, true)}, {(74, false), (34, false), (14, true), (54, true)}, {(35, false), (15, true), (55, true)}, {(135, false), (95, false), (55, false), (15, true), (75, true), (115, true), (155, true)}, {(135, false), (95, false), (55, false), (35, true), (75, true), (115, true), (155, true)}, {(135, false), (95, false), (35, false), (15, true), (75, true), (115, true), (155, true)}, {(36, false), (16, true), (56, true)}, {(136, false), (96, false), (56, false), (16, true), (76, true), (116, true), (156, true)}, {(136, false), (96, false), (56, false), (36, true), (76, true), (116, true), (156, true)}, {(136, false), (96, false), (36, false), (16, true), (76, true), (116, true), (156, true)}, {(37, false), (17, true)}, {(137, false), (97, false), (57, false), (17, true), (77, true), (117, true)}, {(137, false), (97, false), (57, false), (37, true), (77, true), (117, true)}, {(38, false), (18, true)}, {(138, false), (98, false), (58, false), (18, true), (78, true), (118, true)}, {(138, false), (98, false), (58, false), (38, true), (78, true), (118, true)}, {(19, true)}, {(99, false), (59, false), (39, true), (79, true), (119, true)}]



def numbered : List (Clause × ℕ) := (Cls (Ring 9 20) 0 10).zipIdx
def restriction (I : Finset ℕ) : List Clause :=
  ((numbered.filter fun a => decide (a.2 ∈ I)).map Prod.fst) ++ boundary

def ownerData : Array ℕ := #[39, 39, 0, 1, 2, 3, 4, 38, 37, 35, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 36, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 5, 6, 7, 8, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 9, 38, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 10, 11, 12, 13, 14, 38, 37, 35, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 36, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 15, 16, 17, 18, 19, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 36, 35, 38, 37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 20, 21, 22, 23, 24, 36, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 35, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 25, 26, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 27, 28, 29, 36, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 30, 31, 32, 33, 34, 36, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 35, 36, 37, 38, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39]
def owner (i : ℕ) := ownerData[i]?.getD 39
def modelData : Array ℕ := #[1461500243535657236767874011305537919731186008065, 1461500243535657236767874011305537919731186008067, 1461500243535657236767874011305537919731186008071, 1461500243535657236767874011314761291768040783887, 1461500243535657236767874011370101523989169438751, 1461500243535657236767874011305537913134141407263, 1461500243535657236767874011305537915333164662815, 1461500243535657236767874011305537893343007604863, 1461500243535657236767874011314761274175955402879, 1461500243535657236767874011333207930289036722687, 1461500243535657229161999424183502272409010438655, 1461500243535657231697300624639961075402416849407, 1461500243535657206344375662845065341000334443007, 1461500243535657216485580464670900552973960086015, 1461500243535657115073880617491317615365630460415, 1461491880788109137989040522546656741676793987583, 1461494668381258954316933214511440822721982235135, 1461466792545464841652540056297683218071468638719, 1461477942918064106964110824156819542252221628927, 1461366439574887656306538191301789123650167243263, 1461500243535657236767874011305537919731192299527, 1461500243535657236767874011305537919731190202375, 1461500243535657236767874011305537919731211173919, 1461500243535657236767874011314761291768057561119, 1461500243535657236767874011370101523989270102143, 1461500243535657236767881264867373110145696923775, 1461500243535657236767878847013428037878133817471, 1461500243535657236767903025552878681389229670911, 1461500243535657236767893354146321764355832021503, 1461500243535657236767990068322570976921211372031, 1461500243543632574319085158082488183362016510463, 1461500243540974118327515326336680569241455821311, 1461500243567558586972718598441008984812358730239, 1461500243556924763006439271457778528330115973631, 1461500243663262637587252359875092190613727609343, 20461032679208665535250116347314948263094688153855, 5846016305984706782684303177909479569755243806847, 81844134898224385733480314795615306576280804655231, 23384069404988268924203283072283517117959659585599]
def model (i : ℕ) := modelData[i]?.getD 0
def escapeGoal : Clause := gs[0]?.getD ∅
private theorem tested : ∀ i : Fin 39, ¬ sat (model i.val) escapeGoal ∧
    (∀ a ∈ boundary, sat (model i.val) a) ∧
    ∀ a ∈ numbered, owner a.2 ≠ i.val → sat (model i.val) a.1 := by decide +kernel



theorem common_floor (indices : Finset ℕ) (w : ℕ)
    (der : Der (restriction indices) w escapeGoal) : 39 ≤ indices.card := by
  have hit : ∀ i : Fin 39, ∃ j : ↥indices, owner j.val = i.val := by
    intro i
    by_contra hn
    apply (tested i).1
    apply resolution_sound _ _ _ _ _ der
    intro c hc
    rcases List.mem_append.mp hc with sel | free
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp sel
      obtain ⟨hraw,hactive⟩ := List.mem_filter.mp ha
      apply (tested i).2.2 a hraw
      intro eq
      exact hn ⟨⟨a.2,of_decide_eq_true hactive⟩,eq⟩
    · exact (tested i).2.1 c free
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext ((hf i).symm.trans ((congrArg (fun v : ↥indices => owner v.val) h).trans (hf j)))
  simpa using Fintype.card_le_of_injective f inj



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





def chosen39 : Finset ℕ := {2, 3, 4, 5, 6, 42, 43, 44, 45, 66, 102, 103, 104, 105, 106, 142, 143, 144, 145, 146, 202, 203, 204, 205, 206, 242, 243, 264, 265, 266, 302, 303, 304, 305, 306, 342, 343, 344, 345}
def trace39 : List ℕ := [4295032832, 90195623957, 90195623942, 261994643482, 433792417802, 519693008927, 519693008912, 691492028452, 8590065665, 438088433675, 438087450635, 12886409218, 98785689608, 442382483468, 442383794188, 614181502993, 700082094118, 17180131331, 360779087901, 532578107426, 618476535826, 39, 429497385000, 90195623977, 8592687105, 270584774699, 274878496812, 107375755311, 5439527, 94494785558, 180389085269, 176099229701, 176099295237, 429502431272, 523991777312, 609886470233, 605596221455, 605596286991, 94494785627, 356488314893, 523991777373, 270589558827, 618481975394, 704381124711, 4300472424, 433797464169, 433797726313, 261994643562, 94494785643, 17187012611, 21482045540, 8596095087, 4302307432, 266293608561, 180394852466, 438092955764, 438093021300, 433799364713, 695790600310, 12891979897, 4302897256, 442389627003, 433799757929, 695792566397, 695792566398, 4303487080, 266295509123, 279181590660, 94497603718, 180397473906, 176102572037, 94497603721, 523994398858, 523994398859, 609894531191, 605599629327, 4304273512, 12893028495, 433801134185, 609894924407, 176103358469, 4304732264, 12894732431, 98794209431, 184693686425, 528291266707, 528291266716, 98794209439, 98794209440, 528291266722, 347903033473, 347903033489, 347903033499, 347903033505, 180399374450, 103090094245, 614191333534, 347903033513, 184694735001, 184694800537, 442392903854, 352198918317, 352198918320, 188990226599, 532587741198, 446688526511, 356494344373, 446688854201, 356494344380, 360789639354, 365084737728, 536882905281, 450984280254, 622783037619]
private theorem replay39 : goalsAccepted 9 (restriction chosen39) trace39 [(196, escapeGoal)] = true := by decide +kernel
theorem witness39 : ∃ I : Finset ℕ, I.card = 39 ∧ Der (restriction I) 9 escapeGoal := by
  refine ⟨chosen39, ?_, ?_⟩
  · decide +kernel
  · exact goals_sound _ _ _ _ replay39 (196,escapeGoal) (by simp)
def chosen40 : Finset ℕ := {2, 3, 4, 5, 6, 42, 43, 44, 45, 66, 102, 103, 104, 105, 106, 142, 143, 144, 145, 146, 202, 203, 204, 205, 206, 242, 243, 244, 264, 265, 266, 302, 303, 304, 305, 306, 342, 343, 344, 345}
def trace40 : List ℕ := [274878496813, 107375755312, 21480407044, 279178510420, 365074186327, 450977333262, 536873205849, 622776156179, 270584840236, 17185832963, 103080722525, 188984721416, 360783282271, 446682890253, 532578173025, 618481713170, 704377192547, 352189087772, 700082159716, 270589558828, 614187008017, 528283140200, 442388512780, 356489035882, 184690606087, 98785689708, 12892045314, 347895103499, 8597143553, 94490656880, 180396032006, 266289676402, 438094200943, 523988107380, 609893023760, 695787126902, 40, 429497385001, 691492094071, 4302962808, 90195624059, 176101785605, 261994643581, 433799954553, 519693074559, 605598777359]
private theorem replay40 : goalsAccepted 8 (restriction chosen40) trace40 [(129, escapeGoal)] = true := by decide +kernel
theorem witness40 : ∃ I : Finset ℕ, I.card = 40 ∧ Der (restriction I) 8 escapeGoal := by
  refine ⟨chosen40, ?_, ?_⟩
  · decide +kernel
  · exact goals_sound _ _ _ _ replay40 (129,escapeGoal) (by simp)
theorem first_price :
    (∀ I w, Der (restriction I) w escapeGoal → 39 ≤ I.card) ∧
    (∃ I : Finset ℕ, I.card = 39 ∧ Der (restriction I) 9 escapeGoal) ∧
    (∃ I : Finset ℕ, I.card = 40 ∧ Der (restriction I) 8 escapeGoal) :=
  ⟨common_floor,witness39,witness40⟩
end RingEscapeCost
