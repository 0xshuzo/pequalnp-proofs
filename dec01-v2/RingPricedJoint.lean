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

def ownerData : Array ℕ := #[55, 55, 0, 1, 2, 3, 4, 52, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 5, 6, 7, 8, 9, 54, 51, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 10, 11, 12, 13, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 14, 15, 16, 17, 18, 54, 52, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 19, 20, 21, 22, 23, 54, 51, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 52, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 24, 25, 26, 27, 28, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 52, 51, 54, 53, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 29, 30, 31, 32, 33, 51, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 51, 34, 35, 36, 37, 38, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 39, 40, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 41, 42, 43, 44, 45, 51, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 46, 47, 48, 49, 50, 52, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 51, 52, 53, 54, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55, 55]

def owner (i : ℕ) := ownerData[i]?.getD 55

def modelData : Array ℕ := #[1461500243535657236767874011303232077821483941889, 1461500243535657236767874011303232077821483941891, 1461500243535657236767874011303232077821483941895, 1461500243535657236767874011303232077821483941903, 1461500243535657236767874011303232077821483941919, 1461500243535657236767874011303232078371240804353, 1461500243535657236767874011303232078371242901505, 1461500243535657236767874011303232077821490233351, 1461500243535657236767874011303232077821498621959, 1461500243535657236767874011303232077821515399175, 1461500243535657236767872802379718298504966701087, 1461500243535657236767874011298620421489895669791, 1461500243535657236767874011270950388942290550911, 1461500243535657236767874011284785452495130853503, 1461500243535657236767874011296314575182153383943, 1461500243535657236767874011298620418191367077895, 1461500243535657236767874011275562067264168001543, 1461500243535657236767874011284785439301022777351, 1461500243535657236767874011192552035592226471943, 1461500243535657229161999424042846377712200187911, 1461500243535657231697300624499305180705606598663, 1461500243535657206344375662261689277384355217415, 1461500243535657216485580464087524489357980860423, 1461500243535657115073880615137060876072975335431, 1461491880788109137989040520192400002384138862599, 1461494668381258954316933212157184083429327110151, 1461466792545464841652540046859903776072109916167, 1461477942918064106964110814719040100252862906375, 1461366439574887656306538153529918870823994130439, 1461500243535657236767874011303232085518071627783, 1461500243535657236767874011303232082219534647303, 1461500243535657236767874011303232108607834685471, 1461500243535657236767874011303232095413686763551, 1461500243535657236767874011303232200966886916223, 1461500243535657236767874011303232084418560000007, 1461500243535657236767874011303232082219536744455, 1461500243535657236767874011303232104209794465799, 1461500243535657236767874011303232095413701443591, 1461500243535657236767874011303232183374732328967, 1461500243535657236767881264867373110145696923775, 1461500243535657236767877638087608423248959111295, 1461500243535657236767881264830479755039216238599, 1461500243535657236767878846978840525780866826247, 1461500243535657236767903025412222786692419420167, 1461500243535657236767893354005665869659021770759, 1461500243535657236767990067739194913305232146439, 1461500243543632574319085157499112119746037284871, 1461500243540974118327515325753304505625476595719, 1461500243567558586972718596086752245519703605255, 1461500243556924763006439269103521789037460848647, 1461500243663262637587252350437312748614368886791, 20461032679208665372990915680288716916274843091071, 5846016305984706782684224597738122121498182811711, 81844134898224385895739591624976243920448491356287, 23384069404988268924203281863365767919777937358855]

def model (i : ℕ) := modelData[i]?.getD 0

def goalIdData : Array ℕ := #[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 0, 3]

def goalId (i : ℕ) := goalIdData[i]?.getD 0

def pick (i : ℕ) : Clause := gs[goalId i]?.getD ∅
private theorem tested : ∀ i : Fin 55, pick i.val ∈ gs ∧ ¬ sat (model i.val) (pick i.val) ∧
    (∀ a ∈ boundary, sat (model i.val) a) ∧
    ∀ a ∈ numbered, owner a.2 ≠ i.val → sat (model i.val) a.1 := by decide +kernel



theorem common_floor (indices : Finset ℕ) (w : ℕ)
    (der : ∀ g ∈ gs, Der (restriction indices) w g) : 55 ≤ indices.card := by
  have hit : ∀ i : Fin 55, ∃ j : ↥indices, owner j.val = i.val := by
    intro i
    by_contra hn
    apply (tested i).2.1
    apply resolution_sound _ _ _ _ _ (der _ (tested i).1)
    intro c hc
    rcases List.mem_append.mp hc with sel | free
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp sel
      obtain ⟨hraw,hactive⟩ := List.mem_filter.mp ha
      apply (tested i).2.2.2 a hraw
      intro eq
      exact hn ⟨⟨a.2,of_decide_eq_true hactive⟩,eq⟩
    · exact (tested i).2.2.1 c free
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





def chosen : Finset ℕ := {2, 3, 4, 5, 6, 22, 23, 24, 25, 26, 42, 43, 44, 45, 62, 63, 64, 65, 66, 102, 103, 104, 105, 106, 142, 143, 144, 145, 146, 202, 203, 204, 205, 206, 222, 223, 224, 225, 226, 242, 243, 262, 263, 264, 265, 266, 302, 303, 304, 305, 306, 342, 343, 344, 345}

def trace : List ℕ := [188980723750, 365075169344, 107380670525, 279179427858, 193280147558, 21481586692, 450978381847, 536874188905, 622777204764, 184684445713, 103081312316, 17186881539, 17187012611, 103081312366, 188985835628, 274885247089, 360780136562, 446684135446, 532579156084, 618482958363, 704378175606, 266289020940, 700083142775, 184687460472, 614188253210, 528284123259, 442389757973, 356485103741, 270591197306, 98786279551, 12893290498, 352191119489, 347896086548, 8598454273, 94491246724, 180397342731, 266290593926, 438095511683, 523989090440, 609894334489, 695788109962, 55, 429497974840, 691493077131, 4304273548, 90196213903, 176103096330, 261995561105, 433801265293, 519694057619, 605600088088, 261995757608, 94491246650, 8598388737, 266297802903, 94491246744, 8599961601, 180398718987, 180398784523, 352197607580, 438097018900, 523989090463, 609895841817, 695788109985, 343599939625, 90196213817, 691493077154, 262003687588, 4305780876, 4305846412, 90196213927, 176104669194, 176104734730, 347903492267, 433802969107, 519694057645, 605601792024, 103079804932, 274879086652, 193276018750, 107376345151, 21478965424, 21486567428, 107385847988, 279184736433, 279184801810, 365075169463, 365075169464, 450983690263, 450983755799, 536874188987, 536874188988, 622782644252, 622782709788, 98786672672, 17192452099, 17192386563, 103091863747, 188991406274, 274890817553, 360780136646, 446689640470, 532579156168, 618488463387, 704378175690, 700083142859, 614193692698, 528284123341, 442395131925, 356485103823, 270596571152, 184685953233, 180397015250, 12898729986, 176094380047, 8603828225, 94491246806, 180397342933, 266302062808, 352190071001, 438100951060, 523989090523, 609899773977, 695788110045, 257698955274, 691493077214, 4309647500, 90196213985, 605605199896, 176103096543, 519694057699, 605605330968, 433806704659, 519694057702, 347895038183, 433806901267, 262008275178, 107385847817, 279188340754, 365075169517, 450987163671, 536874189039, 622785986588, 12885098504, 17186881778, 103095009523, 188980986100, 274893963281, 360780136694, 446692786198, 532579156216, 618491609115, 704378175738, 180390658084, 700083142907, 614196903962, 528284123390, 442398343189, 356485103872, 270599782416, 270591197200, 184685953282, 184700109058, 98801287175, 94506451156, 90196607006, 8607170561, 94506582168, 180406059273, 266305470479, 352190071052, 438104293396, 523989090574, 609903116313, 695788110096, 171800592418, 691493077265, 4312989836, 605605134360, 605608476696, 519694057749, 519694057750, 433809981459, 433810046995, 347895038233, 347895038234, 262011551758, 262011617294, 90212270365, 176112468254, 4295032838, 8603828513, 94506451234, 180390920483, 266307108879, 352190071077, 438105931796, 523989090599, 609904754713, 695788110121, 85899673600, 691493077290, 19595319, 605610049560, 605608411160, 519694057774, 519694057775, 433811619859, 433811685395, 347895038258, 347895038259, 262013190158, 262013255694, 176095887670, 176095887671, 90214760749, 4315480378]

def targets : List (ℕ × Clause) := [(149,{(20, true), (40, false), (60, true), (80, false), (120, true), (140, false), (160, true)}), (175,{(20, true), (40, false), (60, true), (100, false), (120, true), (140, false), (160, true)}), (235,{(20, true), (40, false), (80, true), (100, false), (120, true), (140, false), (160, true)}), (288,{(20, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)}), (315,{(40, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)})]

private theorem replay : goalsAccepted 8 (restriction chosen) trace targets = true := by decide +kernel
private theorem aim : targets.map Prod.snd = gs := by decide +kernel

theorem sharp_joint :
    (∀ I : Finset ℕ, ∀ w, (∀ g ∈ gs, Der (restriction I) w g) → 55 ≤ I.card) ∧
    ∃ I : Finset ℕ, I.card = 55 ∧ ∀ g ∈ gs, Der (restriction I) 8 g := by
  refine ⟨common_floor, chosen, ?_, ?_⟩
  · decide +kernel
  · intro g hg
    rw [← aim] at hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    exact goals_sound _ _ _ _ replay p hp

end RingEscapeCost
