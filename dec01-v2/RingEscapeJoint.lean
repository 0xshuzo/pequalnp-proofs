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



def localAxioms : List Clause := [
    {(0, false), (1, true), (20, true)},
    {(0, true), (1, false), (20, false)},
    {(20, false), (21, true), (40, true)},
    {(20, true), (21, false), (40, false)},
    {(40, false), (41, true), (60, true)},
    {(40, true), (41, false), (60, false)},
    {(60, false), (61, true), (80, true)},
    {(60, true), (61, false), (80, false)},
    {(80, false), (81, true), (100, true)},
    {(80, true), (81, false), (100, false)},
    {(100, false), (101, true), (120, true)},
    {(100, true), (101, false), (120, false)},
    {(120, false), (121, true), (140, true)},
    {(120, true), (121, false), (140, false)},
    {(140, false), (141, true), (160, true)},
    {(140, true), (141, false), (160, false)},
    {(160, false), (161, true)},
    {(160, true), (161, false)},
    {(1, false), (2, true)},
    {(1, true), (2, false)},
    {(21, false), (22, true), (1, true)},
    {(21, true), (22, false), (1, false)},
    {(41, false), (42, true), (21, true)},
    {(41, true), (42, false), (21, false)},
    {(61, false), (62, true), (41, true)},
    {(61, true), (62, false), (41, false)},
    {(81, false), (82, true), (61, true)},
    {(81, true), (82, false), (61, false)},
    {(101, false), (102, true), (81, true)},
    {(101, true), (102, false), (81, false)},
    {(121, false), (122, true), (101, true)},
    {(121, true), (122, false), (101, false)},
    {(141, false), (142, true), (121, true)},
    {(141, true), (142, false), (121, false)},
    {(161, false), (162, true), (141, true)},
    {(161, true), (162, false), (141, false)},
    {(2, false), (3, true), (22, true)},
    {(2, true), (3, false), (22, false)},
    {(22, false), (23, true), (42, true)},
    {(22, true), (23, false), (42, false)},
    {(42, false), (43, true), (62, true)},
    {(42, true), (43, false), (62, false)},
    {(62, false), (63, true), (82, true)},
    {(62, true), (63, false), (82, false)},
    {(82, false), (83, true), (102, true)},
    {(82, true), (83, false), (102, false)},
    {(102, false), (103, true), (122, true)},
    {(102, true), (103, false), (122, false)},
    {(122, false), (123, true), (142, true)},
    {(122, true), (123, false), (142, false)},
    {(142, false), (143, true), (162, true)},
    {(142, true), (143, false), (162, false)},
    {(162, false), (163, true)},
    {(162, true), (163, false)},
    {(3, false), (4, true)},
    {(3, true), (4, false)},
    {(23, false), (24, true), (3, true)},
    {(23, true), (24, false), (3, false)},
    {(43, false), (44, true), (23, true)},
    {(43, true), (44, false), (23, false)},
    {(63, false), (64, true), (43, true)},
    {(63, true), (64, false), (43, false)},
    {(83, false), (84, true), (63, true)},
    {(83, true), (84, false), (63, false)},
    {(103, false), (104, true), (83, true)},
    {(103, true), (104, false), (83, false)},
    {(123, false), (124, true), (103, true)},
    {(123, true), (124, false), (103, false)},
    {(143, false), (144, true), (123, true)},
    {(143, true), (144, false), (123, false)},
    {(163, false), (164, true), (143, true)},
    {(163, true), (164, false), (143, false)},
    {(4, false), (5, true), (24, true)},
    {(4, true), (5, false), (24, false)},
    {(24, false), (25, true), (44, true)},
    {(24, true), (25, false), (44, false)},
    {(44, false), (45, true), (64, true)},
    {(44, true), (45, false), (64, false)},
    {(64, false), (65, true), (84, true)},
    {(64, true), (65, false), (84, false)},
    {(84, false), (85, true), (104, true)},
    {(84, true), (85, false), (104, false)},
    {(104, false), (105, true), (124, true)},
    {(104, true), (105, false), (124, false)},
    {(124, false), (125, true), (144, true)},
    {(124, true), (125, false), (144, false)},
    {(144, false), (145, true), (164, true)},
    {(144, true), (145, false), (164, false)},
    {(164, false), (165, true)},
    {(164, true), (165, false)},
    {(0, true)},
    {(80, false), (40, false), (20, true), (60, true), (100, true)},
    {(81, false), (41, false), (1, false), (21, true), (61, true)},
    {(82, false), (42, false), (2, false), (22, true), (62, true)},
    {(43, false), (3, false), (23, true), (63, true)},
    {(44, false), (4, false), (24, true), (64, true)},
    {(45, false), (5, false), (25, true)},
    {(145, false), (105, false), (65, false), (25, false), (45, true), (85, true), (125, true)},
    {(145, false), (105, false), (65, false), (5, false), (25, true), (85, true), (125, true)},
    {(145, false), (105, false), (65, false), (5, false), (45, true), (85, true), (125, true)}]

def numbered : List (Clause × ℕ) := localAxioms.zipIdx
def restriction (indices : Finset ℕ) : List Clause :=
  (numbered.filter fun p => decide (p.2 ∈ indices)).map Prod.fst



def gs : List Clause := [{(20, true), (40, false), (60, true), (80, false), (120, true), (140, false), (160, true)}, {(20, true), (40, false), (60, true), (100, false), (120, true), (140, false), (160, true)}, {(20, true), (40, false), (80, true), (100, false), (120, true), (140, false), (160, true)}, {(20, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)}, {(40, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)}]

def ownerData : Array ℕ := #[0, 63, 1, 2, 3, 4, 5, 6, 57, 7, 8, 63, 63, 9, 10, 63, 63, 11, 12, 63, 13, 14, 15, 16, 17, 18, 58, 19, 20, 63, 63, 21, 22, 63, 63, 23, 24, 63, 25, 26, 27, 28, 29, 59, 63, 30, 31, 63, 63, 32, 33, 63, 63, 34, 35, 63, 36, 37, 38, 39, 40, 60, 63, 41, 42, 63, 63, 43, 44, 63, 63, 45, 46, 63, 47, 48, 61, 49, 50, 63, 63, 51, 52, 63, 63, 53, 54, 63, 63, 63, 55, 57, 58, 59, 60, 61, 62, 56, 62, 63]

def owner (i : ℕ) := ownerData[i]?.getD 63

def modelData : Array ℕ := #[87809184219294190607611341784902005963096065, 87809184219294190607611341784902005964144641, 87809184219294190626954104170193168594108479, 87809184219294190607611269150848315243364415, 87809184219294190607611272609649112983273535, 87809184219294190612446978193948439872536639, 87809184219218131647759908940015775768379455, 87809184219294190614864832139020707435642943, 20906964574435735300794205353838651404976191, 4181392383260345396684144070084770878455871, 87690138659954847508837521810917436703593717563455, 90613144722209803161572784168314786823950770896959, 87809184219294190607611341784902005965193219, 87809184219294190607611341784902005966241793, 87809184219294190607611286444682978986557503, 87809184219294190607611272609615028087160895, 87809184219294190607611286444682978988654655, 87809184219294190626954085723445796347576383, 87809184219233343393307493150266489252610111, 87809184219294190641461218617251438580990015, 87809184219289120034224611644558971924119615, 20906964574438270601994661812641644811386943, 70152082773273064878130698822779847414135079829567, 87690107996430199529230702199304811812096646840383, 87809184219294190607611341784902005965193223, 87809184219294190607611341784902005969387527, 87809184219294190607611286444682978982363199, 87809184219294190607611272609619426133671999, 87809184219294190607611286444713765364563975, 87809184219294190665639735009544022140125191, 87809184219273908246364722899063225765068807, 87809184219263767031891490506934218741776391, 20906959257526287462331170197413403752923143, 9756576024437009612236327830632740757176327, 81844134898224385652350675172017088706015238553607, 87809184219294190607611341784902005977776143, 87809184219294190607611341784902005977776135, 87809184219294190607611286444735755548885023, 87809184219294190607611286444682978973974591, 87809184219294190607611341784919598174306335, 87809184219294190607611286444704969248473151, 87809184219294190665639744232916058938277951, 87809184219233343417486013001298297808224319, 87809248022197423464365937826793004925452351, 20906948623702321183004186966956921453543487, 70152121799577162306721196510286824548767721586751, 87809184219294190607611341784902005963096095, 87809184219294190607611341784902005988261919, 87809184219294190607611341784954782554783807, 87809184219294190607611341784937190368739391, 87809184219294190607611304891444644869570623, 87809184219294190646296968012600925879271487, 87809184219253625788404038444084897786101823, 87809226754590055724919274706758721259700287, 43207693822232944324539905239636069276713023, 87809184219294190607611286444735755532107776, 87809184219294190607611341784902006021816351, 20906964574434467651402894873635336486912063, 87809184219289120076537007260654545651367999, 87809184219233343431993114766257400508842047, 87809184219294190626954104170223954917589055, 87809184219294190607611286444700571160019007, 87809184219294190607611341784954782521229375]

def model (i : ℕ) := modelData[i]?.getD 0

def goalIdData : Array ℕ := #[4, 4, 3, 2, 4, 4, 1, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 2, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 1, 2, 3, 4, 4]

def goalId (i : ℕ) := goalIdData[i]?.getD 0

def pick (i : ℕ) : Clause := gs[goalId i]?.getD ∅
private theorem tested : ∀ i : Fin 63, pick i.val ∈ gs ∧ ¬ sat (model i.val) (pick i.val) ∧
    ∀ a ∈ numbered, owner a.2 ≠ i.val → sat (model i.val) a.1 := by decide +kernel

theorem common_floor (indices : Finset ℕ) (w : ℕ)
    (der : ∀ g ∈ gs, Der (restriction indices) w g) : 63 ≤ indices.card := by
  have hit : ∀ i : Fin 63, ∃ j : ↥indices, owner j.val = i.val := by
    intro i
    by_contra hn
    apply (tested i).2.1
    apply resolution_sound _ _ _ _ _ (der _ (tested i).1)
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hraw,hactive⟩ := List.mem_filter.mp ha
    apply (tested i).2.2 a hraw
    intro eq
    exact hn ⟨⟨a.2,of_decide_eq_true hactive⟩,eq⟩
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



def chosen : Finset ℕ := {0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 49, 50, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 67, 68, 71, 72, 74, 75, 77, 78, 81, 82, 85, 86, 90, 95, 97, 98}

def trace : List ℕ := [188981968949, 21478899762, 193277657149, 107378442304, 279177199670, 365075824707, 450976022584, 536874647621, 622774845498, 184686280747, 103081836604, 17184522278, 274880790601, 17184653350, 103081836618, 17184784422, 188983541832, 188983672873, 274882953295, 360780202065, 446681972782, 532579024979, 618480795696, 704377847893, 352189415457, 98786082896, 184688836637, 700082094166, 270585036888, 614186221604, 12890865690, 528283271260, 184689688605, 442387791906, 356487987296, 270589296729, 98786082914, 12891389978, 347893661718, 94490263647, 8596488205, 266289217638, 94490263655, 8596750349, 180395507728, 180395573264, 266289217643, 352194396180, 352194396261, 438093807727, 523987517552, 609892761624, 695786340466, 429497319431, 59, 90194444398, 691490521203, 261993398390, 4302766197, 4302831733, 90194444409, 176101654531, 176101720067, 347900477556, 261993398397, 433800020094, 519691698304, 605598842891, 193277001789, 107382767667, 279181525046, 365075824773, 450980347960, 536874647687, 622779170874, 12887392295, 17184522378, 103088193675, 188981313676, 274887147563, 360780202126, 446685970478, 532579025040, 618484793392, 704377847954, 180390461470, 700082094227, 614190088228, 528283271318, 442391527458, 356484448408, 356484448352, 270592966687, 270593032223, 184693293211, 98794537116, 12895256602, 176094707730, 8600354829, 94490263713, 180395507872, 266298589347, 352188694692, 438097477654, 523987517606, 609896300568, 695786340520, 343597776904, 691490521257, 4306174069, 90194444460, 605601726475, 519691698350, 605598580747, 433803165705, 519691698352, 347903492273, 433803362313, 262004736180, 257698365443, 176101720246, 605602381835, 519691698360, 347892875441, 433803821065, 262005194939, 184685559963, 98796634139, 4295819278, 8600355007, 94501732544, 180389740737, 266300686354, 352188694723, 438099509270, 523987517637, 609898332184, 695786340551, 171798822916, 691490521288, 605603627019, 519691698379, 605601660939, 433805066249, 519691698381, 347892875470, 433805262857, 262006636549, 347892875473, 176106832082, 262006833157, 90208207061, 85899411456, 14090299, 605601595403, 519691698393, 4309254360, 433806049289, 347892875484, 176093921490, 262007488517, 90208862431]

def targets : List (ℕ × Clause) := [(130,{(20, true), (40, false), (60, true), (80, false), (120, true), (140, false), (160, true)}), (181,{(20, true), (40, false), (60, true), (100, false), (120, true), (140, false), (160, true)}), (188,{(20, true), (40, false), (80, true), (100, false), (120, true), (140, false), (160, true)}), (214,{(20, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)}), (224,{(40, true), (60, false), (80, true), (100, false), (120, true), (140, false), (160, true)})]

private theorem replay : goalsAccepted 8 (restriction chosen) trace targets = true := by decide +kernel
private theorem aim : targets.map Prod.snd = gs := by decide +kernel

theorem sharp_joint :
    (∀ I : Finset ℕ, ∀ w, (∀ g ∈ gs, Der (restriction I) w g) → 63 ≤ I.card) ∧
    ∃ I : Finset ℕ, I.card = 63 ∧ ∀ g ∈ gs, Der (restriction I) 8 g := by
  refine ⟨common_floor, chosen, ?_, ?_⟩
  · decide +kernel
  · intro g hg
    rw [← aim] at hg
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
    exact goals_sound _ _ _ _ replay p hp

end RingEscapeCost
