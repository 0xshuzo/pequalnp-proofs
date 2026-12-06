import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27759

def Cl0 : List (List ℕ) :=
  [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]]

def minlMasks : List ℕ :=
  [1336159932466537, 653953017772999, 921652027094167, 755095722770379, 933228971219927, 442237838413269, 137453886305131, 655052405930983, 91012861197783, 655052531497959, 1881094356942539, 1898001753406795, 655052529400679, 772099499065035, 686651408972747, 915053346706647, 686651274755019, 915636924502995, 94825725457623, 95443126746583, 95511846223319, 467444549522283, 1897999337684555, 1316265652860267, 485550252444443, 915639071986643, 1221859470111079, 95408767008215, 485000496630555, 961799075845079, 655052529400807, 1336056851625323, 753407778306635, 1333992996370027, 169595999862219, 749009731795531, 655052539886567, 696650025761611, 1221859470112103, 915742151954903, 1600091453281907, 686921723608011, 1316403091813739, 657767088946391, 653953017773031, 640174902899927, 1325196903347819, 654056241397207, 95511846288855, 467307110568811, 125083224963915, 1318567621362795, 94817135523031, 754511608004299, 190329240106603, 1881781586312779, 208061940841819, 657767088944343, 755606801563211, 467581988475755, 626281281583947, 749009715019339, 1333959701790027, 1335060423474507, 94824651717847, 915052809835735, 935427994483671, 1884790450781515, 653953017773015, 755130082508491, 442272198118869, 915641219470291, 165880590466515]

abbrev Step := ℕ × ℕ × ℕ × ℕ × ℕ × Bool
abbrev Comp := ℕ × (ℕ × ℕ) × List Step

def compCerts : List Comp := [
  (0, (6, 0), [(6, 0, 64, 1, 137451738821418, false), (64, 1, 60, 2, 616282597686218, true), (64, 1, 63, 1, 1612723079140314, true), (64, 1, 69, 2, 96200954948068, false), (63, 1, 7, 2, 655052405926628, true), (63, 1, 53, 2, 655052406450916, true), (7, 2, 34, 2, 131263981087460, false), (7, 2, 55, 0, 988204562302692, false), (55, 0, 39, 0, 352696634757588, true)]),
  (26, (12, 1), [(12, 1, 22, 2, 1683654195729267, false), (12, 1, 59, 2, 537950732653419, false), (22, 2, 13, 0, 1666165100135397, true), (13, 0, 29, 1, 740230801862373, false), (13, 0, 37, 0, 669844877814501, false), (13, 0, 58, 0, 825975545741003, false), (37, 0, 14, 0, 686651341863883, true), (37, 0, 27, 0, 2049235494008119, true)]),
  (28, (14, 2), [(14, 2, 41, 0, 686926018444235, false), (41, 0, 22, 0, 88816288381384, true), (41, 0, 47, 1, 509376790189429, false), (41, 0, 50, 1, 509341357458549, false), (22, 0, 26, 0, 996422301367706, false), (22, 0, 68, 0, 90430625791445, false), (26, 0, 49, 2, 203424319902571, false)]),
  (20, (8, 1), [(8, 1, 10, 1, 1029387307650571, false), (8, 1, 15, 2, 467406035043891, false), (10, 1, 48, 1, 95511846288853, false), (10, 1, 55, 1, 165196080184538, false), (55, 1, 62, 2, 1336162082569563, false), (62, 2, 29, 0, 1292161105345546, true)]),
  (23, (9, 2), [(9, 2, 16, 0, 959344648704787, false), (9, 2, 31, 0, 1316267789858155, false), (9, 2, 36, 1, 1291061583178778, false), (16, 0, 71, 2, 1327362501192748, false), (36, 1, 33, 0, 1333963997916186, true), (36, 1, 70, 0, 442270051159509, false)]),
  (2, (0, 2), [(0, 2, 41, 1, 302118826212242, false), (41, 1, 40, 1, 88403971520968, true), (41, 1, 46, 1, 1325163618315288, false), (41, 1, 72, 2, 165880590466515, false), (72, 2, 39, 1, 915742151954899, true)]),
  (9, (3, 1), [(3, 1, 10, 2, 923335654569271, false), (3, 1, 72, 1, 509375984883059, false), (10, 2, 50, 0, 2149494933099735, false), (72, 1, 25, 2, 915639071986131, true), (50, 0, 13, 2, 915739740359125, true)]),
  (18, (7, 0), [(7, 0, 36, 0, 655052405668839, false), (7, 0, 47, 0, 641858261922663, false), (7, 0, 69, 1, 754511607217867, false), (36, 0, 64, 2, 1193257779393066, false), (64, 2, 20, 1, 2156560697625130, true)]),
  (22, (9, 1), [(9, 1, 36, 2, 306585590885012, false), (9, 1, 47, 2, 96508002368485, false), (36, 2, 32, 2, 208061807274538, true), (47, 2, 12, 0, 96508000271207, true), (47, 2, 43, 1, 370279952077301, true)]),
  (30, (16, 2), [(16, 2, 50, 2, 686650201013195, false), (50, 2, 43, 0, 932130673720083, true), (50, 2, 64, 0, 915738662425047, false), (43, 0, 18, 0, 1533569835127765, true), (43, 0, 52, 1, 2160792455429146, false)]),
  (5, (1, 2), [(1, 2, 44, 0, 1600624566097499, false), (44, 0, 6, 2, 1336745658471243, true), (44, 0, 54, 1, 1216500350372300, false), (6, 2, 28, 0, 485000496630547, false)]),
  (11, (4, 0), [(4, 0, 43, 2, 1498387778163162, false), (4, 0, 57, 2, 2096512272356311, false), (4, 0, 62, 1, 961799076893655, false), (43, 2, 44, 2, 753412337382987, false)]),
  (25, (11, 2), [(11, 2, 37, 2, 951321465141783, false), (11, 2, 63, 0, 655052540144356, false), (37, 2, 24, 1, 960530652154643, true), (37, 2, 38, 2, 158603030935946, false)]),
  (36, (19, 2), [(19, 2, 20, 2, 1030385913137706, false), (19, 2, 54, 2, 202461173353160, false), (54, 2, 23, 2, 961837731646421, true), (54, 2, 31, 2, 847469222357652, true)]),
  (47, (38, 0), [(38, 0, 41, 2, 2087716179334099, false), (38, 0, 60, 0, 2017059856765787, false), (38, 0, 61, 0, 961816255714261, false), (41, 2, 48, 2, 95511846288853, false)]),
  (3, (1, 0), [(1, 0, 15, 1, 1600074810283635, false), (1, 0, 34, 1, 1457140447081010, false), (1, 0, 72, 0, 1600042061153587, false)]),
  (6, (2, 0), [(2, 0, 25, 1, 1327364648676396, false), (2, 0, 66, 1, 1285565243474984, false), (66, 1, 51, 2, 1318567621362731, true)]),
  (8, (3, 0), [(3, 0, 40, 2, 2154786462791219, false), (3, 0, 69, 0, 755095722770123, false), (69, 0, 21, 1, 467444549522027, true)]),
  (10, (3, 2), [(3, 2, 26, 1, 1600091453281139, false), (3, 2, 38, 1, 2155598858736475, false), (26, 1, 65, 1, 2163258710370842, false)])
]

def naeL (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))

def bad (F : List (List ℕ)) : Prop :=
  ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c

def minl (F : List (List ℕ)) : Prop :=
  ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def onto (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []

def sq (F : List (List ℕ)) : Prop :=
  (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
  (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)

def fold (Cp F : List (List ℕ)) (f : ℕ → ℕ) : Prop :=
  sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f

def setBit (m x : ℕ) (b : Bool) (y : ℕ) : Bool :=
  if y == x then b else m.testBit y

def litEval (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def clauseSatA (A : ℕ → Bool) : List ℕ → Bool
  | [a, b, c] =>
    let va := litEval A a
    let vb := litEval A b
    let vc := litEval A c
    (va != vb) || (va != vc)
  | _ => false

def allWithIdx (p : ℕ → List ℕ → Bool) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, cl :: rest => p i cl && allWithIdx p (i + 1) rest

lemma allWithIdx_sound (p : ℕ → List ℕ → Bool) :
    ∀ (L : List (List ℕ)) (i : ℕ), allWithIdx p i L = true →
      ∀ k < L.length, p (i + k) (L.getD k []) = true := by
  intro L
  induction L with
  | nil =>
    intro i _ k hk
    simp at hk
  | cons a rest ih =>
    intro i h k hk
    simp only [allWithIdx, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hrec := ih (i + 1) h.2 k' hk'
      have hidx : i + 1 + k' = i + (k' + 1) := by omega
      rw [hidx] at hrec
      simpa using hrec

def clauseOkShape : List ℕ → Bool
  | [a, b, c] =>
    let va := a / 2
    let vb := b / 2
    let vc := c / 2
    va < 51 && vb < 51 && vc < 51 && va != vb && va != vc && vb != vc
  | _ => false

def checkCl0Shape : Bool :=
  Cl0.length == 73 && allWithIdx (fun _ cl => clauseOkShape cl) 0 Cl0

lemma checkCl0Shape_ok : checkCl0Shape = true := by decide

lemma Cl0_len : Cl0.length = 73 := by
  have h := checkCl0Shape_ok
  simp only [checkCl0Shape, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

lemma Cl0_clause_shape (d : ℕ) (hd : d < 73) :
    (Cl0.getD d []).length = 3 ∧
    (∀ p < 3, (Cl0.getD d []).getD p 0 / 2 < 51) ∧
    (∀ p < 3, ∀ q < 3, p ≠ q → (Cl0.getD d []).getD p 0 / 2 ≠ (Cl0.getD d []).getD q 0 / 2) := by
  have h := checkCl0Shape_ok
  simp only [checkCl0Shape, Bool.and_eq_true] at h
  have hall := allWithIdx_sound _ Cl0 0 h.2 d (by rw [Cl0_len]; exact hd)
  cases hcl : Cl0.getD d [] with
  | nil => rw [hcl] at hall; simp [clauseOkShape] at hall
  | cons a l1 =>
    cases l1 with
    | nil => rw [hcl] at hall; simp [clauseOkShape] at hall
    | cons b l2 =>
      cases l2 with
      | nil => rw [hcl] at hall; simp [clauseOkShape] at hall
      | cons c l3 =>
        cases l3 with
        | cons _ _ => rw [hcl] at hall; simp [clauseOkShape] at hall
        | nil =>
          rw [hcl] at hall
          simp only [clauseOkShape, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hall
          rcases hall with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩
          refine ⟨rfl, ?_, ?_⟩
          · intro p hp
            match p with
            | 0 => exact ha
            | 1 => exact hb
            | 2 => exact hc
          · intro p hp q hq hpq
            match p, q with
            | 0, 0 => exact absurd rfl hpq
            | 0, 1 => exact hab
            | 0, 2 => exact hac
            | 1, 0 => exact hab.symm
            | 1, 1 => exact absurd rfl hpq
            | 1, 2 => exact hbc
            | 2, 0 => exact hac.symm
            | 2, 1 => exact hbc.symm
            | 2, 2 => exact absurd rfl hpq

lemma clauseSatA_sound (F : List (List ℕ)) (A : ℕ → Bool) (d : ℕ)
    (h : clauseSatA A (F.getD d []) = true) : naeL F A d := by
  unfold naeL
  cases hcl : F.getD d [] with
  | nil => rw [hcl] at h; simp [clauseSatA] at h
  | cons a l1 =>
    cases l1 with
    | nil => rw [hcl] at h; simp [clauseSatA] at h
    | cons b l2 =>
      cases l2 with
      | nil => rw [hcl] at h; simp [clauseSatA] at h
      | cons c l3 =>
        cases l3 with
        | cons _ _ => rw [hcl] at h; simp [clauseSatA] at h
        | nil =>
          rw [hcl] at h
          simp only [clauseSatA, litEval, Bool.or_eq_true, bne_iff_ne] at h
          rcases h with h01 | h02
          · refine ⟨0, by simp, 1, by simp, ?_⟩
            simpa using h01
          · refine ⟨0, by simp, 2, by simp, ?_⟩
            simpa using h02

def checkMinlAux : ℕ → List ℕ → Bool
  | _, [] => true
  | d, m :: rest =>
    allWithIdx (fun e cl => (e == d) || clauseSatA (fun v => m.testBit v) cl) 0 Cl0 &&
    checkMinlAux (d + 1) rest

def checkMinl : Bool :=
  minlMasks.length == 73 && checkMinlAux 0 minlMasks

lemma checkMinl_ok : checkMinl = true := by decide

lemma checkMinlAux_sound :
    ∀ (ms : List ℕ) (i : ℕ), checkMinlAux i ms = true →
      ∀ k < ms.length,
        allWithIdx (fun e cl => (e == i + k) || clauseSatA (fun v => (ms.getD k 0).testBit v) cl) 0 Cl0 = true := by
  intro ms
  induction ms with
  | nil =>
    intro i _ k hk
    simp at hk
  | cons m rest ih =>
    intro i h k hk
    simp only [checkMinlAux, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simpa using h.1
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hrec := ih (i + 1) h.2 k' hk'
      have hidx : i + 1 + k' = i + (k' + 1) := by omega
      rw [hidx] at hrec
      simpa using hrec

lemma Cl0_minl : ∀ d < 73, ∃ A : ℕ → Bool, ∀ e < 73, e ≠ d → naeL Cl0 A e := by
  intro d hd
  have hcm := checkMinl_ok
  simp only [checkMinl, Bool.and_eq_true, beq_iff_eq] at hcm
  have hall := checkMinlAux_sound minlMasks 0 hcm.2 d (by rw [hcm.1]; exact hd)
  refine ⟨fun v => (minlMasks.getD d 0).testBit v, ?_⟩
  intro e he hed
  have h1 := allWithIdx_sound _ Cl0 0 hall e (by rw [Cl0_len]; exact he)
  simp only [zero_add, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with rfl | hsat
  · exact absurd rfl hed
  · exact clauseSatA_sound Cl0 _ e hsat

lemma img_div (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

lemma img_mod (f : ℕ → ℕ) (l : ℕ) : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by
  unfold img
  omega

lemma img_eval (f : ℕ → ℕ) (B : ℕ → Bool) (l : ℕ) :
    ((B (f (l / 2) / 2) != (f (l / 2) % 2 == 1)) != (l % 2 == 1)) =
    (B (img f l / 2) != (img f l % 2 == 1)) := by
  rw [img_div, img_mod]
  have h1 : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    cases hb : B (f (l / 2) / 2) <;> simp [h1, h2]

lemma list_getD_map_eq {α β : Type*} (g : α → β) (l : List α) (i : ℕ) (d₁ : α) (d₂ : β)
    (hi : i < l.length) : (l.map g).getD i d₂ = g (l.getD i d₁) := by
  have hi' : i < (l.map g).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi, List.getElem_map]

lemma naeL_pullback (Cp F : List (List ℕ)) (f : ℕ → ℕ) (A : ℕ → Bool) (c d : ℕ)
    (hmap : (Cp.getD c []).map (img f) = F.getD d []) (hsat : naeL F A d) :
    naeL Cp (fun v => A (f v / 2) != (f v % 2 == 1)) c := by
  rcases hsat with ⟨p, hp, q, hq, hne⟩
  have hlen : (Cp.getD c []).length = (F.getD d []).length := by
    rw [← hmap, List.length_map]
  have hp' : p < (Cp.getD c []).length := by omega
  have hq' : q < (Cp.getD c []).length := by omega
  refine ⟨p, hp', q, hq', ?_⟩
  rw [img_eval f A ((Cp.getD c []).getD p 0), img_eval f A ((Cp.getD c []).getD q 0)]
  rw [← list_getD_map_eq (img f) (Cp.getD c []) p 0 0 hp',
      ← list_getD_map_eq (img f) (Cp.getD c []) q 0 0 hq', hmap]
  exact hne

def listMemB (x : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | a :: rest => (a == x) || listMemB x rest

lemma listMemB_iff (x : ℕ × ℕ) : ∀ l : List (ℕ × ℕ), listMemB x l = true ↔ x ∈ l := by
  intro l
  induction l with
  | nil => simp [listMemB]
  | cons a rest ih =>
    simp only [listMemB, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h

lemma listMemB_false_iff (x : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    listMemB x l = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, listMemB_iff]

def checkCutB (x d1 p1 d2 p2 m : ℕ) : Bool :=
  (x < 51) && (d1 < 73) && (p1 < 3) && (d2 < 73) && (p2 < 3) && (d1 != d2) &&
  ((Cl0.getD d1 []).getD p1 0 / 2 == x) &&
  ((Cl0.getD d2 []).getD p2 0 / 2 == x) &&
  allWithIdx (fun d cl =>
    if d == d1 then clauseSatA (setBit m x false) cl
    else if d == d2 then clauseSatA (setBit m x true) cl
    else clauseSatA (setBit m x false) cl && clauseSatA (setBit m x true) cl) 0 Cl0

def checkStepB (x : ℕ) (s : Step) : Bool :=
  let (du, pu, dv, pv, m, sw) := s
  if sw then checkCutB x dv pv du pu m else checkCutB x du pu dv pv m

def checkTreeB (x : ℕ) : List (ℕ × ℕ) → List Step → Bool
  | _, [] => true
  | vis, s :: rest =>
    let (du, pu, dv, pv, _, _) := s
    listMemB (du, pu) vis && checkStepB x s && checkTreeB x ((dv, pv) :: vis) rest

def checkCompB (c : Comp) : Bool :=
  let (x, root, tree) := c
  match tree with
  | [] => false
  | (_, _, d2, p2, _, _) :: _ =>
    (root.1 < 73) && (root.2 < 3) && (d2 < 73) && (p2 < 3) && (root != (d2, p2)) &&
    checkTreeB x [root] tree

def compDropped (c : Comp) : List (ℕ × ℕ) :=
  match c.2.2 with
  | [] => []
  | _ :: rest => rest.map (fun s => (s.2.2.1, s.2.2.2.1))

def compKept (c : Comp) : List (ℕ × ℕ) :=
  match c.2.2 with
  | [] => []
  | (_, _, d2, p2, _, _) :: _ => [c.2.1, (d2, p2)]

def droppedList : List (ℕ × ℕ) :=
  compCerts.flatMap compDropped

def listNodupB : List (ℕ × ℕ) → Bool
  | [] => true
  | a :: rest => !(listMemB a rest) && listNodupB rest

def checkAllCerts : Bool :=
  compCerts.all checkCompB &&
  (droppedList.length == 74) &&
  listNodupB droppedList &&
  droppedList.all (fun o => o.1 < 73 && o.2 < 3) &&
  compCerts.all (fun c => (compKept c).all (fun k => !(listMemB k droppedList)))

lemma checkAllCerts_ok : checkAllCerts = true := by decide

lemma listNodupB_sound : ∀ l : List (ℕ × ℕ), listNodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro h
    simp only [listNodupB, Bool.and_eq_true, Bool.not_eq_true', listMemB_false_iff] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

lemma checkTreeB_sound (x : ℕ) (occVar : ℕ × ℕ → ℕ)
    (hstep : ∀ s : Step, checkStepB x s = true → occVar (s.1, s.2.1) = occVar (s.2.2.1, s.2.2.2.1)) :
    ∀ (tree : List Step) (vis : List (ℕ × ℕ)) (r : ℕ),
      checkTreeB x vis tree = true →
      (∀ w ∈ vis, occVar w = r) →
      ∀ s ∈ tree, occVar (s.2.2.1, s.2.2.2.1) = r := by
  intro tree
  induction tree with
  | nil =>
    intro vis r _ _ s hs
    simp at hs
  | cons hd rest ih =>
    intro vis r hchk hvis s hs
    rcases hd with ⟨du, pu, dv, pv, m, sw⟩
    simp only [checkTreeB, Bool.and_eq_true, listMemB_iff] at hchk
    have heq_hd : occVar (du, pu) = occVar (dv, pv) := hstep _ hchk.1.2
    have hdu : occVar (du, pu) = r := hvis (du, pu) hchk.1.1
    have hdv : occVar (dv, pv) = r := heq_hd.symm.trans hdu
    have hvis' : ∀ w ∈ (dv, pv) :: vis, occVar w = r := by
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hdv
      · exact hvis w hw
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hdv
    · exact ih ((dv, pv) :: vis) r hchk.2 hvis' s hs

lemma deg2_of_lift (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hsq : sq Cp) (hbad : bad Cp) (hminl : minl Cp) (hlen73 : Cp.length = 73)
    (σ_inv : Fin 73 → Fin 73) (hσ_surj : Function.Surjective σ_inv)
    (hCp_cl_len : ∀ d : Fin 73, (Cp.getD (σ_inv d).val []).length = 3)
    (occVarN : ℕ × ℕ → ℕ)
    (hocc_def : ∀ (d : Fin 73) (p : ℕ), occVarN (d.val, p) = (Cp.getD (σ_inv d).val []).getD p 0 / 2)
    (hocc_lt : ∀ (d : Fin 73) (p : Fin 3), occVarN (d.val, p.val) < 73) :
    let occVar : Fin 73 × Fin 3 → Fin 73 := fun o => ⟨occVarN (o.1.val, o.2.val), hocc_lt o.1 o.2⟩
    ∀ v : Fin 73, 2 ≤ (Finset.univ.filter (fun o : Fin 73 × Fin 3 => occVar o = v)).card := by
  intro occVar v
  rcases hsq.2 v.val (by omega) with ⟨c, hc, p, hp, hv_eq⟩
  rcases hσ_surj ⟨c, by omega⟩ with ⟨d1, hd1⟩
  have hc_eq : (σ_inv d1).val = c := congrArg Fin.val hd1
  have hp3 : p < 3 := by
    have := hCp_cl_len d1
    rw [hc_eq] at this
    omega
  let o1 : Fin 73 × Fin 3 := (d1, ⟨p, hp3⟩)
  have ho1 : occVar o1 = v := by
    apply Fin.ext
    change occVarN (d1.val, p) = v.val
    rw [hocc_def d1 p, hc_eq]
    exact hv_eq
  by_contra hlt2
  have huniq : ∀ o : Fin 73 × Fin 3, occVar o = v → o = o1 := by
    intro o ho
    by_contra hne
    have hcard : ({o1, o} : Finset (Fin 73 × Fin 3)).card = 2 := Finset.card_pair (Ne.symm hne)
    have hsub : ({o1, o} : Finset (Fin 73 × Fin 3)) ⊆ Finset.univ.filter (fun x => occVar x = v) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact ho1
      · exact ho
    have := Finset.card_le_card hsub
    omega
  rcases hminl c hc with ⟨A, hA⟩
  let p_oth : Fin 3 := if p = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hp_oth_ne : p_oth ≠ ⟨p, hp3⟩ := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases hp0 : p = 0 <;> simp [p_oth, hp0] at hv <;> omega
  let lit_oth := (Cp.getD c []).getD p_oth.val 0
  let val_oth := A (lit_oth / 2) != (lit_oth % 2 == 1)
  let lit_v := (Cp.getD c []).getD p 0
  let A' : ℕ → Bool := fun u => if u = v.val then (!val_oth != (lit_v % 2 == 1)) else A u
  apply hbad
  refine ⟨A', ?_⟩
  intro c' hc'
  by_cases hcc : c' = c
  · rw [hcc]
    have hlen_c : (Cp.getD c []).length = 3 := by rw [← hc_eq]; exact hCp_cl_len d1
    refine ⟨p, by omega, p_oth.val, by omega, ?_⟩
    have hlv_eq : lit_v / 2 = v.val := hv_eq
    have hlo_ne : lit_oth / 2 ≠ v.val := by
      intro heq
      have ho_oth : occVar (d1, p_oth) = v := by
        apply Fin.ext
        change occVarN (d1.val, p_oth.val) = v.val
        rw [hocc_def d1 p_oth.val, hc_eq]
        exact heq
      have hpair := huniq (d1, p_oth) ho_oth
      exact hp_oth_ne (congrArg Prod.snd hpair)
    have hv_eval : (A' ((Cp.getD c []).getD p 0 / 2) != ((Cp.getD c []).getD p 0 % 2 == 1)) = !val_oth := by
      change (A' (lit_v / 2) != (lit_v % 2 == 1)) = !val_oth
      simp only [A', hlv_eq, ↓reduceIte]
      cases val_oth <;> cases (lit_v % 2 == 1) <;> rfl
    have ho_eval : (A' ((Cp.getD c []).getD p_oth.val 0 / 2) != ((Cp.getD c []).getD p_oth.val 0 % 2 == 1)) = val_oth := by
      change (A' (lit_oth / 2) != (lit_oth % 2 == 1)) = val_oth
      simp only [A', hlo_ne, ↓reduceIte]
      rfl
    rw [hv_eval, ho_eval]
    cases val_oth <;> decide
  · rcases hA c' hc' hcc with ⟨pa, hpa, qa, hqa, hne⟩
    rcases hσ_surj ⟨c', by omega⟩ with ⟨d', hd'⟩
    have hc'_eq : (σ_inv d').val = c' := congrArg Fin.val hd'
    have hd'_ne : d' ≠ d1 := by
      intro heq
      rw [heq, hc_eq] at hc'_eq
      exact hcc hc'_eq.symm
    have hlen_c' : (Cp.getD c' []).length = 3 := by rw [← hc'_eq]; exact hCp_cl_len d'
    have hpa_ne : (Cp.getD c' []).getD pa 0 / 2 ≠ v.val := by
      intro heq
      have ho : occVar (d', ⟨pa, by omega⟩) = v := by
        apply Fin.ext
        change occVarN (d'.val, pa) = v.val
        rw [hocc_def d' pa, hc'_eq]
        exact heq
      exact hd'_ne (congrArg Prod.fst (huniq _ ho))
    have hqa_ne : (Cp.getD c' []).getD qa 0 / 2 ≠ v.val := by
      intro heq
      have ho : occVar (d', ⟨qa, by omega⟩) = v := by
        apply Fin.ext
        change occVarN (d'.val, qa) = v.val
        rw [hocc_def d' qa, hc'_eq]
        exact heq
      exact hd'_ne (congrArg Prod.fst (huniq _ ho))
    refine ⟨pa, hpa, qa, hqa, ?_⟩
    simp only [A', hpa_ne, hqa_ne, ↓reduceIte]
    exact hne

lemma cut_forces_eq (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hbad : bad Cp) (hlen73 : Cp.length = 73)
    (σ_inv : Fin 73 → Fin 73) (hσ_surj : Function.Surjective σ_inv)
    (hmap_inv : ∀ d : Fin 73, (Cp.getD (σ_inv d).val []).map (img f) = Cl0.getD d.val [])
    (hCp_cl_len : ∀ d : Fin 73, (Cp.getD (σ_inv d).val []).length = 3)
    (occVarN : ℕ × ℕ → ℕ)
    (hocc_def : ∀ (d : Fin 73) (p : ℕ), occVarN (d.val, p) = (Cp.getD (σ_inv d).val []).getD p 0 / 2)
    (x d1 p1 d2 p2 m : ℕ) (hchk : checkCutB x d1 p1 d2 p2 m = true) :
    occVarN (d1, p1) = occVarN (d2, p2) := by
  simp only [checkCutB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hx51, hd1⟩, hp1⟩, hd2⟩, hp2⟩, hd12⟩, hvar1⟩, hvar2⟩, hall⟩
  by_contra hne_v
  let v1 := occVarN (d1, p1)
  let base : ℕ → Bool := fun u =>
    if f u / 2 = x then (if u = v1 then false else true) else m.testBit (f u / 2)
  let B : ℕ → Bool := fun u => base u != (f u % 2 == 1)
  apply hbad
  refine ⟨B, ?_⟩
  intro c hc
  rcases hσ_surj ⟨c, by omega⟩ with ⟨d, hd⟩
  have hc_eq : (σ_inv d).val = c := congrArg Fin.val hd
  have hcl_eval : ∀ (b : Bool),
      (∀ p : Fin 3, (Cp.getD c []).getD p.val 0 / 2 = v1 → (Cl0.getD d.val []).getD p.val 0 / 2 = x → b = false) →
      (∀ p : Fin 3, (Cp.getD c []).getD p.val 0 / 2 ≠ v1 → (Cl0.getD d.val []).getD p.val 0 / 2 = x → b = true) →
      clauseSatA (setBit m x b) (Cl0.getD d.val []) = true →
      naeL Cp B c := by
    intro b hb1 hb2 hsat
    rcases clauseSatA_sound Cl0 (setBit m x b) d.val hsat with ⟨pa, hpa, qa, hqa, hne⟩
    have hlen_d : (Cl0.getD d.val []).length = 3 := (Cl0_clause_shape d.val d.2).1
    have hlen_c : (Cp.getD c []).length = 3 := by rw [← hc_eq]; exact hCp_cl_len d
    have hpa3 : pa < 3 := by omega
    have hqa3 : qa < 3 := by omega
    have heval_pos : ∀ (p : Fin 3),
        (B ((Cp.getD c []).getD p.val 0 / 2) != ((Cp.getD c []).getD p.val 0 % 2 == 1)) =
        (setBit m x b ((Cl0.getD d.val []).getD p.val 0 / 2) != ((Cl0.getD d.val []).getD p.val 0 % 2 == 1)) := by
      intro p
      let l := (Cp.getD c []).getD p.val 0
      have himg_eq : img f l = (Cl0.getD d.val []).getD p.val 0 := by
        have h1 := list_getD_map_eq (img f) (Cp.getD c []) p.val 0 0 (by omega)
        have h2 : (Cp.getD c []).map (img f) = Cl0.getD d.val [] := by rw [← hc_eq]; exact hmap_inv d
        rw [h2] at h1
        exact h1.symm
      have hdiv_eq : f (l / 2) / 2 = (Cl0.getD d.val []).getD p.val 0 / 2 := by
        rw [← img_div f l, himg_eq]
      have hbase_eq : base (l / 2) = setBit m x b ((Cl0.getD d.val []).getD p.val 0 / 2) := by
        dsimp only [base, setBit]
        rw [hdiv_eq]
        by_cases hx_eq : (Cl0.getD d.val []).getD p.val 0 / 2 = x
        · simp only [hx_eq, ↓reduceIte, beq_self_eq_true]
          by_cases hv_eq : l / 2 = v1
          · rw [if_pos hv_eq, hb1 p hv_eq hx_eq]
          · rw [if_neg hv_eq, hb2 p hv_eq hx_eq]
        · have hbeq : ((Cl0.getD d.val []).getD p.val 0 / 2 == x) = false := beq_false_of_ne hx_eq
          simp only [hx_eq, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hstep1 : (B (l / 2) != (l % 2 == 1)) = (base (l / 2) != (img f l % 2 == 1)) := by
        dsimp only [B]
        have h1 : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
        have h2 : l % 2 = 0 ∨ l % 2 = 1 := by omega
        rw [img_mod]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          cases base (l / 2) <;> simp [h1, h2]
      rw [show (Cp.getD c []).getD p.val 0 = l from rfl, hstep1, hbase_eq, himg_eq]
    refine ⟨pa, by omega, qa, by omega, ?_⟩
    rw [heval_pos ⟨pa, hpa3⟩, heval_pos ⟨qa, hqa3⟩]
    exact hne
  have hrow := allWithIdx_sound _ Cl0 0 hall d.val (by rw [Cl0_len]; exact d.2)
  simp only [zero_add] at hrow
  by_cases hdd1 : d.val = d1
  · have hsat1 : clauseSatA (setBit m x false) (Cl0.getD d.val []) = true := by
      simpa [hdd1] using hrow
    refine hcl_eval false (fun _ _ _ => rfl) (fun p hne hx => ?_) hsat1
    exfalso
    have hp_eq : p.val = p1 := by
      by_contra hpne
      have hdis := (Cl0_clause_shape d.val d.2).2.2 p.val p.2 p1 hp1 hpne
      rw [hdd1] at hx hdis
      exact hdis (hx.trans hvar1.symm)
    apply hne
    have hd_eq : d = ⟨d1, hd1⟩ := Fin.ext hdd1
    have hv1_eq : v1 = (Cp.getD c []).getD p.val 0 / 2 := by
      change occVarN (d1, p1) = _
      have h1 := hocc_def ⟨d1, hd1⟩ p1
      dsimp only at h1
      rw [h1, ← hd_eq, hc_eq, hp_eq]
    exact hv1_eq.symm
  · by_cases hdd2 : d.val = d2
    · have hsat2 : clauseSatA (setBit m x true) (Cl0.getD d.val []) = true := by
        simpa [hdd2, hd12.symm] using hrow
      refine hcl_eval true (fun p heq hx => ?_) (fun _ _ _ => rfl) hsat2
      exfalso
      have hp_eq : p.val = p2 := by
        by_contra hpne
        have hdis := (Cl0_clause_shape d.val d.2).2.2 p.val p.2 p2 hp2 hpne
        rw [hdd2] at hx hdis
        exact hdis (hx.trans hvar2.symm)
      apply hne_v
      have hd_eq : d = ⟨d2, hd2⟩ := Fin.ext hdd2
      have hv2 : occVarN (d2, p2) = (Cp.getD c []).getD p.val 0 / 2 := by
        have h1 := hocc_def ⟨d2, hd2⟩ p2
        dsimp only at h1
        rw [h1, ← hd_eq, hc_eq, hp_eq]
      exact heq.symm.trans hv2.symm
    · rw [if_neg (by simp [hdd1]), if_neg (by simp [hdd2]), Bool.and_eq_true] at hrow
      by_cases hex : ∃ p0 : Fin 3, (Cl0.getD d.val []).getD p0.val 0 / 2 = x
      · rcases hex with ⟨p0, hp0⟩
        have hp_uniq : ∀ p : Fin 3, (Cl0.getD d.val []).getD p.val 0 / 2 = x → p = p0 := by
          intro p hp
          by_contra hpne
          exact (Cl0_clause_shape d.val d.2).2.2 p.val p.2 p0.val p0.2
            (fun h => hpne (Fin.ext h)) (hp.trans hp0.symm)
        by_cases hv0 : (Cp.getD c []).getD p0.val 0 / 2 = v1
        · refine hcl_eval false (fun _ _ _ => rfl) (fun p hne hx => ?_) hrow.1
          rw [hp_uniq p hx] at hne
          exact absurd hv0 hne
        · refine hcl_eval true (fun p heq hx => ?_) (fun _ _ _ => rfl) hrow.2
          rw [hp_uniq p hx] at heq
          exact absurd heq hv0
      · refine hcl_eval false (fun p _ hx => absurd ⟨p, hx⟩ hex) (fun p _ hx => absurd ⟨p, hx⟩ hex) hrow.1

lemma sum_filter_card_eq {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (K : Finset α) (g : α → β) :
    ∑ v : β, (K.filter (fun o => g o = v)).card = K.card := by
  rw [← Finset.card_biUnion]
  · apply congrArg Finset.card
    ext o
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, _, hv⟩
      exact (Finset.mem_filter.mp hv).1
    · intro ho
      exact ⟨g o, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ho, rfl⟩⟩
  · intro v1 _ v2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro o h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

lemma cert_parts :
    (∀ c ∈ compCerts, checkCompB c = true) ∧
    droppedList.length = 74 ∧
    droppedList.Nodup ∧
    (∀ o ∈ droppedList, o.1 < 73 ∧ o.2 < 3) ∧
    (∀ c ∈ compCerts, ∀ k ∈ compKept c, k ∉ droppedList) := by
  have hcert := checkAllCerts_ok
  simp only [checkAllCerts, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  refine ⟨h1, h2, listNodupB_sound droppedList h3, ?_, ?_⟩
  · intro o ho
    have hb := h4 o ho
    simp only [decide_eq_true_eq] at hb
    exact hb
  · intro c hc k hk
    have h6 := h5 c hc k hk
    simpa [Bool.not_eq_true', listMemB_false_iff] using h6

def dropFin : List (Fin 73 × Fin 3) :=
  droppedList.pmap
    (fun (o : ℕ × ℕ) (ho : o.1 < 73 ∧ o.2 < 3) => ((⟨o.1, ho.1⟩ : Fin 73), (⟨o.2, ho.2⟩ : Fin 3)))
    cert_parts.2.2.2.1

def D_finset : Finset (Fin 73 × Fin 3) := dropFin.toFinset

def K_finset : Finset (Fin 73 × Fin 3) := Finset.univ \ D_finset

lemma D_finset_mem (o : Fin 73 × Fin 3) : o ∈ D_finset ↔ (o.1.val, o.2.val) ∈ droppedList := by
  simp only [D_finset, dropFin, List.mem_toFinset, List.mem_pmap]
  constructor
  · rintro ⟨a, ha, heq⟩
    have h1 : a.1 = o.1.val := congrArg (fun z : Fin 73 × Fin 3 => z.1.val) heq
    have h2 : a.2 = o.2.val := congrArg (fun z : Fin 73 × Fin 3 => z.2.val) heq
    rcases a with ⟨a1, a2⟩
    simp only at h1 h2
    subst h1; subst h2
    exact ha
  · intro hmem
    exact ⟨(o.1.val, o.2.val), hmem, rfl⟩

lemma D_finset_card : D_finset.card = 74 := by
  have hnodup_p : dropFin.Nodup := by
    refine List.Nodup.pmap ?_ cert_parts.2.2.1
    intro a ha b hb heq
    have h1 : a.1 = b.1 := congrArg (fun z : Fin 73 × Fin 3 => z.1.val) heq
    have h2 : a.2 = b.2 := congrArg (fun z : Fin 73 × Fin 3 => z.2.val) heq
    exact Prod.ext h1 h2
  rw [D_finset, List.toFinset_card_of_nodup hnodup_p]
  simp only [dropFin, List.length_pmap, cert_parts.2.1]

lemma K_finset_card : K_finset.card = 145 := by
  rw [K_finset, Finset.card_sdiff, Finset.inter_univ]
  have huniv : (Finset.univ : Finset (Fin 73 × Fin 3)).card = 219 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [huniv, D_finset_card]

set_option maxRecDepth 2000 in
lemma main_refute (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hfold : fold Cp Cl0 f) (hlen_le : Cp.length ≤ 73) : False := by
  rcases hfold with ⟨hsq, hbad, hminl, honto⟩
  have hex_d : ∀ c : Fin Cp.length, ∃ d : Fin 73, (Cp.getD c.val []).map (img f) = Cl0.getD d.val [] := by
    intro c
    rcases honto c.val c.2 with ⟨d, hd, hmap⟩
    rw [Cl0_len] at hd
    exact ⟨⟨d, hd⟩, hmap⟩
  let mapCl : Fin Cp.length → Fin 73 := fun c => (hex_d c).choose
  have hmapCl : ∀ c : Fin Cp.length, (Cp.getD c.val []).map (img f) = Cl0.getD (mapCl c).val [] :=
    fun c => (hex_d c).choose_spec
  have hsurj : Function.Surjective mapCl := by
    intro d0
    by_contra hnot
    rcases Cl0_minl d0.val d0.2 with ⟨A, hA⟩
    apply hbad
    refine ⟨fun v => A (f v / 2) != (f v % 2 == 1), ?_⟩
    intro c hc
    have hne : mapCl ⟨c, hc⟩ ≠ d0 := fun heq => hnot ⟨⟨c, hc⟩, heq⟩
    have hne_val : (mapCl ⟨c, hc⟩).val ≠ d0.val := fun hv => hne (Fin.ext hv)
    exact naeL_pullback Cp Cl0 f A c (mapCl ⟨c, hc⟩).val (hmapCl ⟨c, hc⟩)
      (hA (mapCl ⟨c, hc⟩).val (mapCl ⟨c, hc⟩).2 hne_val)
  have hge73 : 73 ≤ Cp.length := by
    have hcard := Fintype.card_le_of_surjective mapCl hsurj
    simpa using hcard
  have hlen73 : Cp.length = 73 := by omega
  let mapCl73 : Fin 73 → Fin 73 := fun c => mapCl ⟨c.val, by omega⟩
  have hsurj73 : Function.Surjective mapCl73 := by
    intro d
    rcases hsurj d with ⟨c, hc⟩
    exact ⟨⟨c.val, by omega⟩, hc⟩
  let σ_inv : Fin 73 → Fin 73 := fun d => (hsurj73 d).choose
  have hσ_right : ∀ d : Fin 73, mapCl73 (σ_inv d) = d := fun d => (hsurj73 d).choose_spec
  have hσ_inj : Function.Injective σ_inv := by
    intro d1 d2 heq
    have h1 := hσ_right d1
    rw [heq, hσ_right d2] at h1
    exact h1.symm
  have hσ_surj : Function.Surjective σ_inv := Finite.injective_iff_surjective.mp hσ_inj
  have hmap_inv : ∀ d : Fin 73, (Cp.getD (σ_inv d).val []).map (img f) = Cl0.getD d.val [] := by
    intro d
    have h1 := hmapCl ⟨(σ_inv d).val, by omega⟩
    have h2 : mapCl ⟨(σ_inv d).val, by omega⟩ = d := hσ_right d
    rwa [h2] at h1
  have hCp_cl_len : ∀ d : Fin 73, (Cp.getD (σ_inv d).val []).length = 3 := by
    intro d
    have h1 := congrArg List.length (hmap_inv d)
    rw [List.length_map, (Cl0_clause_shape d.val d.2).1] at h1
    exact h1
  let occVarN : ℕ × ℕ → ℕ := fun o =>
    if hd : o.1 < 73 then (Cp.getD (σ_inv ⟨o.1, hd⟩).val []).getD o.2 0 / 2 else 0
  have hocc_def : ∀ (d : Fin 73) (p : ℕ), occVarN (d.val, p) = (Cp.getD (σ_inv d).val []).getD p 0 / 2 := by
    intro d p
    simp only [occVarN, dif_pos d.2, Fin.eta]
  have hocc_lt : ∀ (d : Fin 73) (p : Fin 3), occVarN (d.val, p.val) < 73 := by
    intro d p
    rw [hocc_def d p.val]
    have h1 := hsq.1 (σ_inv d).val (by omega) p.val (by rw [hCp_cl_len d]; exact p.2)
    omega
  let occVar : Fin 73 × Fin 3 → Fin 73 := fun o => ⟨occVarN (o.1.val, o.2.val), hocc_lt o.1 o.2⟩
  have hdeg2 : ∀ v : Fin 73, 2 ≤ (Finset.univ.filter (fun o : Fin 73 × Fin 3 => occVar o = v)).card :=
    deg2_of_lift Cp f hsq hbad hminl hlen73 σ_inv hσ_surj hCp_cl_len occVarN hocc_def hocc_lt
  have hcut_eq : ∀ (x d1 p1 d2 p2 m : ℕ), checkCutB x d1 p1 d2 p2 m = true →
      occVarN (d1, p1) = occVarN (d2, p2) :=
    cut_forces_eq Cp f hbad hlen73 σ_inv hσ_surj hmap_inv hCp_cl_len occVarN hocc_def
  have hstep_eq : ∀ x s, checkStepB x s = true → occVarN (s.1, s.2.1) = occVarN (s.2.2.1, s.2.2.2.1) := by
    intro x s hs
    rcases s with ⟨du, pu, dv, pv, m, sw⟩
    dsimp only [checkStepB] at hs
    cases sw
    · exact hcut_eq x du pu dv pv m hs
    · exact (hcut_eq x dv pv du pu m hs).symm
  have hK_deg2 : ∀ v : Fin 73, 2 ≤ (K_finset.filter (fun o => occVar o = v)).card := by
    intro v
    by_cases hexD : ∃ o ∈ D_finset, occVar o = v
    · rcases hexD with ⟨o, hoD, hov⟩
      have ho_mem : (o.1.val, o.2.val) ∈ droppedList := (D_finset_mem o).mp hoD
      simp only [droppedList, List.mem_flatMap] at ho_mem
      rcases ho_mem with ⟨comp, hcomp_mem, ho_comp⟩
      have hc_ok := cert_parts.1 comp hcomp_mem
      have hk_disj := cert_parts.2.2.2.2 comp hcomp_mem
      rcases comp with ⟨x, root, tree⟩
      cases tree with
      | nil => simp [compDropped] at ho_comp
      | cons hd rest =>
        rcases hd with ⟨du0, pu0, d2, p2, m0, sw0⟩
        simp only [checkCompB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc_ok
        rcases hc_ok with ⟨⟨⟨⟨⟨hr1, hr2⟩, hd2⟩, hp2⟩, hr_ne⟩, htree_ok⟩
        have hall_eq := checkTreeB_sound x occVarN (hstep_eq x)
          ((du0, pu0, d2, p2, m0, sw0) :: rest) [root] (occVarN root) htree_ok
          (fun w hw => by simp only [List.mem_singleton] at hw; rw [hw])
        have hk2_eq : occVarN (d2, p2) = occVarN root :=
          hall_eq (du0, pu0, d2, p2, m0, sw0) List.mem_cons_self
        simp only [compDropped, List.mem_map] at ho_comp
        rcases ho_comp with ⟨s, hs_rest, hs_eq⟩
        have ho_eq : occVarN (o.1.val, o.2.val) = occVarN root := by
          rw [← hs_eq]
          exact hall_eq s (List.mem_cons_of_mem _ hs_rest)
        let k1 : Fin 73 × Fin 3 := (⟨root.1, hr1⟩, ⟨root.2, hr2⟩)
        let k2 : Fin 73 × Fin 3 := (⟨d2, hd2⟩, ⟨p2, hp2⟩)
        have hk1_ne_k2 : k1 ≠ k2 := by
          intro heq
          apply hr_ne
          exact Prod.ext (congrArg (fun z : Fin 73 × Fin 3 => z.1.val) heq)
            (congrArg (fun z : Fin 73 × Fin 3 => z.2.val) heq)
        have hk1_notD : k1 ∉ D_finset := by
          rw [D_finset_mem]
          exact hk_disj root (by simp [compKept])
        have hk2_notD : k2 ∉ D_finset := by
          rw [D_finset_mem]
          exact hk_disj (d2, p2) (by simp [compKept])
        have hk1_v : occVar k1 = v := by
          rw [← hov]
          apply Fin.ext
          exact ho_eq.symm
        have hk2_v : occVar k2 = v := by
          rw [← hov]
          apply Fin.ext
          exact hk2_eq.trans ho_eq.symm
        have hsub : ({k1, k2} : Finset (Fin 73 × Fin 3)) ⊆ K_finset.filter (fun o => occVar o = v) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, K_finset, Finset.mem_sdiff, Finset.mem_univ, true_and]
          rcases hz with rfl | rfl
          · exact ⟨hk1_notD, hk1_v⟩
          · exact ⟨hk2_notD, hk2_v⟩
        have hcard2 : ({k1, k2} : Finset (Fin 73 × Fin 3)).card = 2 := Finset.card_pair hk1_ne_k2
        calc 2 = ({k1, k2} : Finset (Fin 73 × Fin 3)).card := hcard2.symm
          _ ≤ (K_finset.filter (fun o => occVar o = v)).card := Finset.card_le_card hsub
    · have hsub : Finset.univ.filter (fun o : Fin 73 × Fin 3 => occVar o = v) ⊆
          K_finset.filter (fun o => occVar o = v) := by
        intro o ho
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
        simp only [Finset.mem_filter, K_finset, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨fun hD => hexD ⟨o, hD, ho⟩, ho⟩
      exact le_trans (hdeg2 v) (Finset.card_le_card hsub)
  have hsum_ge : 146 ≤ ∑ v : Fin 73, (K_finset.filter (fun o => occVar o = v)).card := by
    calc 146 = ∑ _v : Fin 73, 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          rfl
      _ ≤ ∑ v : Fin 73, (K_finset.filter (fun o => occVar o = v)).card :=
        Finset.sum_le_sum (fun v _ => hK_deg2 v)
  have hsum_eq : ∑ v : Fin 73, (K_finset.filter (fun o => occVar o = v)).card = K_finset.card :=
    sum_filter_card_eq K_finset occVar
  have hcardK : K_finset.card = 145 := K_finset_card
  omega

end PEqualNP.Outside.L_lib_27759

theorem PEqualNP.Outside.L_lib_27759 : (
  ¬ (∀ (Cl : List (List ℕ)),
    Cl = [[0, 3, 5], [7, 9, 11], [13, 14, 0], [16, 18, 20], [22, 24, 27], [28, 30, 32], [0, 35, 10], [37, 38, 1], [27, 40, 38], [43, 45, 46], [29, 41, 18], [48, 18, 50], [44, 52, 15], [52, 31, 18], [53, 55, 57], [59, 6, 40], [47, 55, 60], [63, 65, 35], [61, 50, 67], [68, 70, 73], [33, 37, 72], [74, 16, 18], [57, 28, 53], [77, 42, 73], [77, 50, 78], [63, 13, 19], [56, 21, 34], [53, 70, 30], [11, 75, 79], [40, 53, 68], [43, 80, 14], [47, 31, 73], [82, 85, 45], [47, 87, 89], [91, 6, 0], [48, 27, 84], [36, 47, 45], [53, 92, 51], [94, 21, 51], [0, 4, 35], [59, 5, 17], [57, 5, 95], [19, 90, 75], [60, 45, 22], [11, 80, 23], [29, 96, 88], [86, 4, 48], [36, 56, 44], [32, 41, 95], [77, 75, 57], [18, 56, 61], [25, 2, 12], [67, 60, 99], [31, 39, 1], [25, 11, 73], [0, 40, 100], [91, 18, 100], [89, 99, 22], [53, 101, 82], [100, 77, 52], [94, 92, 1], [94, 69, 48], [80, 22, 41], [50, 0, 81], [60, 1, 37], [58, 21, 82], [26, 12, 96], [6, 90, 68], [56, 96, 9], [17, 37, 0], [46, 58, 30], [64, 28, 46], [7, 19, 5]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 73)
  ) := by
  intro h
  rcases h PEqualNP.Outside.L_lib_27759.Cl0 rfl with ⟨Cp, f, hfold, hlen⟩
  exact PEqualNP.Outside.L_lib_27759.main_refute Cp f hfold hlen
