import PEqualNP.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace PEqualNP.Outside.L_lib_27736

abbrev P := Fin 3
abbrev R := Fin 67
structure Edge where
  child : ℕ
  parent : ℕ
  v : ℕ
  w : ℕ
deriving Inhabited

def base : List (List ℕ) := [[1, 3, 5], [7, 9, 10], [12, 14, 3], [16, 18, 21], [19, 23, 6], [24, 1, 27], [21, 15, 29], [12, 24, 30], [33, 35, 25], [4, 36, 39], [41, 4, 42], [24, 26, 45], [9, 6, 46], [4, 48, 3], [47, 51, 32], [53, 54, 56], [7, 15, 35], [3, 0, 40], [24, 17, 58], [60, 40, 9], [44, 62, 65], [57, 67, 35], [69, 13, 15], [70, 57, 63], [21, 32, 57], [72, 46, 67], [10, 56, 73], [75, 27, 68], [50, 29, 77], [42, 78, 23], [81, 44, 37], [82, 47, 84], [60, 43, 31], [2, 31, 79], [81, 87, 34], [56, 59, 87], [63, 44, 75], [13, 23, 19], [72, 41, 28], [89, 11, 91], [85, 36, 53], [25, 46, 61], [41, 8, 74], [62, 22, 46], [25, 90, 34], [7, 22, 8], [24, 19, 9], [11, 88, 3], [0, 13, 46], [8, 59, 84], [37, 71, 10], [25, 77, 15], [39, 10, 23], [79, 68, 24], [77, 72, 64], [87, 41, 79], [51, 34, 44], [43, 40, 66], [49, 9, 89], [55, 58, 2], [87, 6, 44], [0, 61, 11], [37, 64, 22], [64, 50, 88], [83, 61, 31], [66, 76, 81], [20, 48, 81]]

def entries : List Edge := [
  ⟨144,0,0,21974094155134⟩,
  ⟨183,0,0,31037526478335⟩,
  ⟨52,144,0,66689261957763⟩,
  ⟨16,52,0,38534122722645⟩,
  ⟨51,1,1,21821354825599⟩,
  ⟨99,1,1,31869698542957⟩,
  ⟨143,51,1,31221472929412⟩,
  ⟨8,99,1,50729300349635⟩,
  ⟨41,8,1,39468657701380⟩,
  ⟨179,8,1,30743634255401⟩,
  ⟨39,2,2,31037526478335⟩,
  ⟨135,3,3,48548128614546⟩,
  ⟨181,3,3,47604371167057⟩,
  ⟨37,181,3,39572459124540⟩,
  ⟨48,181,3,43274999773052⟩,
  ⟨59,4,4,44136685496458⟩,
  ⟨137,59,4,30620969997933⟩,
  ⟨140,59,4,4237037804905⟩,
  ⟨175,59,4,47131197783597⟩,
  ⟨36,175,4,30900103252475⟩,
  ⟨147,175,4,21974112946299⟩,
  ⟨127,36,4,46186188698246⟩,
  ⟨157,5,5,23039267678342⟩,
  ⟨185,5,5,48385009578625⟩,
  ⟨78,185,5,23484494882294⟩,
  ⟨118,185,5,5814892610932⟩,
  ⟨152,78,5,46229266199188⟩,
  ⟨111,6,6,37399182471604⟩,
  ⟨145,6,6,30899884363193⟩,
  ⟨21,111,6,29635643903593⟩,
  ⟨67,111,6,47667747102313⟩,
  ⟨49,7,7,41076815144276⟩,
  ⟨155,7,7,30899885149561⟩,
  ⟨19,49,7,29360732379817⟩,
  ⟨68,49,7,11581429799465⟩,
  ⟨55,9,8,37433542210228⟩,
  ⟨113,10,9,42490964832660⟩,
  ⟨139,113,9,4228445773161⟩,
  ⟨12,139,9,26770364139389⟩,
  ⟨18,11,10,13177278629993⟩,
  ⟨72,18,10,22000579502550⟩,
  ⟨198,18,10,23100090671574⟩,
  ⟨89,13,11,43598447145602⟩,
  ⟨136,89,11,32291712312876⟩,
  ⟨112,136,11,40851580774802⟩,
  ⟨123,15,12,3692073452916⟩,
  ⟨26,123,12,66788102544011⟩,
  ⟨54,123,12,27877561212281⟩,
  ⟨22,26,12,30735160262188⟩,
  ⟨138,54,12,40293233451670⟩,
  ⟨33,22,12,48530243568323⟩,
  ⟨132,22,12,40733095674323⟩,
  ⟨153,22,12,23804478916419⟩,
  ⟨161,22,12,23786627973827⟩,
  ⟨34,17,13,14842390351401⟩,
  ⟨82,17,13,2056788249977⟩,
  ⟨116,20,14,23140892837334⟩,
  ⟨85,116,14,46394629708457⟩,
  ⟨98,23,15,23786762162883⟩,
  ⟨100,23,15,48530444866243⟩,
  ⟨194,100,15,6580745735529⟩,
  ⟨44,24,16,3314355697524⟩,
  ⟨73,24,16,13177278570025⟩,
  ⟨50,25,17,43764422375252⟩,
  ⟨104,25,17,48331657395753⟩,
  ⟨134,25,17,29635648503340⟩,
  ⟨169,50,17,19637632347582⟩,
  ⟨65,104,17,38094470279814⟩,
  ⟨31,27,2,23039267154050⟩,
  ⟨121,28,18,24138761874822⟩,
  ⟨92,121,18,46194537296532⟩,
  ⟨186,121,18,13054607769129⟩,
  ⟨150,92,18,6555917487465⟩,
  ⟨156,29,19,12488701777529⟩,
  ⟨53,30,20,24138777799042⟩,
  ⟨58,53,20,4237021027705⟩,
  ⟨115,53,20,12484448766073⟩,
  ⟨126,53,20,26381578734969⟩,
  ⟨166,53,20,1489852632441⟩,
  ⟨172,53,20,11381498645881⟩,
  ⟨97,32,21,12488700204669⟩,
  ⟨87,97,21,44483353635004⟩,
  ⟨171,87,21,39099265741462⟩,
  ⟨60,35,22,22142649221590⟩,
  ⟨91,35,22,14801584492073⟩,
  ⟨170,35,22,31869714663851⟩,
  ⟨182,35,22,31492831431043⟩,
  ⟨109,60,22,13179157618217⟩,
  ⟨42,38,23,30899355879659⟩,
  ⟨146,42,23,12487658976892⟩,
  ⟨76,146,23,23803809925251⟩,
  ⟨174,40,24,41221792835460⟩,
  ⟨199,40,24,38499029381780⟩,
  ⟨168,43,25,3691540788852⟩,
  ⟨190,168,25,39421099449721⟩,
  ⟨84,190,25,23424392750422⟩,
  ⟨122,45,26,11045593552505⟩,
  ⟨177,46,27,24139645816139⟩,
  ⟨70,47,28,24172797594987⟩,
  ⟨74,47,28,22041381691862⟩,
  ⟨79,47,28,23581127443926⟩,
  ⟨63,70,28,63778601104022⟩,
  ⟨105,63,28,14684008942953⟩,
  ⟨106,56,29,38092549190294⟩,
  ⟨148,56,29,39598541304468⟩,
  ⟨178,56,29,37398645600916⟩,
  ⟨96,57,30,26886750521451⟩,
  ⟨125,57,30,22150167519878⟩,
  ⟨184,96,30,21721822402115⟩,
  ⟨193,96,30,6580745735529⟩,
  ⟨71,61,31,13185606360617⟩,
  ⟨108,61,31,46291534838460⟩,
  ⟨129,61,31,32418737399430⟩,
  ⟨164,62,32,24070095799875⟩,
  ⟨187,62,32,22000915309014⟩,
  ⟨189,62,32,37943564327289⟩,
  ⟨173,64,33,6581821574505⟩,
  ⟨195,173,33,39074536190422⟩,
  ⟨77,195,33,46572863583868⟩,
  ⟨83,66,34,23585762420182⟩,
  ⟨160,66,34,25986324368835⟩,
  ⟨151,69,35,4355149405993⟩,
  ⟨80,75,36,46495552074364⟩,
  ⟨114,80,36,23415770744278⟩,
  ⟨163,80,36,24069723580550⟩,
  ⟨110,81,37,30801307492822⟩,
  ⟨128,81,37,48385010627206⟩,
  ⟨154,86,38,23123712992598⟩,
  ⟨162,154,38,46839118961321⟩,
  ⟨196,154,38,39193981121158⟩,
  ⟨101,88,39,38734161596883⟩,
  ⟨167,88,39,41007301400129⟩,
  ⟨159,167,39,68878891610758⟩,
  ⟨102,90,40,20839437060203⟩,
  ⟨197,90,40,31294242131497⟩,
  ⟨200,90,40,31835355581803⟩,
  ⟨192,93,41,6580745735529⟩,
  ⟨120,95,42,13192049073705⟩,
  ⟨149,95,42,4381722479977⟩,
  ⟨107,103,43,41221273265798⟩,
  ⟨165,103,43,23478180875641⟩,
  ⟨180,103,43,38875946366844⟩,
  ⟨176,117,44,47262194286124⟩,
  ⟨191,117,44,46428955351721⟩,
  ⟨142,176,44,21555085203835⟩,
  ⟨133,119,45,20573114882731⟩,
  ⟨131,124,23,40292151321222⟩]

def ranks : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 39, 0, 0, 0, 4, 0, 40, 34, 0, 30, 49, 0, 0, 0, 47, 0, 0, 0, 0, 69, 0, 51, 55, 0, 20, 14, 0, 11, 0, 9, 89, 0, 62, 0, 0, 0, 15, 32, 64, 5, 3, 75, 48, 36, 0, 0, 76, 16, 84, 0, 0, 102, 0, 68, 0, 31, 35, 0, 99, 111, 41, 63, 100, 0, 91, 119, 25, 101, 123, 0, 56, 120, 96, 58, 0, 82, 0, 43, 0, 85, 71, 0, 0, 0, 107, 81, 59, 6, 60, 131, 134, 0, 65, 103, 104, 140, 112, 88, 126, 28, 45, 37, 124, 77, 57, 0, 26, 0, 138, 70, 97, 46, 0, 108, 78, 22, 127, 113, 0, 147, 52, 146, 66, 12, 44, 17, 50, 38, 18, 0, 145, 7, 1, 29, 90, 21, 105, 139, 73, 122, 27, 53, 128, 33, 74, 23, 0, 133, 121, 54, 129, 125, 114, 141, 79, 132, 94, 67, 86, 83, 80, 117, 92, 19, 143, 98, 106, 10, 142, 13, 87, 2, 109, 24, 72, 115, 0, 116, 95, 144, 137, 110, 61, 118, 130, 135, 42, 93, 136]

def edge (e : Fin 147) := entries.getD e.val default
def slot (r : R) (p : P) := 3*r.val+p.val
def code (r : R) (p : P) := (base.getD r.val []).getD p.val 0
def sg (l : ℕ) := l % 2 == 1
def rank (s : ℕ) := ranks.getD s 0

theorem shape (r : R) : (base.getD r.val []).length = 3 := by
  revert r; decide +kernel

theorem order (i : Fin 147) : rank (edge i).child = i.val+1 ∧
    rank (edge i).parent < rank (edge i).child := by revert i; decide +kernel

def prescribed (t : Edge) (r : R) (p : P) : Option Bool :=
  if code r p / 2 ≠ t.v then some (t.w.testBit (code r p / 2))
  else if slot r p = t.child then some true
  else if slot r p = t.parent then some false
  else none

def offers (t : Edge) (r : R) (b : Bool) :=
  ∃ p : P, prescribed t r p = some (b != sg (code r p))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certificates : ∀ i : Fin 147, ∀ r : R,
    offers (edge i) r true ∧ offers (edge i) r false := by
  unfold offers; decide +kernel

theorem countSlots {m : ℕ} (g : Fin m → R) (u : Fin m × P → ℕ) (lab : ℕ → ℕ)
    (aligned : ∀ i p, lab (u (i,p)) = code (g i) p / 2)
    (used : ∀ x : Fin m, ∃ z, u z = x.val)
    (bad : ∀ A : ℕ → Bool, ¬ ∀ i, ∃ p q : P,
      (A (u (i,p)) != sg (code (g i) p)) ≠ (A (u (i,q)) != sg (code (g i) q)))
    (sz : m ≤ 69) : False := by
  classical
  let s (z : Fin m × P) := slot (g z.1) z.2
  have hit (e : Fin 147) : ∃ z y, s z = (edge e).child ∧ s y = (edge e).parent ∧ u z = u y := by
    by_contra h
    let t := edge e
    let mark (x : ℕ) := decide (∃ z, s z = t.child ∧ u z = x)
    let A (x : ℕ) := if lab x = t.v then mark x else t.w.testBit (lab x)
    apply bad A
    intro i
    have val (p : P) (b : Bool) (hb : prescribed t (g i) p = some b) : A (u (i,p)) = b := by
      dsimp only [prescribed] at hb
      simp only [A,aligned]
      split <;> rename_i hv
      · rw [ite_eq_right (not_not_intro hv)] at hb
        by_cases hc : s (i,p) = t.child
        · have he : slot (g i) p = t.child := hc
          rw [ite_eq_left he] at hb
          exact (decide_eq_true (show ∃ z, s z = t.child ∧ u z = u (i,p) from
            ⟨(i,p),hc,rfl⟩)).trans (Option.some.inj hb)
        · have he : slot (g i) p ≠ t.child := hc
          rw [ite_eq_right he] at hb
          by_cases hp : slot (g i) p = t.parent
          · rw [ite_eq_left hp] at hb
            have hm : ¬ ∃ z, s z = t.child ∧ u z = u (i,p) := by
              rintro ⟨z,hz,hu⟩
              exact h ⟨z,(i,p),hz,hp,hu⟩
            exact (decide_eq_false hm).trans (Option.some.inj hb)
          · rw [ite_eq_right hp] at hb
            contradiction
      · simpa [hv] using hb
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := certificates e (g i)
    refine ⟨p,q,?_⟩
    rw [val _ _ hp,val _ _ hq]
    cases sg (code (g i) p) <;> cases sg (code (g i) q) <;> decide
  choose z y hz hy hu using hit
  have pick (x : Fin m) : ∃ a, u a = x.val ∧ ∀ b, u b = x.val → rank (s a) ≤ rank (s b) := by
    let T (n : ℕ) := ∃ b, u b = x.val ∧ rank (s b) = n
    obtain ⟨b,hb⟩ := used x
    have ex : ∃ n, T n := ⟨_,b,hb,rfl⟩
    obtain ⟨a,ha,hmin⟩ := Nat.find_spec ex
    exact ⟨a,ha,fun b hb => hmin ▸ Nat.find_min' ex ⟨b,hb,rfl⟩⟩
  choose a ha hmin using pick
  have dis (x : Fin m) (e : Fin 147) : a x ≠ z e := by
    intro eq
    have h := hmin x (y e) ((hu e).symm.trans (eq ▸ ha x))
    rw [eq,hz,hy] at h
    exact (Nat.not_le_of_lt (order e).2) h
  have inj : Function.Injective (Sum.elim a z) := by
    rintro (x|e) (b|d) h
    · exact congrArg Sum.inl (Fin.ext ((ha x).symm.trans ((congrArg u h).trans (ha b))))
    · exact (dis x d h).elim
    · exact (dis b e h.symm).elim
    · have h' := congrArg (fun k => rank (s k)) h
      change rank (s (z e)) = rank (s (z d)) at h'
      rw [hz,hz,(order e).1,(order d).1] at h'
      exact congrArg Sum.inr (Fin.ext (Nat.add_right_cancel h'))
  have bound := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at bound
  omega

def raw (F : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) :=
  ∃ p : ℕ, p < (F.getD i []).length ∧ ∃ q : ℕ, q < (F.getD i []).length ∧
    (A ((F.getD i []).getD p 0 / 2) != sg ((F.getD i []).getD p 0)) ≠
    (A ((F.getD i []).getD q 0 / 2) != sg ((F.getD i []).getD q 0))

def img (f : ℕ → ℕ) (l : ℕ) := 2*(f (l/2)/2) + (f (l/2)%2 + l%2)%2

theorem imgVar (f l) : img f l / 2 = f (l/2)/2 := by unfold img; omega

theorem imgSign (f l) : sg (img f l) = (sg (f (l/2)) != sg l) := by
  unfold sg img
  rcases Nat.mod_two_eq_zero_or_one (f (l/2)) with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one l with e|e <;> simp [Nat.add_mod,h,e]

theorem noFold (C : List (List ℕ)) (f : ℕ → ℕ)
    (hu : ∀ v < C.length, ∃ i < C.length, ∃ p < (C.getD i []).length, (C.getD i []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A, ∀ i < C.length, raw C A i)
    (onto : ∀ i < C.length, ∃ j < base.length, (C.getD i []).map (img f) = base.getD j [])
    (sz : C.length ≤ 69) : False := by
  classical
  let I := Fin C.length
  have sel (i : I) : ∃ r : R, (C.getD i.val []).map (img f) = base.getD r.val [] := by
    obtain ⟨j,hj,e⟩ := onto i i.isLt
    exact ⟨⟨j,hj⟩,e⟩
  choose g hg using sel
  have len (i : I) : (C.getD i.val []).length = 3 := by
    have e := congrArg List.length (hg i)
    simpa only [List.length_map,shape] using e
  let l (i : I) (p : P) := (C.getD i.val []).getD p.val 0
  have im (i : I) (p : P) : img f (l i p) = code (g i) p := by
    have hp : p.val < (C.getD i.val []).length := by rw [len]; exact p.isLt
    have hq : p.val < (base.getD (g i).val []).length := by rw [shape]; exact p.isLt
    have e := congrArg (fun t : List ℕ => t[p.val]?) (hg i)
    change ((C.getD i.val []).map (img f))[p.val]? = (base.getD (g i).val [])[p.val]? at e
    rw [List.getElem?_map,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hq] at e
    simpa only [l,code,List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hq] using Option.some.inj e
  let u (z : I × P) := l z.1 z.2 / 2
  apply countSlots g u (fun x => f x / 2) _ _ _ sz
  · intro i p; change f (l i p / 2) / 2 = code (g i) p / 2
    rw [← imgVar,im]
  · intro x
    obtain ⟨j,hj,p,hp,e⟩ := hu x x.isLt
    rw [len ⟨j,hj⟩] at hp
    exact ⟨(⟨j,hj⟩,⟨p,hp⟩),e⟩
  · intro A hh
    apply bad
    refine ⟨fun x => A x != sg (f x),fun i hi => ?_⟩
    let j : I := ⟨i,hi⟩
    obtain ⟨p,q,hn⟩ := hh j
    have val (k : P) : ((A (u (j,k)) != sg (f (u (j,k)))) != sg (l j k)) =
        (A (u (j,k)) != sg (code (g j) k)) := by
      rw [← im,imgSign]
      change ((A (u (j,k)) != sg (f (u (j,k)))) != sg (l j k)) =
        (A (u (j,k)) != (sg (f (u (j,k))) != sg (l j k)))
      cases A (u (j,k)) <;> cases sg (f (u (j,k))) <;> cases sg (l j k) <;> rfl
    exact ⟨p.val,by rw [len j]; exact p.isLt,q.val,by rw [len j]; exact q.isLt,
      (val p).symm ▸ (val q).symm ▸ hn⟩

end PEqualNP.Outside.L_lib_27736

open PEqualNP.Outside.L_lib_27736 in
theorem PEqualNP.Outside.L_lib_27736 : (¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [7, 9, 10], [12, 14, 3], [16, 18, 21], [19, 23, 6], [24, 1, 27], [21, 15, 29], [12, 24, 30], [33, 35, 25], [4, 36, 39], [41, 4, 42], [24, 26, 45], [9, 6, 46], [4, 48, 3], [47, 51, 32], [53, 54, 56], [7, 15, 35], [3, 0, 40], [24, 17, 58], [60, 40, 9], [44, 62, 65], [57, 67, 35], [69, 13, 15], [70, 57, 63], [21, 32, 57], [72, 46, 67], [10, 56, 73], [75, 27, 68], [50, 29, 77], [42, 78, 23], [81, 44, 37], [82, 47, 84], [60, 43, 31], [2, 31, 79], [81, 87, 34], [56, 59, 87], [63, 44, 75], [13, 23, 19], [72, 41, 28], [89, 11, 91], [85, 36, 53], [25, 46, 61], [41, 8, 74], [62, 22, 46], [25, 90, 34], [7, 22, 8], [24, 19, 9], [11, 88, 3], [0, 13, 46], [8, 59, 84], [37, 71, 10], [25, 77, 15], [39, 10, 23], [79, 68, 24], [77, 72, 64], [87, 41, 79], [51, 34, 44], [43, 40, 66], [49, 9, 89], [55, 58, 2], [87, 6, 44], [0, 61, 11], [37, 64, 22], [64, 50, 88], [83, 61, 31], [66, 76, 81], [20, 48, 81]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 69)) := by
  intro claim
  obtain ⟨C,f,⟨sq,bad,_,onto⟩,sz⟩ := claim base rfl
  exact noFold C f sq.2 bad onto sz
