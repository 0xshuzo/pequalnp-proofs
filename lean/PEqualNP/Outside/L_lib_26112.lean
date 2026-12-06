import Mathlib
import PEqualNP.Defs

-- Uses the local checked no-flip witness from L-lib-26064.

namespace PEqualNP.Outside.L_lib_26112_aux

def target : List (List ℕ) := [
  [2, 4, 7],
  [0, 3, 10],
  [2, 6, 8],
  [4, 8, 13],
  [6, 9, 13],
  [0, 4, 6],
  [2, 9, 10],
  [0, 2, 13]
]

def occurrence (x : ℕ) : List ℕ := ([
  [1, 5, 7],
  [0, 1, 2, 6, 7],
  [0, 3, 5],
  [0, 2, 4, 5],
  [2, 3, 4, 6],
  [1, 6],
  [3, 4, 7]
]).getD x []

def splitModel (x z : ℕ) : ℕ := (([
  [0, 78, 48, 2, 76, 76, 48, 0],
  [0, 56, 49, 49, 1, 1, 1, 1, 17, 17, 17, 17, 1, 1, 1, 1, 76, 56, 108, 56, 4, 76, 36, 108, 76, 24, 124, 56, 4, 76, 69, 0],
  [0, 56, 67, 73, 48, 48, 67, 0],
  [0, 71, 1, 4, 83, 71, 69, 69, 48, 50, 0, 4, 48, 50, 48, 0],
  [0, 1, 67, 1, 12, 1, 75, 1, 110, 36, 67, 67, 42, 36, 42, 0],
  [0, 78, 17, 0],
  [0, 52, 12, 12, 3, 19, 3, 0]
]).getD x []).getD z 0

def deletionModel (c : ℕ) : ℕ := [56, 49, 1, 52, 12, 48, 17, 3].getD c 0


def len (c : ℕ) := (target.getD c []).length
def lit (c p : ℕ) := (target.getD c []).getD p 0
def var (c p : ℕ) := lit c p / 2
def rank (x c : ℕ) := (occurrence x).idxOf c

def value (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)
def toggle (A : ℕ → Bool) (x : ℕ) (b : Bool) (l : ℕ) : Bool :=
  (value A l) != (b && (l / 2 == x))

def sep (V : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p < len c, ∃ q < len c, V (lit c p) ≠ V (lit c q)

def three (V : ℕ → Bool) (c : ℕ) : Bool :=
  (V (lit c 0) != V (lit c 1)) || (V (lit c 0) != V (lit c 2))

lemma sep_iff (V : ℕ → Bool) (c : ℕ) (h : len c = 3) :
    three V c = true ↔ sep V c := by
  constructor
  · intro he
    simp only [three, Bool.or_eq_true, bne_iff_ne] at he
    rcases he with he | he
    · exact ⟨0,by omega,1,by omega,he⟩
    · exact ⟨0,by omega,2,by omega,he⟩
  · rintro ⟨p,hp,q,hq,he⟩
    by_contra hn
    obtain ⟨h1,h2⟩ : V (lit c 0) = V (lit c 1) ∧ V (lit c 0) = V (lit c 2) := by
      simpa [three] using hn
    have pe : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    have qe : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases pe with rfl | rfl | rfl <;> rcases qe with rfl | rfl | rfl <;> simp_all

lemma three_congr {V W : ℕ → Bool} {c : ℕ} (h : ∀ p : Fin 3, V (lit c p.val) = W (lit c p.val)) :
    three V c = three W c := by
  unfold three
  rw [show V (lit c 0) = _ from h 0, show V (lit c 1) = _ from h 1, show V (lit c 2) = _ from h 2] <;> rfl

def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack n (fun i => f (i+1)))

lemma pack_lt (n : ℕ) (f : ℕ → Bool) : pack n f < 2^n := by
  induction n generalizing f with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.bit_lt_two_pow_succ_iff.mpr (ih _)

lemma pack_bit (n i : ℕ) (f : ℕ → Bool) (hi : i < n) : (pack n f).testBit i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [pack]
    | succ i => rw [pack, Nat.testBit_bit_succ]; exact ih i _ (by omega)

lemma len3 : ∀ c : Fin 8, len c.val = 3 := by decide
lemma bounded : ∀ (c : Fin 8) (p : Fin 3), var c.val p.val < 7 := by decide
lemma distinctVars : ∀ (i : Fin 8) (p q : Fin 3),
    var i.val p.val = var i.val q.val → p = q := by decide

lemma occurs : ∀ v : Fin 7, ∃ (c : Fin 8) (p : Fin 3), var c.val p.val = v.val :=
  by decide +kernel

lemma shape : ∀ c < target.length, len c = 3 ∧ (∀ p < len c,
    var c p < 7 ∧ ∀ q < p, var c q ≠ var c p) := by
  intro c hc
  let i : Fin 8 := ⟨c,hc⟩
  have hl : len c = 3 := len3 i
  refine ⟨hl,?_⟩
  intro p hp
  let j : Fin 3 := ⟨p,by omega⟩
  refine ⟨bounded i j,?_⟩
  intro q hq he
  have e := distinctVars i ⟨q,by omega⟩ j he
  have he' : q = p := congrArg Fin.val e
  omega

lemma used : ∀ v < 7, ∃ c < target.length, ∃ p < len c, var c p = v := by
  intro v hv
  obtain ⟨c,p,h⟩ := occurs ⟨v,hv⟩
  exact ⟨c.val,c.isLt,p.val,by rw [len3 c]; exact p.isLt,h⟩

lemma deletion : ∀ c d : Fin 8, d ≠ c →
    three (value (deletionModel c.val).testBit) d.val = true := by decide +kernel

theorem minimal (c : ℕ) (hc : c < target.length) :
    ∃ A : ℕ → Bool, ∀ d < target.length, d ≠ c → sep (value A) d := by
  refine ⟨(deletionModel c).testBit,?_⟩
  intro d hd he
  exact (sep_iff _ _ (len3 ⟨d,hd⟩)).mp (deletion ⟨c,hc⟩ ⟨d,hd⟩ (fun h => he (congrArg Fin.val h)))

def testAll (w : ℕ) : Bool := (List.range 8).all (three (value w.testBit))

set_option maxRecDepth 12000 in
lemma no_good : ∀ w : Fin 128, testAll w.val = false := by decide +kernel

theorem unsat : ¬ ∃ A : ℕ → Bool, ∀ c < target.length, sep (value A) c := by
  rintro ⟨A,hA⟩
  let w := pack 7 A
  have no := no_good ⟨w,pack_lt 7 A⟩
  have yes : testAll w = true := by
    unfold testAll
    apply List.all_eq_true.mpr
    intro c hc
    let i : Fin 8 := ⟨c,List.mem_range.mp hc⟩
    have ho : three (value A) c = true := (sep_iff _ _ (len3 i)).mpr (hA c i.isLt)
    rw [← ho]
    apply three_congr
    intro p
    change ((pack 7 A).testBit (var c p.val) != (lit c p.val % 2 == 1)) = _
    rw [pack_bit _ _ _ (bounded i p)]
    rfl
  exact Bool.noConfusion (yes.symm.trans no)

def marked (x z c : ℕ) := z.testBit (rank x c)

def varied (x z : ℕ) : Bool :=
  (List.range (occurrence x).length).any (fun i => z.testBit i) &&
    (List.range (occurrence x).length).any (fun i => !z.testBit i)

def checked (x : ℕ) : Prop :=
  ∀ z : Fin (2^(occurrence x).length), varied x z.val = true →
    (List.range 8).all (fun c =>
      three (toggle (splitModel x z.val).testBit x (marked x z.val c)) c) = true

set_option maxRecDepth 12000 in
lemma checkedAll (x : Fin 7) : checked x.val := by
  fin_cases x <;> unfold checked <;> decide +kernel

lemma rank_cert : ∀ (i : Fin 8) (p : Fin 3),
    let x := var i.val p.val
    rank x i.val < (occurrence x).length ∧ (occurrence x).getD (rank x i.val) 8 = i.val :=
  by decide +kernel

def occursWith (x : ℕ) (g : ℕ → Bool) (b : Bool) : Prop :=
  ∃ c < target.length, g c = b ∧ ∃ p < len c, var c p = x

theorem noFlip : ¬ ∃ (x : ℕ) (g : ℕ → Bool), x < 7 ∧ occursWith x g true ∧ occursWith x g false ∧
    ¬ ∃ A : ℕ → Bool, ∀ c < target.length, sep (toggle A x (g c)) c := by
  rintro ⟨x,g,hx,⟨c,hc,h1,p,hp,e1⟩,⟨d,hd,h0,q,hq,e0⟩,no⟩
  let bits (i : ℕ) := g ((occurrence x).getD i 8)
  let z := pack (occurrence x).length bits
  have matchMark (i : Fin 8) (j : Fin 3) (e : var i.val j.val = x) :
      rank x i.val < (occurrence x).length ∧ marked x z i.val = g i.val := by
    have h := rank_cert i j
    dsimp only at h
    rw [e] at h
    refine ⟨h.1,?_⟩
    unfold marked z
    rw [pack_bit _ _ _ h.1]
    unfold bits
    rw [h.2]
  have hp' : p < 3 := by rwa [len3 ⟨c,hc⟩] at hp
  have hq' : q < 3 := by rwa [len3 ⟨d,hd⟩] at hq
  have hct := matchMark ⟨c,hc⟩ ⟨p,hp'⟩ e1
  have hdf := matchMark ⟨d,hd⟩ ⟨q,hq'⟩ e0
  have ok : varied x z = true := by
    rw [varied,Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨_,List.mem_range.mpr hct.1,hct.2.trans h1⟩,
      List.any_eq_true.mpr ⟨_,List.mem_range.mpr hdf.1,by
        change !marked x z d = true
        rw [hdf.2,h0]; rfl⟩⟩
  have sol := checkedAll ⟨x,hx⟩ ⟨z,pack_lt _ _⟩ ok
  apply no
  refine ⟨(splitModel x z).testBit,?_⟩
  intro i hi
  let j : Fin 8 := ⟨i,hi⟩
  apply (sep_iff _ _ (len3 j)).mp
  have val := List.all_eq_true.mp sol i (List.mem_range.mpr j.isLt)
  rw [← val]
  apply three_congr
  intro p
  by_cases ep : var i p.val = x
  · exact congrArg (fun g0 => toggle (splitModel x z).testBit x g0 (lit i p.val))
      (matchMark j p ep).2.symm
  · have ep' : (lit i p.val / 2 == x) = false :=
      Bool.eq_false_iff.mpr (fun h => ep (beq_iff_eq.mp h))
    change toggle (splitModel x z).testBit x (g i) (lit i p.val) =
      toggle (splitModel x z).testBit x (marked x z i) (lit i p.val)
    simp [toggle,ep']

lemma same_place (C : List ℕ) (g : ℕ→ℕ) (p : ℕ) (hp : p<C.length) :
    (C.map (fun l => 2*g (l/2)+l % 2)).getD p 0 =
      2*g (C.getD p 0/2)+(C.getD p 0) % 2 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp),List.getD_eq_getElem _ _ hp,List.getElem_map]

lemma shuffle_value : ∀ (a s b : Bool), ((a != b) != s) = ((a != s) != b) := by decide +kernel

theorem no_cut (C : List (List ℕ)) (g : ℕ→ℕ) (hl : C.length=target.length)
    (hm : ∀ c<C.length, (C.getD c []).map (fun l => 2*g (l/2)+l % 2)=target.getD c [])
    (hUsed : ∀ v<C.length, ∃ c<C.length, ∃ p<(C.getD c []).length, (C.getD c []).getD p 0/2=v)
    (hB : ¬ ∃ A : ℕ→Bool, ∀ c<C.length,
      ∃ p<(C.getD c []).length, ∃ q<(C.getD c []).length,
        value A ((C.getD c []).getD p 0)≠value A ((C.getD c []).getD q 0)) : False := by
  classical
  let t (c p : ℕ) := (C.getD c []).getD p 0
  have hlen (c : ℕ) (hc : c<C.length) : (C.getD c []).length=len c := by
    have h := congrArg List.length (hm c hc)
    simpa [len] using h
  have he (c : ℕ) (hc : c<C.length) (p : ℕ) (hp : p<len c) :
      lit c p=2*g (t c p/2)+t c p % 2 := by
    have hp' : p<(C.getD c []).length := (hlen c hc).symm ▸ hp
    have h := same_place (C.getD c []) g p hp'
    rw [hm c hc] at h
    exact h
  have same (c : ℕ) (hc : c<C.length) (p : ℕ) (hp : p<len c) :
      var c p=g (t c p/2) ∧ lit c p % 2=t c p % 2 := by
    have h := he c hc p hp
    change lit c p/2 = _ ∧ _
    rw [h]
    omega
  have g_bound (a : Fin 8) : g a.val<7 := by
    obtain ⟨c,hc,p,hp,ha⟩ := hUsed a.val (by rw [hl]; exact a.isLt)
    rw [hlen c hc] at hp
    have hc' : c<target.length := hl ▸ hc
    have H := ((shape c hc').2 p hp).1
    rwa [(same c hc p hp).1,show t c p/2=a.val from ha] at H
  let gg (a : Fin 8) : Fin 7 := ⟨g a.val,g_bound a⟩
  have nt : ¬ Function.Injective gg := by
    intro hi
    have H := Fintype.card_le_of_injective gg hi
    norm_num at H
  have dups : ∃ a b : Fin 8, gg a=gg b ∧ a≠b := by
    by_contra! h
    exact nt (fun a b he=>h a b he)
  obtain ⟨a,b,hab,hn⟩ := dups
  let x := g b.val
  have hx : g a.val=x := congrArg Fin.val hab
  have hn' : a.val≠b.val := fun e=>hn (Fin.ext e)
  let tag (c : ℕ) : Bool := decide (∃ p, p<len c ∧ t c p/2=b.val)
  have good_tag (c : ℕ) (hc : c<C.length) (p : ℕ) (hp : p<len c) :
      (tag c && (var c p == x)) = (t c p/2 == b.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [tag,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    constructor
    · rintro ⟨⟨q,hq,hb⟩,hg⟩
      have hc' : c<target.length := hl ▸ hc
      have hq' : var c q=x := by rw [(same c hc q hq).1,hb]
      have h3 := (shape c hc').1
      have h := distinctVars ⟨c,hc'⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ (hg.trans hq'.symm)
      have h' : p=q := congrArg Fin.val h
      exact h'.symm ▸ hb
    · intro h
      exact ⟨⟨p,hp,h⟩,by rw [(same c hc p hp).1,h]⟩
  have ht (u : Fin 8) : ∃ c<C.length, ∃ p<len c, t c p/2=u.val := by
    obtain ⟨c,hc,p,hp,he⟩ := hUsed u.val (by rw [hl]; exact u.isLt)
    exact ⟨c,hc,p,hlen c hc ▸ hp,he⟩
  apply noFlip
  obtain ⟨i,hi,p,hp,hb⟩ := ht b
  obtain ⟨j,hj,q,hq,ha⟩ := ht a
  have hb' : var i p=x := by rw [(same i hi p hp).1,hb]
  have ha' : var j q=x := by rw [(same j hj q hq).1,ha,hx]
  have hf : tag j=false := by
    rw [← Bool.not_eq_true]
    intro he
    have e := (Bool.and_eq_true_iff.mpr ⟨he,beq_iff_eq.mpr ha'⟩)
    rw [good_tag j hj q hq] at e
    exact hn' (ha.symm.trans (beq_iff_eq.mp e))
  refine ⟨x,tag,g_bound b,⟨i,hl ▸ hi,decide_eq_true ⟨p,hp,hb⟩,p,hp,hb'⟩,
    ⟨j,hl ▸ hj,hf,q,hq,ha'⟩,?_⟩
  rintro ⟨A,hA⟩
  let B (v : ℕ) := (A (g v)) != (v == b.val)
  have hV (c : ℕ) (hc : c<C.length) (p : ℕ) (hp : p<len c) :
      value B (t c p) = toggle A x (tag c) (lit c p) := by
    unfold value toggle
    simp only [value,B]
    change ((A (g (t c p/2)) != ((t c p/2) == b.val)) != (t c p % 2 == 1)) =
      ((A (var c p) != (lit c p % 2 == 1)) != (tag c && (var c p == x)))
    rw [(same c hc p hp).2,good_tag _ hc p hp,(same c hc p hp).1]
    exact shuffle_value _ _ _
  apply hB
  refine ⟨B,fun c hc=>?_⟩
  obtain ⟨p,hp,q,hq,hd⟩ := hA c (hl ▸ hc)
  refine ⟨p,(hlen c hc).symm ▸ hp,q,(hlen c hc).symm ▸ hq,?_⟩
  change value B (t c p) ≠ value B (t c q)
  rwa [hV _ hc p hp,hV _ hc q hq]

end PEqualNP.Outside.L_lib_26112_aux

theorem PEqualNP.Outside.L_lib_26112 :
    ∃ (Cl : List (List ℕ)) (n : ℕ),
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let cutting : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F g =>
    Cp.length = F.length ∧ ∀ c : ℕ, c < Cp.length → (Cp.getD c []).map (fun l => 2 * g (l / 2) + l % 2) = F.getD c []
  n ≤ 7 ∧ Cl.length = n + 1 ∧ bad Cl ∧ minl Cl ∧
  (∀ c : ℕ, c < Cl.length → ((Cl.getD c []).length = 3 ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) ∧
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) ∧
  (¬ ∃ (Cp : List (List ℕ)) (g : ℕ → ℕ), cutting Cp Cl g ∧ sq Cp ∧ bad Cp) := by
  open L_lib_26112_aux in
  refine ⟨target,7,by decide,rfl,unsat,minimal,shape,used,?_⟩
  rintro ⟨C,g,⟨hl,hm⟩,⟨_,hUsed⟩,hB⟩
  exact no_cut C g hl hm hUsed hB
