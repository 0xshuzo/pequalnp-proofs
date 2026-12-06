import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30711_aux

def F : List (List ℕ) :=
  [[1,3,4],[6,8,10],[13,14,8],[13,16,19],[13,21,23],[16,5,24],
   [27,11,15],[4,16,7],[29,18,1],[24,30,22],[25,15,3],[31,22,24],
   [19,15,17],[8,12,5],[27,9,32],[1,21,28],[32,11,26],[20,15,13]]

def C : List (List ℕ) :=
  [[1,3,4],[6,8,10],[13,14,8],[35,16,19],[35,21,23],[16,5,24],
   [27,11,15],[4,16,7],[29,38,1],[24,30,22],[25,15,3],[31,22,24],
   [39,15,37],[8,12,5],[27,9,32],[1,21,28],[32,11,26],[20,15,35],
   [13,36,39],[19,15,17]]

def len (c : ℕ) := (C.getD c []).length
def lit (c p : ℕ) := (C.getD c []).getD p 0
def value (a : ℕ → Bool) (c p : ℕ) := a (lit c p / 2) != (lit c p % 2 == 1)
def nae (a : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p < len c, ∃ q < len c, value a c p ≠ value a c q

def f (u : ℕ) : ℕ :=
  2 * ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,6,8,9] : List ℕ).getD u 0
def image (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
def dest (c : ℕ) : ℕ := if c < 18 then c else if c = 18 then 3 else 12

lemma shape : ∀ c : Fin 20, len c.val = 3 ∧ ∀ p : Fin 3, lit c.val p.val / 2 < 20 := by
  decide +kernel

lemma occurrence : ∀ v : Fin 20, ∃ c : Fin 20, ∃ p : Fin 3, lit c.val p.val / 2 = v.val := by
  decide +kernel

lemma bounded : ∀ c < C.length, ∀ p < len c, lit c p / 2 < C.length := by
  intro c hc p hp
  have h := shape ⟨c,hc⟩
  exact h.2 ⟨p,by simpa only [h.1] using hp⟩

lemma covered : ∀ v < C.length, ∃ c < C.length, ∃ p < len c, lit c p / 2 = v := by
  intro v hv
  obtain ⟨c,p,h⟩ := occurrence ⟨v,hv⟩
  exact ⟨c.val,c.isLt,p.val,by simpa only [(shape c).1] using p.isLt,h⟩

lemma maps : ∀ c : Fin 20, dest c.val < F.length ∧
    (C.getD c.val []).map image = F.getD (dest c.val) [] := by
  decide +kernel

lemma onto : ∀ c < C.length, ∃ d < F.length, (C.getD c []).map image = F.getD d [] := by
  intro c hc
  exact ⟨dest c,(maps ⟨c,hc⟩).1,(maps ⟨c,hc⟩).2⟩

def models : List ℕ :=
  [136668,552064,609456,3550,134622,68854,552096,554632,863026,132574,
   136670,165342,76594,71408,609440,747826,543904,133598,338738,4062]

def model (c i : ℕ) : Bool := (models.getD c 0).testBit i

def sat (a : ℕ → Bool) (c : ℕ) : Bool :=
  (List.range (len c)).any fun p =>
    (List.range (len c)).any fun q => value a c p != value a c q

lemma sat_eq (a : ℕ → Bool) (c : ℕ) : sat a c = true ↔ nae a c := by
  simp [sat, nae, List.any_eq_true, bne_iff_ne]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma deletion : ∀ c d : Fin 20, c ≠ d → sat (model c.val) d.val = true := by
  decide +kernel

lemma minimal : ∀ c < C.length, ∃ a : ℕ → Bool, ∀ d < C.length, d ≠ c → nae a d := by
  intro c hc
  refine ⟨model c,?_⟩
  intro d hd hdc
  exact (sat_eq _ _).mp (deletion ⟨c,hc⟩ ⟨d,hd⟩ (fun e => hdc (congrArg Fin.val e).symm))

inductive Tree
  | leaf (c : ℕ) (b : Bool)
  | fork (i : ℕ) (no yes : Tree)

def load : ℕ → List ℕ → Tree × List ℕ
  | 0, xs => (.leaf 0 false, xs)
  | _ + 1, [] => (.leaf 0 false, [])
  | k + 1, i :: xs =>
    if i < 20 then
      let (l, ys) := load k xs
      let (r, zs) := load k ys
      (.fork i l r, zs)
    else
      (.leaf ((i - 20) / 2) ((i - 20) % 2 == 1), xs)

def check : Tree → List (ℕ × Bool) → Bool
  | .leaf c b, known =>
    decide (c < C.length) && (List.range (len c)).all (fun p =>
      known.any fun x => x.1 == lit c p / 2 && ((x.2 != (lit c p % 2 == 1)) == b))
  | .fork i l r, known => check l ((i,false)::known) && check r ((i,true)::known)

lemma check_sound (a : ℕ → Bool) (hmodel : ∀ c < C.length, nae a c)
    (t : Tree) (known : List (ℕ × Bool)) (h : check t known = true)
    (ha : ∀ x ∈ known, a x.1 = x.2) : False := by
  induction t generalizing known with
  | leaf c b =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨p,hp,q,hq,hn⟩ := hmodel c h.1
    have same (i : ℕ) (hi : i < len c) : value a c i = b := by
      have hh := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
      obtain ⟨x,hx,hxb⟩ := List.any_eq_true.mp hh
      have hxx : x.1 = lit c i / 2 ∧ (x.2 != (lit c i % 2 == 1)) = b := by
        simpa only [Bool.and_eq_true, beq_iff_eq] using hxb
      rw [value, ← hxx.1, ha x hx]
      exact hxx.2
    exact hn ((same p hp).trans (same q hq).symm)
  | fork i l r il ir =>
    simp only [check, Bool.and_eq_true] at h
    cases hi : a i
    · apply il _ h.1
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hi
      · exact ha x hx
    · apply ir _ h.2
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hi
      · exact ha x hx

def code : List ℕ :=
  [ 0,7,2,8,9,59,3,17,10,14,19,18,45,6,57,4,24,47,37,51,55,26,34,12,1,41,4,6,19,18,45,57,14,37,10,51,
    17,55,11,15,38,42,28,24,6,19,18,45,57,14,37,10,51,17,55,11,15,38,42,28,47,31,1,21,8,9,59,12,30,17,10,14,
    19,18,45,6,57,11,29,15,43,39,37,51,55,26,3,35,4,6,46,24,5,13,33,16,48,53,23,2,8,3,4,5,22,13,16,52,
    49,32,6,25,47,34,9,12,17,27,10,54,11,15,38,42,28,31,58,1,21,12,8,30,9,3,35,17,27,10,54,11,15,38,42,28,
    58,40,7,2,1,12,41,8,9,59,3,17,10,11,29,15,43,39,55,26,34,31,20,8,9,59,12,30,17,10,11,29,15,43,39,55,
    26,3,35,4,6,46,24,5,13,33,16,48,53,23,2,1,8,3,4,5,22,13,16,52,49,32,6,25,47,34,9,12,17,27,10,54,
    14,50,19,36,18,6,11,15,38,42,28,56,44,31,58,20,8,12,30,1,4,6,46,19,14,10,17,11,29,15,43,39,54,50,36,18,
    56,44,6,25,19,14,10,17,11,29,15,43,39,54,50,36,18,56,44,40,9,3,35,17,27,10,54,14,50,19,36,18,6,4,46,25,
    56,44,58 ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma certificate : check (load 22 code).1 [] = true := by
  decide +kernel

lemma unsat : ¬ ∃ a : ℕ → Bool, ∀ c < C.length, nae a c := by
  rintro ⟨a,ha⟩
  exact check_sound a ha _ [] certificate (by simp)


theorem witness :
    ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 20 := by
  intro Cl hCl
  subst Cl
  exact ⟨PEqualNP.Outside.L_lib_30711_aux.C, PEqualNP.Outside.L_lib_30711_aux.f,
    ⟨⟨PEqualNP.Outside.L_lib_30711_aux.bounded, PEqualNP.Outside.L_lib_30711_aux.covered⟩,
      PEqualNP.Outside.L_lib_30711_aux.unsat, PEqualNP.Outside.L_lib_30711_aux.minimal,
      PEqualNP.Outside.L_lib_30711_aux.onto⟩, by decide⟩

end PEqualNP.Outside.L_lib_30711_aux

theorem PEqualNP.Outside.L_lib_30711 :
    ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 4], [6, 8, 10], [13, 14, 8], [13, 16, 19], [13, 21, 23], [16, 5, 24], [27, 11, 15], [4, 16, 7], [29, 18, 1], [24, 30, 22], [25, 15, 3], [31, 22, 24], [19, 15, 17], [8, 12, 5], [27, 9, 32], [1, 21, 28], [32, 11, 26], [20, 15, 13]] →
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
  ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 20) := by
  intro h
  exact h _ rfl (PEqualNP.Outside.L_lib_30711_aux.witness _ rfl)
