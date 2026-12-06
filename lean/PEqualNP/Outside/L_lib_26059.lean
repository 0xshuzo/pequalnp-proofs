import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26059_aux

abbrev Formula := List (List ℕ)

def value (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)
def sat (A : ℕ → Bool) (C : List ℕ) : Prop :=
  ∃ p : ℕ, p < C.length ∧ ∃ q : ℕ, q < C.length ∧
    value A (C.getD p 0) ≠ value A (C.getD q 0)

def code (C : Formula) (i p : ℕ) : ℕ := (C.getD i []).getD p 0

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

lemma img_var (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

lemma par (a b : ℕ) : ((a % 2 + b % 2) % 2 == 1) = ((a % 2 == 1) != (b % 2 == 1)) := by
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with e | e <;> rcases hb with g | g <;> rw [e,g] <;> rfl

lemma img_flip (f : ℕ → ℕ) (l : ℕ) :
    (img f l % 2 == 1) = ((f (l / 2) % 2 == 1) != (l % 2 == 1)) := by
  have h : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold img; omega
  rw [h, par]

lemma mapped_at (f : ℕ → ℕ) {C D : List ℕ} (h : C.map (img f) = D)
    (p : ℕ) (hp : p < C.length) :
    img f (C.getD p 0) = D.getD p 0 := by
  have hs : p < (C.map (img f)).length := by simpa using hp
  subst D
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hs, List.getElem_map]

lemma sat_lift {A B : ℕ → Bool} {f : ℕ → ℕ} {C D : List ℕ}
    (h : C.map (img f) = D)
    (how : ∀ p < C.length, A (C.getD p 0 / 2) =
      (B (D.getD p 0 / 2) != (f (C.getD p 0 / 2) % 2 == 1)))
    (s : sat B D) : sat A C := by
  have hen : C.length = D.length := by rw [← h, List.length_map]
  have agree (p : ℕ) (hp : p < C.length) :
      value A (C.getD p 0) = value B (D.getD p 0) := by
    have hD := mapped_at f h p hp
    unfold value
    rw [how p hp, ← hD, img_flip]
    have assoc : ∀ a b c : Bool, ((a != b) != c) = (a != (b != c)) := by decide
    exact assoc _ _ _
  obtain ⟨p,hp,q,hq,hn⟩ := s
  have hp' : p < C.length := hen ▸ hp
  have hq' : q < C.length := hen ▸ hq
  exact ⟨p,hp',q,hq',by rw [agree _ hp', agree _ hq']; exact hn⟩

def ne3 (A : ℕ → Bool) (C : List ℕ) : Bool :=
  (value A (C.getD 0 0) != value A (C.getD 1 0)) ||
    (value A (C.getD 0 0) != value A (C.getD 2 0))

lemma ne3_sat {A : ℕ → Bool} {C : List ℕ} (hl : C.length = 3) (h : ne3 A C = true) :
    sat A C := by
  simp only [ne3, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with h | h
  · exact ⟨0,by simp [hl],1,by simp [hl],h⟩
  · exact ⟨0,by simp [hl],2,by simp [hl],h⟩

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

def target : List (List ℕ) := [
  [1, 3, 5],
  [6, 8, 11],
  [12, 11, 15],
  [16, 2, 18],
  [4, 12, 21],
  [3, 1, 22],
  [1, 17, 8],
  [1, 9, 19],
  [24, 12, 23],
  [23, 21, 13],
  [3, 27, 29],
  [21, 14, 7],
  [6, 29, 5],
  [1, 30, 33],
  [26, 25, 34],
  [25, 3, 14],
  [1, 36, 9],
  [34, 13, 32],
  [28, 18, 33],
  [27, 31, 38],
  [3, 26, 18],
  [39, 37, 25],
  [4, 31, 1],
  [37, 32, 2]
]

def occurrence (x : ℕ) : List ℕ := ([
  [0, 5, 6, 7, 13, 16, 22],
  [0, 3, 5, 10, 15, 20, 23],
  [0, 4, 12, 22],
  [1, 11, 12],
  [1, 6, 7, 16],
  [1, 2],
  [2, 4, 8, 9, 17],
  [2, 11, 15],
  [3, 6],
  [3, 7, 18, 20],
  [4, 9, 11],
  [5, 8, 9],
  [8, 14, 15, 21],
  [10, 14, 19, 20],
  [10, 12, 18],
  [13, 19, 22],
  [13, 17, 18, 23],
  [14, 17],
  [16, 21, 23],
  [19, 21]
]).getD x []

def splitModel (x z : ℕ) : ℕ := (([
  [0, 344432, 653628, 14608, 328306, 328306, 330354, 14608, 652684, 344432, 652684, 14592, 0, 344432, 653628, 14608, 169606, 377200, 170638, 14608, 169606, 361074, 170638, 14608, 169606, 185740, 170638, 14592, 169606, 377200, 170638, 14608, 329410, 329410, 346730, 219752, 328306, 328306, 330354, 219752, 329410, 329410, 346730, 14592, 329410, 329410, 346730, 219752, 169606, 362178, 170638, 252520, 169606, 361074, 170638, 252520, 169606, 185740, 170638, 14592, 169606, 362178, 170638, 252520, 13588, 13588, 13588, 13588, 13462, 13588, 13588, 13588, 13446, 13572, 13572, 13572, 13446, 13588, 13588, 13588, 13588, 13588, 13588, 13588, 13462, 13588, 13588, 13588, 13446, 13572, 13572, 13572, 13446, 13588, 13588, 13588, 13958, 329410, 14990, 219752, 13958, 328306, 14990, 219752, 13446, 13572, 13572, 13572, 13446, 329410, 14478, 219752, 13958, 394946, 14990, 0, 13958, 393842, 14990, 395890, 13446, 13572, 13572, 13572, 13446, 394946, 14478, 0],
  [0, 344432, 13317, 14337, 653628, 14608, 14337, 14337, 136709, 137729, 13317, 14337, 137729, 14608, 14337, 14337, 378364, 344432, 13445, 30857, 378364, 96760, 14477, 30857, 136837, 328560, 13445, 153737, 137869, 154104, 14477, 153737, 13829, 14849, 13317, 14337, 14849, 14608, 14337, 14337, 13829, 14849, 13317, 14337, 14849, 14608, 14337, 14337, 13957, 336752, 13445, 30857, 14989, 96760, 14477, 30857, 13957, 328560, 13445, 599744, 14989, 219848, 14477, 219848, 271637, 276753, 13317, 14337, 276753, 14608, 14337, 14337, 136709, 137729, 13317, 14337, 137729, 14608, 14337, 14337, 271637, 344432, 13445, 30857, 277909, 154104, 14477, 30857, 136837, 328560, 13445, 153737, 137869, 154104, 14477, 153737, 13829, 14849, 13317, 14337, 14849, 14608, 14337, 14337, 13829, 14849, 13317, 14337, 14849, 14608, 14337, 14337, 13957, 336752, 13445, 30857, 14989, 162296, 14477, 30857, 13957, 328560, 13445, 394945, 14989, 328560, 14477, 0],
  [0, 344432, 13714, 13584, 14475, 14986, 13714, 13584, 252521, 252521, 15491, 378128, 14475, 252521, 14475, 0],
  [0, 395875, 14467, 14467, 378132, 378164, 652692, 0],
  [0, 395875, 13573, 13573, 652684, 0, 13573, 13573, 329410, 328290, 0, 395875, 329410, 328290, 652684, 0],
  [0, 652700, 395843, 0],
  [0, 652732, 13714, 13714, 264707, 272435, 15491, 15491, 270610, 270642, 13714, 13714, 264707, 270642, 264707, 270642, 251532, 251324, 136834, 136834, 252429, 252461, 138882, 138882, 250172, 250172, 136834, 136834, 252429, 252461, 395779, 0],
  [0, 395843, 378172, 378236, 14339, 14339, 652604, 0],
  [0, 13317, 328306, 0],
  [0, 13317, 652684, 13317, 336242, 13317, 336242, 13317, 153739, 152717, 153738, 152717, 328050, 395379, 328050, 0],
  [0, 252525, 270610, 377148, 14467, 137922, 12690, 0],
  [0, 394947, 136898, 136898, 270610, 262659, 651580, 0],
  [0, 264707, 401778, 272387, 378364, 378509, 402898, 911677, 132802, 2562, 132802, 10243, 116220, 116364, 132802, 0],
  [0, 136709, 120460, 5637, 657090, 136709, 644748, 5637, 153739, 393586, 22667, 383293, 153739, 393586, 22667, 0],
  [0, 136709, 14475, 136845, 336242, 361748, 14475, 0],
  [0, 219753, 657090, 219753, 13588, 358717, 136838, 0],
  [0, 169606, 270706, 270706, 153229, 154250, 154217, 154314, 271637, 448829, 270705, 270706, 153229, 185996, 154217, 0],
  [0, 120460, 270706, 0],
  [0, 13589, 132802, 9493, 219850, 653629, 67266, 0],
  [0, 391485, 132802, 0]
]).getD x []).getD z 0

def deletionModel (c : ℕ) : ℕ := [14479, 395875, 395843, 13317, 13714, 394947, 13573, 395891, 136898, 138946, 30859, 14467, 14475, 169606, 120460, 14339, 13589, 251532, 153229, 391485, 13829, 132802, 13588, 219850].getD c 0


def rank (x c : ℕ) := (occurrence x).idxOf c

def version (x z c v : ℕ) : Bool :=
  if v = x then z.testBit (rank x c) else (splitModel x z).testBit v

def varied (x z : ℕ) : Bool :=
  (List.range (occurrence x).length).any (fun i => z.testBit i) &&
    (List.range (occurrence x).length).any (fun i => !z.testBit i)

def allowed (x z : ℕ) : Bool :=
  ((x == 0) && ((z == 12) || (z == 115))) ||
    ((x == 4) && ((z == 5) || (z == 10)))

def ticket (x z : ℕ) : ℕ :=
  if x = 0 ∧ z.testBit 0 = true then 20
  else if x = 4 ∧ z.testBit 0 = true then 20 + 1
  else x

def unTicket (i : ℕ) : ℕ := if i = 20 then 0 else if i = 20 + 1 then 4 else i

lemma ticket_lt (x z : ℕ) (hx : x < 20) : ticket x z < 20 + 2 := by
  unfold ticket
  split <;> try omega
  split <;> omega

lemma unticket (x z : ℕ) (hx : x < 20) : unTicket (ticket x z) = x := by
  unfold ticket unTicket
  split
  · rename_i h
    simpa using h.1.symm
  · split
    · rename_i h
      simpa using h.1.symm
    · rw [ite_eq_right (by omega : x ≠ 20), ite_eq_right (by omega : x ≠ 20 + 1)]

lemma ticket_mask (x z w : ℕ) (az : allowed x z = true) (aw : allowed x w = true)
    (he : ticket x z = ticket x w) : z = w := by
  simp only [allowed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at az aw
  rcases az with ⟨hx,rfl | rfl⟩ | ⟨hx,rfl | rfl⟩ <;>
    rcases aw with ⟨hy,rfl | rfl⟩ | ⟨hy,rfl | rfl⟩ <;> subst x <;>
    first | rfl | omega | exact False.elim (by revert he; decide)


def checked (x : ℕ) : Prop :=
  ∀ z : Fin (2^(occurrence x).length), varied x z.val = true → allowed x z.val = false →
    (List.range 24).all (fun c => ne3 (version x z.val c) (target.getD c [])) = true

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
lemma splitChecked (x : Fin 20) : checked x.val := by
  fin_cases x <;> unfold checked <;> decide +kernel

lemma target_len : ∀ i : Fin 24, (target.getD i.val []).length = 3 := by decide

lemma cube : ∀ (i : Fin 24) (p : Fin 3), code target i.val p.val / 2 < 20 := by decide

lemma distinctVars : ∀ (i : Fin 24) (p q : Fin 3),
    code target i.val p.val / 2 = code target i.val q.val / 2 → p = q := by decide

set_option maxRecDepth 10000 in
lemma rank_cert : ∀ (i : Fin 24) (p : Fin 3),
    let x := code target i.val p.val / 2
    rank x i.val < (occurrence x).length ∧ (occurrence x).getD (rank x i.val) 24 = i.val :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
lemma deletion : ∀ c d : Fin 24, d ≠ c →
    ne3 (deletionModel c.val).testBit (target.getD d.val []) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem impossible
    (C : Formula) (f : ℕ → ℕ)
    (used : ∀ v < C.length, ∃ i < C.length, ∃ p < (C.getD i []).length, code C i p / 2 = v)
    (onto : ∀ i < C.length, ∃ j < target.length, (C.getD i []).map (img f) = target.getD j [])
    (small : C.length ≤ 24)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ i < C.length, sat A (C.getD i [])) : False := by
  classical
  let d (i : Fin C.length) : Fin 24 :=
    ⟨(onto i.val i.isLt).choose, (onto i.val i.isLt).choose_spec.1⟩
  have maps (i : Fin C.length) : (C.getD i.val []).map (img f) = target.getD (d i).val [] :=
    (onto i.val i.isLt).choose_spec.2
  have hsurj : Function.Surjective d := by
    intro k
    by_contra hmissing
    apply bad
    let A (v : ℕ) := ((deletionModel k.val).testBit (f v / 2) != (f v % 2 == 1))
    refine ⟨A, ?_⟩
    intro i hi
    let j : Fin C.length := ⟨i,hi⟩
    have hj : d j ≠ k := fun eq => hmissing ⟨j,eq⟩
    apply sat_lift (maps j) _ (ne3_sat (target_len (d j)) (deletion k (d j) hj))
    intro p hp
    rw [← mapped_at f (maps j) p hp, img_var]
  have eqN : C.length = 24 := Nat.le_antisymm small (by
    simpa using Fintype.card_le_of_surjective d hsurj)
  have hdinj : Function.Injective d :=
    ((Fintype.bijective_iff_surjective_and_card d).2 ⟨hsurj, by simpa using eqN⟩).1
  have len (i : Fin C.length) : (C.getD i.val []).length = 3 := by
    rw [← target_len (d i), ← maps i, List.length_map]
  have varEq (i : Fin C.length) (p : Fin 3) :
      code target (d i).val p.val / 2 = f (code C i.val p.val / 2) / 2 := by
    have h := mapped_at f (maps i) p.val (by rw [len i]; exact p.isLt)
    change img f (code C i.val p.val) = code target (d i).val p.val at h
    rw [← h, img_var]
  have occurs (v : Fin C.length) :
      ∃ (i : Fin C.length) (p : Fin 3), code C i.val p.val / 2 = v.val := by
    obtain ⟨i,hi,p,hp,h⟩ := used v.val v.isLt
    let j : Fin C.length := ⟨i,hi⟩
    change p < (C.getD j.val []).length at hp
    rw [len j] at hp
    exact ⟨j, ⟨p, hp⟩, h⟩
  let g (v : Fin C.length) : Fin 20 := ⟨f v.val / 2, by
    obtain ⟨i,p,hp⟩ := occurs v
    rw [← hp, ← varEq i p]
    exact cube (d i) p⟩
  let mark (u : Fin C.length) (j : ℕ) : Bool := if ∃ (i : Fin C.length) (p : Fin 3),
    (d i).val = j ∧ code C i.val p.val / 2 = u.val then true else false
  have mark_eq (u : Fin C.length) (i : Fin C.length) (p : Fin 3)
      (hx : code target (d i).val p.val / 2 = (g u).val) :
      mark u (d i).val = (code C i.val p.val / 2 == u.val) := by
    by_cases e : code C i.val p.val / 2 = u.val
    · have hh : ∃ (j : Fin C.length) (q : Fin 3),
          (d j).val = (d i).val ∧ code C j.val q.val / 2 = u.val := ⟨i,p,rfl,e⟩
      simp only [mark, ite_eq_left hh, e, beq_self_eq_true]
    · have hh : ¬ ∃ (j : Fin C.length) (q : Fin 3),
          (d j).val = (d i).val ∧ code C j.val q.val / 2 = u.val := by
        rintro ⟨j,q,hij,hq⟩
        have ej : j = i := hdinj (Fin.ext hij)
        subst j
        have ee : q = p := distinctVars (d i) q p (by rw [varEq, hq, hx])
        exact e (ee ▸ hq)
      rw [show mark u (d i).val = false from ite_eq_right hh]
      symm
      exact Bool.eq_false_iff.mpr (fun h => e (beq_iff_eq.mp h))
  let bits (u : Fin C.length) (i : ℕ) := mark u ((occurrence (g u).val).getD i 24)
  let z (u : Fin C.length) := pack (occurrence (g u).val).length (bits u)
  have rank_of (u i : Fin C.length) (p : Fin 3)
      (hx : code target (d i).val p.val / 2 = (g u).val) :
      rank (g u).val (d i).val < (occurrence (g u).val).length ∧
        (z u).testBit (rank (g u).val (d i).val) = (code C i.val p.val / 2 == u.val) := by
    have hr := rank_cert (d i) p
    dsimp only at hr
    rw [hx] at hr
    refine ⟨hr.1,?_⟩
    change (pack (occurrence (g u).val).length (bits u)).testBit (rank (g u).val (d i).val) = _
    rw [pack_bit _ _ _ hr.1]
    unfold bits
    rw [hr.2, mark_eq u i p hx]
  have x_of (u i : Fin C.length) (p : Fin 3) (h : code C i.val p.val / 2 = u.val) :
      code target (d i).val p.val / 2 = (g u).val := by rw [varEq, h]
  have exc (u v : Fin C.length) (same : g u = g v) (diff : u ≠ v) :
      allowed (g u).val (z u) = true := by
    by_contra hnot
    have af : allowed (g u).val (z u) = false := Bool.eq_false_iff.mpr hnot
    obtain ⟨iu,pu,hpu⟩ := occurs u
    obtain ⟨iv,pv,hpv⟩ := occurs v
    have xu := x_of u iu pu hpu
    have xv := (x_of v iv pv hpv).trans (congrArg Fin.val same.symm)
    obtain ⟨bu,eu⟩ := rank_of u iu pu xu
    obtain ⟨bv,ev⟩ := rank_of u iv pv xv
    rw [hpu, beq_self_eq_true] at eu
    have ev' : (z u).testBit (rank (g u).val (d iv).val) = false := by
      rw [ev, hpv]
      exact Bool.eq_false_iff.mpr (fun h => diff (Fin.ext (beq_iff_eq.mp h).symm))
    have valid : varied (g u).val (z u) = true := by
      rw [varied, Bool.and_eq_true]
      exact ⟨List.any_eq_true.mpr ⟨_, List.mem_range.mpr bu, eu⟩,
        List.any_eq_true.mpr ⟨_, List.mem_range.mpr bv, by simp [ev']⟩⟩
    have H := splitChecked (g u) ⟨z u,pack_lt _ _⟩ valid af
    apply bad
    let A (r : ℕ) := (if f r / 2 = (g u).val then r == u.val
      else (splitModel (g u).val (z u)).testBit (f r / 2)) != (f r % 2 == 1)
    refine ⟨A,?_⟩
    intro i hi
    let j : Fin C.length := ⟨i,hi⟩
    have S := List.all_eq_true.mp H (d j).val (List.mem_range.mpr (d j).isLt)
    apply sat_lift (maps j) _ (ne3_sat (target_len (d j)) S)
    intro p hp
    let k : Fin 3 := ⟨p, by simpa only [len j] using hp⟩
    change A (code C j.val k.val / 2) =
      (version (g u).val (z u) (d j).val (code target (d j).val k.val / 2) !=
        (f (code C j.val k.val / 2) % 2 == 1))
    unfold A
    congr 1
    by_cases hx : code target (d j).val k.val / 2 = (g u).val
    · have e : f (code C j.val k.val / 2) / 2 = (g u).val := (varEq j k).symm.trans hx
      rw [ite_eq_left e, version, ite_eq_left hx, (rank_of u j k hx).2]
    · rw [version, ite_eq_right hx, varEq j k, ite_eq_right (fun h => hx ((varEq j k).trans h))]
  let embed (u : Fin C.length) : Fin (20+2) :=
    ⟨ticket (g u).val (z u), ticket_lt _ _ (g u).isLt⟩
  have inj : Function.Injective embed := by
    intro u v h
    by_contra diff
    have e : ticket (g u).val (z u) = ticket (g v).val (z v) := congrArg Fin.val h
    have same : g u = g v := by
      apply Fin.ext
      simpa only [unticket _ _ (g u).isLt, unticket _ _ (g v).isLt] using congrArg unTicket e
    have hx : (g u).val = (g v).val := congrArg Fin.val same
    have zv : z u = z v := ticket_mask _ _ _ (exc u v same diff)
      (hx ▸ (exc v u same.symm (Ne.symm diff))) (hx ▸ e)
    obtain ⟨i,p,hp⟩ := occurs u
    have xu := x_of u i p hp
    have xv := xu.trans hx
    have eu := (rank_of u i p xu).2
    have ev := (rank_of v i p xv).2
    rw [hp, beq_self_eq_true, zv, hx] at eu
    rw [hp, eu] at ev
    exact diff (Fin.ext (beq_iff_eq.mp ev.symm))
  have cardinal := Fintype.card_le_of_injective embed inj
  simp [eqN] at cardinal

end PEqualNP.Outside.L_lib_26059_aux

theorem PEqualNP.Outside.L_lib_26059 :
    ∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]] →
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
  ¬ ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 24 := by
  intro Cl he
  subst Cl
  dsimp only
  rintro ⟨F,f,⟨hSq,hBad,_,hOnto⟩,hBound⟩
  exact L_lib_26059_aux.impossible F f hSq.2 hOnto hBound hBad
