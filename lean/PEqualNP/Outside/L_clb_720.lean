import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_720_aux

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem W_append (a b : List Gate) (x : List Bool) : W (a ++ b) x = W b (W a x) := by
  unfold W; rw [List.foldl_append]

theorem W_prefix (gs : List Gate) (x : List Bool) : ∃ t, W gs x = x ++ t := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [W]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ t, ?_⟩
    show W gs (x ++ [_]) = _
    rw [ht, List.append_assoc]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [W]
  | cons g gs ih =>
    show (W gs (x ++ [_])).length = _
    rw [ih]; simp; omega

theorem getD_pre (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (W gs x).getD i false = x.getD i false := by
  obtain ⟨t, ht⟩ := W_prefix gs x
  rw [ht, List.getD_append _ _ _ _ hi]

theorem gen (A B : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ g :: B) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i =>
        if i < x.length + A.length then (W (A ++ g :: B) x).getD i false else false) := by
  have hl : (W A x).length = x.length + A.length := W_length A x
  have e1 : W (A ++ g :: B) x = W (g :: B) (W A x) := W_append _ _ _
  have e2 : W (g :: B) (W A x) =
      W B (W A x ++ [g.op.eval (g.inputs.map fun i => (W A x).getD i false)]) := rfl
  rw [e1, e2]
  obtain ⟨t, ht⟩ := W_prefix B (W A x ++ [g.op.eval (g.inputs.map fun i => (W A x).getD i false)])
  rw [ht]
  have hidx : ((W A x ++ [g.op.eval (g.inputs.map fun i => (W A x).getD i false)]) ++ t).getD
      (x.length + A.length) false = g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
    rw [List.getD_append _ _ _ _ (by simp [hl]), List.getD_append_right _ _ _ _ (by omega)]
    simp [hl]
  rw [hidx]
  congr 1
  apply List.map_congr_left
  intro i _
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simp [hl]; omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_eq_default _ _ (by omega)]

theorem local_eq (gs : List Gate) (x : List Bool) (k : ℕ) (hk : k < gs.length) :
    (W gs x).getD (x.length + k) false =
      (gs[k]).op.eval ((gs[k]).inputs.map fun i =>
        if i < x.length + k then (W gs x).getD i false else false) := by
  have hd : gs.drop k = gs[k] :: gs.drop (k+1) := List.drop_eq_getElem_cons hk
  have e : gs.take k ++ gs[k] :: gs.drop (k+1) = gs := by rw [← hd, List.take_append_drop]
  have h := gen (gs.take k) (gs.drop (k+1)) gs[k] x
  rw [e] at h
  have hl : (gs.take k).length = k := by simp; omega
  rw [hl] at h
  exact h

end PEqualNP.Outside.L_clb_720_aux

namespace PEqualNP.Outside.L_clb_720_aux

open PEqualNP.CircuitLowerBounds

section Build
variable (N m : ℕ)

def kPA (t j : ℕ) : ℕ := 2 + 2 * (j + t * (m + 1))
def qbase : ℕ := 2 + 2 * (N * (m + 1))
def kQA (r j : ℕ) : ℕ := qbase N m + 2 * (j + r * m)
def ebase : ℕ := qbase N m + 2 * (N * m)
def kE (i p : ℕ) : ℕ := ebase N m + (p + i * (2 * m + 1))
def dbase : ℕ := ebase N m + N * (2 * m + 1)

def pw (t j : ℕ) : ℕ := if j = 0 then N + 1 else if t = 0 then N else N + (kPA m (t - 1) (j - 1) + 1)
def qw (t j : ℕ) : ℕ :=
  if j = 0 then N + 1 else if N ≤ t then N else N + (kQA N m (N - 1 - t) (j - 1) + 1)
def ew (i : ℕ) : ℕ := N + kE N m i (2 * m)
def posW (i : ℕ) : ℕ := if i < N then i else N + (dbase N m + 2 * (i - N))
def negW (i : ℕ) : ℕ := if i < N then ew N m i else N + (dbase N m + 2 * (i - N) + 1)
def pm (j i : ℕ) : ℕ := if i < N + j then posW N m i else N
def nm (j i : ℕ) : ℕ := if i < N + j then negW N m i else N + 1

def dualP (j : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => ⟨.and, (g.inputs.take 2).map (pm N m j)⟩
  | .or => ⟨.or, (g.inputs.take 2).map (pm N m j)⟩
  | _ => ⟨.or, [nm N m j (g.inputs.headD (N + j))]⟩

def dualN (j : ℕ) (g : Gate) : Gate :=
  match g.op with
  | .and => ⟨.or, (g.inputs.take 2).map (nm N m j)⟩
  | .or => ⟨.and, (g.inputs.take 2).map (nm N m j)⟩
  | _ => ⟨.or, [pm N m j (g.inputs.headD (N + j))]⟩

def Pg (k : ℕ) : Gate :=
  if (k - 2) % 2 = 0 then
    ⟨.and, [(k - 2) / 2 / (m + 1), pw N m ((k - 2) / 2 / (m + 1)) ((k - 2) / 2 % (m + 1))]⟩
  else ⟨.or, [pw N m ((k - 2) / 2 / (m + 1)) ((k - 2) / 2 % (m + 1) + 1), N + k - 1]⟩

def Qg (k : ℕ) : Gate :=
  if (k - qbase N m) % 2 = 0 then
    ⟨.and, [N - 1 - (k - qbase N m) / 2 / m,
      qw N m (N - (k - qbase N m) / 2 / m) ((k - qbase N m) / 2 % m)]⟩
  else ⟨.or, [qw N m (N - (k - qbase N m) / 2 / m) ((k - qbase N m) / 2 % m + 1), N + k - 1]⟩

def Eg (k : ℕ) : Gate :=
  if (k - ebase N m) % (2 * m + 1) = 0 then
    ⟨.and, [pw N m ((k - ebase N m) / (2 * m + 1)) 0, qw N m ((k - ebase N m) / (2 * m + 1) + 1) m]⟩
  else if (k - ebase N m) % (2 * m + 1) % 2 = 1 then
    ⟨.and, [pw N m ((k - ebase N m) / (2 * m + 1)) (((k - ebase N m) % (2 * m + 1) + 1) / 2),
      qw N m ((k - ebase N m) / (2 * m + 1) + 1) (m - ((k - ebase N m) % (2 * m + 1) + 1) / 2)]⟩
  else ⟨.or, [N + k - 2, N + k - 1]⟩

def G (cg : List Gate) (o k : ℕ) : Gate :=
  if k = 0 then ⟨.or, []⟩
  else if k = 1 then ⟨.and, []⟩
  else if k < qbase N m then Pg N m k
  else if k < ebase N m then Qg N m k
  else if k < dbase N m then Eg N m k
  else if k < dbase N m + 2 * cg.length then
    (if (k - dbase N m) % 2 = 0 then dualP N m ((k - dbase N m) / 2) (cg.getD ((k - dbase N m) / 2) ⟨.and, []⟩)
     else dualN N m ((k - dbase N m) / 2) (cg.getD ((k - dbase N m) / 2) ⟨.and, []⟩))
  else if k = dbase N m + 2 * cg.length then ⟨.and, [pw N m N m, pm N m cg.length o]⟩
  else ⟨.or, [pw N m N (m + 1), N + k - 1]⟩

def gL (cg : List Gate) (o : ℕ) : List Gate :=
  List.ofFn (fun k : Fin (dbase N m + 2 * cg.length + 2) => G N m cg o k.val)

def Wd (cg : List Gate) (o : ℕ) (x : Fin N → Bool) (i : ℕ) : Bool :=
  (W (gL N m cg o) (List.ofFn x)).getD i false

end Build

theorem divmod (j t d : ℕ) (hj : j < d) : (j + t * d) / d = t ∧ (j + t * d) % d = j := by
  have hd : 0 < d := by omega
  constructor
  · rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem lt_mul (j t d N : ℕ) (hj : j < d) (ht : t < N) : j + t * d < N * d := by
  have h1 : (t + 1) * d ≤ N * d := Nat.mul_le_mul_right d ht
  rw [Nat.succ_mul] at h1
  omega

theorem dbase_eq (N m : ℕ) : dbase N m = 2 + 6 * (N * m) + 3 * N := by
  unfold dbase ebase qbase; ring

theorem bases (N m : ℕ) : 2 ≤ qbase N m ∧ qbase N m ≤ ebase N m ∧ ebase N m ≤ dbase N m := by
  unfold dbase ebase qbase; omega

theorem G_Pg (N m : ℕ) (cg : List Gate) (o k : ℕ) (h1 : 2 ≤ k) (h2 : k < qbase N m) :
    G N m cg o k = Pg N m k := by
  unfold G; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem G_Qg (N m : ℕ) (cg : List Gate) (o k : ℕ) (h1 : qbase N m ≤ k) (h2 : k < ebase N m) :
    G N m cg o k = Qg N m k := by
  have := bases N m
  unfold G; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

theorem G_Eg (N m : ℕ) (cg : List Gate) (o k : ℕ) (h1 : ebase N m ≤ k) (h2 : k < dbase N m) :
    G N m cg o k = Eg N m k := by
  have := bases N m
  unfold G; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

theorem Pg_A (N m t j : ℕ) (hj : j < m + 1) :
    Pg N m (kPA m t j) = ⟨.and, [t, pw N m t j]⟩ := by
  have e : (kPA m t j - 2) / 2 = j + t * (m + 1) := by unfold kPA; omega
  have e2 : (kPA m t j - 2) % 2 = 0 := by unfold kPA; omega
  obtain ⟨d1, d2⟩ := divmod j t (m + 1) hj
  unfold Pg; rw [if_pos e2, e, d1, d2]

theorem Pg_O (N m t j : ℕ) (hj : j < m + 1) :
    Pg N m (kPA m t j + 1) = ⟨.or, [pw N m t (j + 1), N + kPA m t j]⟩ := by
  have e : (kPA m t j + 1 - 2) / 2 = j + t * (m + 1) := by unfold kPA; omega
  have e2 : ¬ (kPA m t j + 1 - 2) % 2 = 0 := by unfold kPA; omega
  have e3 : N + (kPA m t j + 1) - 1 = N + kPA m t j := by omega
  obtain ⟨d1, d2⟩ := divmod j t (m + 1) hj
  unfold Pg; rw [if_neg e2, e, d1, d2, e3]

theorem Qg_A (N m r j : ℕ) (hj : j < m) :
    Qg N m (kQA N m r j) = ⟨.and, [N - 1 - r, qw N m (N - r) j]⟩ := by
  have e : (kQA N m r j - qbase N m) / 2 = j + r * m := by unfold kQA; omega
  have e2 : (kQA N m r j - qbase N m) % 2 = 0 := by unfold kQA; omega
  obtain ⟨d1, d2⟩ := divmod j r m hj
  unfold Qg; rw [if_pos e2, e, d1, d2]

theorem Qg_O (N m r j : ℕ) (hj : j < m) :
    Qg N m (kQA N m r j + 1) = ⟨.or, [qw N m (N - r) (j + 1), N + kQA N m r j]⟩ := by
  have e : (kQA N m r j + 1 - qbase N m) / 2 = j + r * m := by unfold kQA; omega
  have e2 : ¬ (kQA N m r j + 1 - qbase N m) % 2 = 0 := by unfold kQA; omega
  have e3 : N + (kQA N m r j + 1) - 1 = N + kQA N m r j := by omega
  obtain ⟨d1, d2⟩ := divmod j r m hj
  unfold Qg; rw [if_neg e2, e, d1, d2, e3]

theorem Eg_0 (N m i : ℕ) :
    Eg N m (kE N m i 0) = ⟨.and, [pw N m i 0, qw N m (i + 1) m]⟩ := by
  have e : kE N m i 0 - ebase N m = 0 + i * (2 * m + 1) := by unfold kE; omega
  obtain ⟨d1, d2⟩ := divmod 0 i (2 * m + 1) (by omega)
  unfold Eg; rw [e, d2, if_pos rfl, d1]

theorem Eg_odd (N m i a : ℕ) (ha : a < m) :
    Eg N m (kE N m i (2 * a + 1)) = ⟨.and, [pw N m i (a + 1), qw N m (i + 1) (m - (a + 1))]⟩ := by
  have e : kE N m i (2 * a + 1) - ebase N m = (2 * a + 1) + i * (2 * m + 1) := by unfold kE; omega
  obtain ⟨d1, d2⟩ := divmod (2 * a + 1) i (2 * m + 1) (by omega)
  have e3 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
  unfold Eg; rw [e, d2, if_neg (by omega), if_pos (by omega), d1, e3]

theorem Eg_even (N m i a : ℕ) (ha : a < m) :
    Eg N m (kE N m i (2 * a + 2)) = ⟨.or, [N + kE N m i (2 * a), N + kE N m i (2 * a + 1)]⟩ := by
  have e : kE N m i (2 * a + 2) - ebase N m = (2 * a + 2) + i * (2 * m + 1) := by unfold kE; omega
  obtain ⟨d1, d2⟩ := divmod (2 * a + 2) i (2 * m + 1) (by omega)
  have e3 : N + kE N m i (2 * a + 2) - 2 = N + kE N m i (2 * a) := by unfold kE; omega
  have e4 : N + kE N m i (2 * a + 2) - 1 = N + kE N m i (2 * a + 1) := by unfold kE; omega
  unfold Eg; rw [e, d2, if_neg (by omega), if_neg (by omega), e3, e4]

end PEqualNP.Outside.L_clb_720_aux

namespace PEqualNP.Outside.L_clb_720_aux

open PEqualNP.CircuitLowerBounds

section Sem
variable (N m : ℕ) (cg : List Gate) (o : ℕ) (x : Fin N → Bool)

theorem dl (k : ℕ) (hk : k < dbase N m + 2 * cg.length + 2)
    (hin : ∀ i ∈ (G N m cg o k).inputs, i < N + k) :
    Wd N m cg o x (N + k) = (G N m cg o k).op.eval ((G N m cg o k).inputs.map (Wd N m cg o x)) := by
  have h := local_eq (gL N m cg o) (List.ofFn x) k (by simp [gL]; omega)
  simp only [List.length_ofFn] at h
  unfold Wd; rw [h]
  simp only [gL, List.getElem_ofFn]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [if_pos (hin i hi)]

theorem dl_and2 (k a b : ℕ) (hk : k < dbase N m + 2 * cg.length + 2)
    (hG : G N m cg o k = ⟨.and, [a, b]⟩) (ha : a < N + k) (hb : b < N + k) :
    Wd N m cg o x (N + k) = (Wd N m cg o x a && Wd N m cg o x b) := by
  rw [dl N m cg o x k hk (by rw [hG]; simp; omega), hG]
  simp [GateOp.eval]

theorem dl_or2 (k a b : ℕ) (hk : k < dbase N m + 2 * cg.length + 2)
    (hG : G N m cg o k = ⟨.or, [a, b]⟩) (ha : a < N + k) (hb : b < N + k) :
    Wd N m cg o x (N + k) = (Wd N m cg o x a || Wd N m cg o x b) := by
  rw [dl N m cg o x k hk (by rw [hG]; simp; omega), hG]
  simp [GateOp.eval]

theorem Wd_F : Wd N m cg o x N = false := by
  have h := dl N m cg o x 0 (by omega) (by simp [G])
  simp only [Nat.add_zero] at h
  rw [h]; simp [G, GateOp.eval]

theorem Wd_T : Wd N m cg o x (N + 1) = true := by
  have h := dl N m cg o x 1 (by omega) (by simp [G])
  rw [h]; simp [G, GateOp.eval]

theorem Wd_in (i : ℕ) (hi : i < N) : Wd N m cg o x i = x ⟨i, hi⟩ := by
  unfold Wd
  rw [getD_pre _ _ _ (by simp; exact hi)]
  simp [List.getD_eq_getElem?_getD, hi]

def pre (t : ℕ) : ℕ := ((List.ofFn x).take t).count true
def suf (t : ℕ) : ℕ := ((List.ofFn x).drop t).count true

theorem pre_succ (t : ℕ) (ht : t < N) :
    pre N x (t + 1) = pre N x t + (if x ⟨t, ht⟩ then 1 else 0) := by
  unfold pre
  rw [List.take_succ]
  simp [List.count_append, ht]
  cases x ⟨t, ht⟩ <;> simp

theorem suf_succ (t : ℕ) (ht : t < N) :
    suf N x t = (if x ⟨t, ht⟩ then 1 else 0) + suf N x (t + 1) := by
  unfold suf
  rw [List.drop_eq_getElem_cons (by simp; exact ht)]
  simp [List.count_cons]
  cases x ⟨t, ht⟩ <;> simp <;> omega

theorem suf_N : suf N x N = 0 := by
  unfold suf; rw [List.drop_eq_nil_of_le (by simp)]; rfl

theorem pre_suf (t : ℕ) : pre N x t + suf N x t = pre N x N := by
  unfold pre suf
  rw [← List.count_append, List.take_append_drop, List.take_of_length_le (by simp)]

theorem card_pre : (Finset.univ.filter (fun i => x i = true)).card = pre N x N := by
  unfold pre; rw [List.take_of_length_le (by simp)]; simp

end Sem

end PEqualNP.Outside.L_clb_720_aux

namespace PEqualNP.Outside.L_clb_720_aux

open PEqualNP.CircuitLowerBounds

theorem pw_lt (N m t j j' : ℕ) (hj : j ≤ m + 1) : pw N m t j < N + kPA m t j' := by
  unfold pw
  split_ifs with h0 h1
  · unfold kPA; omega
  · unfold kPA; omega
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have e : (t' + 1) * (m + 1) = t' * (m + 1) + (m + 1) := by ring
    unfold kPA; simp only [Nat.add_sub_cancel]; rw [e]; omega

theorem pw_lt_q (N m t j : ℕ) (ht : t ≤ N) (hj : j ≤ m + 1) : pw N m t j < N + qbase N m := by
  unfold pw
  split_ifs with h0 h1
  · unfold qbase; omega
  · unfold qbase; omega
  · have := lt_mul (j - 1) (t - 1) (m + 1) N (by omega) (by omega)
    unfold kPA qbase; omega

theorem kQA_lt (N m r d j j' : ℕ) (hr : r + 1 ≤ d) (hj : j < m) (hj' : j' ≤ j) :
    kQA N m r j' + 1 < kQA N m d j := by
  have h1 : (r + 1) * m ≤ d * m := Nat.mul_le_mul_right m hr
  have e : (r + 1) * m = r * m + m := by ring
  unfold kQA; omega

theorem qw_lt (N m d j j'' : ℕ) (hj : j < m) (hj'' : j'' ≤ j + 1) :
    qw N m (N - d) j'' < N + kQA N m d j := by
  unfold qw
  split_ifs with h0 h1
  · unfold kQA qbase; omega
  · unfold kQA qbase; omega
  · have := kQA_lt N m (N - 1 - (N - d)) d j (j'' - 1) (by omega) hj (by omega)
    omega

theorem qw_lt_e (N m t j : ℕ) (hj : j ≤ m) : qw N m t j < N + ebase N m := by
  unfold qw
  split_ifs with h0 h1
  · unfold ebase qbase; omega
  · unfold ebase qbase; omega
  · have := lt_mul (j - 1) (N - 1 - t) m N (by omega) (by omega)
    unfold kQA ebase; omega

theorem kE_lt (N m i p : ℕ) (hi : i < N) (hp : p ≤ 2 * m) : kE N m i p < dbase N m := by
  have := lt_mul p i (2 * m + 1) N (by omega) hi
  unfold kE dbase; omega

theorem pm_lt (N m j i : ℕ) : pm N m j i < N + (dbase N m + 2 * j) := by
  have := bases N m
  unfold pm posW
  split_ifs <;> omega

theorem nm_lt (N m j i : ℕ) : nm N m j i < N + (dbase N m + 2 * j) := by
  have := bases N m
  unfold nm negW ew
  split_ifs with h1 h2
  · have := kE_lt N m i (2 * m) h2 (le_refl _); omega
  · omega
  · omega

section Sem2
variable (N m : ℕ) (cg : List Gate) (o : ℕ) (x : Fin N → Bool)

theorem P_val : ∀ t, t ≤ N → ∀ j, j ≤ m + 1 → Wd N m cg o x (pw N m t j) = decide (j ≤ pre N x t) := by
  intro t
  induction t with
  | zero =>
    intro _ j _
    by_cases hj : j = 0
    · subst hj; simp [pw, Wd_T]
    · have : pw N m 0 j = N := by unfold pw; simp [hj]
      rw [this, Wd_F]; simp [pre]; omega
  | succ t ih =>
    intro ht j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [pw, Wd_T]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hpw : pw N m (t + 1) (j' + 1) = N + (kPA m t j' + 1) := by unfold pw; simp
    have hb := bases N m
    have hlt := lt_mul j' t (m + 1) N (by omega) (by omega)
    have hkq : kPA m t j' + 1 < qbase N m := by unfold kPA qbase; omega
    have h2 : 2 ≤ kPA m t j' := by unfold kPA; omega
    rw [hpw, dl_or2 N m cg o x _ (pw N m t (j' + 1)) (N + kPA m t j') (by omega)
      (by rw [G_Pg _ _ _ _ _ (by omega) hkq, Pg_O _ _ _ _ (by omega)])
      (by have := pw_lt N m t (j' + 1) j' (by omega); omega) (by omega)]
    rw [dl_and2 N m cg o x _ t (pw N m t j') (by omega)
      (by rw [G_Pg _ _ _ _ _ (by omega) (by omega), Pg_A _ _ _ _ (by omega)])
      (by omega) (pw_lt N m t j' j' (by omega))]
    rw [ih (by omega) (j' + 1) (by omega), ih (by omega) j' (by omega), Wd_in N m cg o x t (by omega),
      pre_succ N x t (by omega)]
    rw [Bool.eq_iff_iff]
    cases x ⟨t, by omega⟩ <;> simp <;> omega

theorem Q_val : ∀ d t, t + d = N → ∀ j, j ≤ m → Wd N m cg o x (qw N m t j) = decide (j ≤ suf N x t) := by
  intro d
  induction d with
  | zero =>
    intro t ht j _
    by_cases hj : j = 0
    · subst hj; simp [qw, Wd_T]
    · have : qw N m t j = N := by unfold qw; rw [if_neg hj, if_pos (by omega)]
      rw [this, Wd_F, show t = N by omega, suf_N]; simp; omega
  | succ d ih =>
    intro t ht j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [qw, Wd_T]
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hqw : qw N m t (j' + 1) = N + (kQA N m d j' + 1) := by
      unfold qw; rw [if_neg (by omega), if_neg (by omega), show N - 1 - t = d by omega]; simp
    have hb := bases N m
    have hlt := lt_mul j' d m N (by omega) (by omega)
    have hke : kQA N m d j' + 1 < ebase N m := by unfold kQA ebase; omega
    have hkq : qbase N m ≤ kQA N m d j' := by unfold kQA; omega
    have hO : G N m cg o (kQA N m d j' + 1) = ⟨.or, [qw N m (t + 1) (j' + 1), N + kQA N m d j']⟩ := by
      rw [G_Qg _ _ _ _ _ (by omega) hke, Qg_O _ _ _ _ (by omega), show N - d = t + 1 by omega]
    have hA : G N m cg o (kQA N m d j') = ⟨.and, [t, qw N m (t + 1) j']⟩ := by
      rw [G_Qg _ _ _ _ _ hkq (by omega), Qg_A _ _ _ _ (by omega), show N - d = t + 1 by omega,
        show N - 1 - d = t by omega]
    have b1 := qw_lt N m d j' (j' + 1) (by omega) (by omega)
    have b2 := qw_lt N m d j' j' (by omega) (by omega)
    rw [show N - d = t + 1 by omega] at b1 b2
    have hbd : dbase N m + 2 * cg.length + 2 > kQA N m d j' + 1 := by omega
    rw [hqw, dl_or2 N m cg o x _ _ _ (by omega) hO (by omega) (by omega)]
    rw [dl_and2 N m cg o x _ _ _ (by omega) hA (by omega) b2]
    rw [ih (t + 1) (by omega) (j' + 1) (by omega), ih (t + 1) (by omega) j' (by omega),
      Wd_in N m cg o x t (by omega), suf_succ N x t (by omega)]
    rw [Bool.eq_iff_iff]
    cases x ⟨t, by omega⟩ <;> simp <;> omega

theorem E_chain (i : ℕ) (hi : i < N) : ∀ a, a ≤ m →
    Wd N m cg o x (N + kE N m i (2 * a)) = decide (m ≤ min a (pre N x i) + suf N x (i + 1)) := by
  have hb := bases N m
  intro a
  induction a with
  | zero =>
    intro _
    have hk := kE_lt N m i 0 hi (by omega)
    have he : ebase N m ≤ kE N m i 0 := by unfold kE; omega
    rw [show 2 * 0 = 0 by rfl, dl_and2 N m cg o x _ (pw N m i 0) (qw N m (i + 1) m) (by omega)
      (by rw [G_Eg _ _ _ _ _ he hk, Eg_0])
      (by have := pw_lt_q N m i 0 (by omega) (by omega); omega)
      (by have := qw_lt_e N m (i + 1) m (le_refl _); omega)]
    rw [P_val N m cg o x i (by omega) 0 (by omega), Q_val N m cg o x (N - (i + 1)) (i + 1) (by omega) m (le_refl _)]
    simp
  | succ a ih =>
    intro ha
    have hk1 := kE_lt N m i (2 * a + 1) hi (by omega)
    have hk2 := kE_lt N m i (2 * a + 2) hi (by omega)
    have he1 : ebase N m ≤ kE N m i (2 * a + 1) := by unfold kE; omega
    have he2 : ebase N m ≤ kE N m i (2 * a + 2) := by unfold kE; omega
    have l1 : kE N m i (2 * a) < kE N m i (2 * a + 2) := by unfold kE; omega
    have l2 : kE N m i (2 * a + 1) < kE N m i (2 * a + 2) := by unfold kE; omega
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, dl_or2 N m cg o x (kE N m i (2 * a + 2)) _ _ (by omega)
      (by rw [G_Eg _ _ _ _ _ he2 hk2, Eg_even _ _ _ _ (by omega)]) (by omega) (by omega)]
    rw [dl_and2 N m cg o x (kE N m i (2 * a + 1)) (pw N m i (a + 1)) (qw N m (i + 1) (m - (a + 1))) (by omega)
      (by rw [G_Eg _ _ _ _ _ he1 hk1, Eg_odd _ _ _ _ (by omega)])
      (by have := pw_lt_q N m i (a + 1) (by omega) (by omega); omega)
      (by have := qw_lt_e N m (i + 1) (m - (a + 1)) (by omega); omega)]
    rw [ih (by omega), P_val N m cg o x i (by omega) (a + 1) (by omega),
      Q_val N m cg o x (N - (i + 1)) (i + 1) (by omega) (m - (a + 1)) (by omega)]
    rw [Bool.eq_iff_iff]
    simp
    omega

theorem E_val (i : ℕ) (hi : i < N) :
    Wd N m cg o x (ew N m i) = decide (m ≤ pre N x i + suf N x (i + 1)) := by
  unfold ew
  rw [E_chain N m cg o x i hi m (le_refl _), Bool.eq_iff_iff]
  simp
  omega

end Sem2

end PEqualNP.Outside.L_clb_720_aux

namespace PEqualNP.Outside.L_clb_720_aux

open PEqualNP.CircuitLowerBounds

def Cw (N : ℕ) (cg : List Gate) (x : Fin N → Bool) (i : ℕ) : Bool := (W cg (List.ofFn x)).getD i false

theorem Cw_in (N : ℕ) (cg : List Gate) (x : Fin N → Bool) (i : ℕ) (hi : i < N) : Cw N cg x i = x ⟨i, hi⟩ := by
  unfold Cw
  rw [getD_pre _ _ _ (by simp; exact hi)]
  simp [List.getD_eq_getElem?_getD, hi]

theorem any_not (l : List ℕ) (c : ℕ → Bool) : (l.map fun i => !c i).any id = !((l.map c).all id) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.any_cons, List.all_cons, ih]; cases c a <;> rfl

theorem all_not (l : List ℕ) (c : ℕ → Bool) : (l.map fun i => !c i).all id = !((l.map c).any id) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.any_cons, List.all_cons, ih]; cases c a <;> rfl

theorem dualP_mono (N m j : ℕ) (g : Gate) :
    ((dualP N m j g).op = .and ∨ (dualP N m j g).op = .or) ∧ (dualP N m j g).inputs.length ≤ 2 := by
  unfold dualP; split <;> simp

theorem dualN_mono (N m j : ℕ) (g : Gate) :
    ((dualN N m j g).op = .and ∨ (dualN N m j g).op = .or) ∧ (dualN N m j g).inputs.length ≤ 2 := by
  unfold dualN; split <;> simp

theorem G_mono (N m : ℕ) (cg : List Gate) (o k : ℕ) :
    (G N m cg o k).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ (G N m cg o k).inputs.length ≤ 2 := by
  have hP : ∀ g : Gate, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 →
      g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
    intro g ⟨h1, h2⟩
    exact ⟨by rcases h1 with h | h <;> simp [h], h2⟩
  apply hP
  unfold G Pg Qg Eg
  split_ifs <;> first | exact dualP_mono _ _ _ _ | exact dualN_mono _ _ _ _ | simp

theorem dualP_in (N m j : ℕ) (g : Gate) : ∀ i ∈ (dualP N m j g).inputs, i < N + (dbase N m + 2 * j) := by
  intro i hi
  unfold dualP at hi
  split at hi
  · simp only [List.mem_map] at hi; obtain ⟨a, -, rfl⟩ := hi; exact pm_lt _ _ _ _
  · simp only [List.mem_map] at hi; obtain ⟨a, -, rfl⟩ := hi; exact pm_lt _ _ _ _
  · simp only [List.mem_singleton] at hi; subst hi; exact nm_lt _ _ _ _

theorem dualN_in (N m j : ℕ) (g : Gate) : ∀ i ∈ (dualN N m j g).inputs, i < N + (dbase N m + 2 * j) := by
  intro i hi
  unfold dualN at hi
  split at hi
  · simp only [List.mem_map] at hi; obtain ⟨a, -, rfl⟩ := hi; exact nm_lt _ _ _ _
  · simp only [List.mem_map] at hi; obtain ⟨a, -, rfl⟩ := hi; exact nm_lt _ _ _ _
  · simp only [List.mem_singleton] at hi; subst hi; exact pm_lt _ _ _ _

theorem G_dP (N m : ℕ) (cg : List Gate) (o j : ℕ) (hj : j < cg.length) :
    G N m cg o (dbase N m + 2 * j) = dualP N m j cg[j] := by
  have := bases N m
  unfold G
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), if_pos (by omega), show (dbase N m + 2 * j - dbase N m) / 2 = j by omega,
    List.getD_eq_getElem _ _ hj]

theorem G_dN (N m : ℕ) (cg : List Gate) (o j : ℕ) (hj : j < cg.length) :
    G N m cg o (dbase N m + 2 * j + 1) = dualN N m j cg[j] := by
  have := bases N m
  unfold G
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega), if_neg (by omega), show (dbase N m + 2 * j + 1 - dbase N m) / 2 = j by omega,
    List.getD_eq_getElem _ _ hj]

theorem G_o1 (N m : ℕ) (cg : List Gate) (o : ℕ) :
    G N m cg o (dbase N m + 2 * cg.length) = ⟨.and, [pw N m N m, pm N m cg.length o]⟩ := by
  have := bases N m
  unfold G
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  simp

theorem G_o2 (N m : ℕ) (cg : List Gate) (o : ℕ) :
    G N m cg o (dbase N m + 2 * cg.length + 1) =
      ⟨.or, [pw N m N (m + 1), N + (dbase N m + 2 * cg.length)]⟩ := by
  have := bases N m
  unfold G
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), show N + (dbase N m + 2 * cg.length + 1) - 1 =
      N + (dbase N m + 2 * cg.length) by omega]

section Sem3
variable (N m : ℕ) (cg : List Gate) (o : ℕ) (x : Fin N → Bool)

theorem dual (hfan : ∀ g ∈ cg, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hs : pre N x N = m) : ∀ j, j ≤ cg.length → ∀ i, i < N + j →
      Wd N m cg o x (posW N m i) = Cw N cg x i ∧ Wd N m cg o x (negW N m i) = !Cw N cg x i := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    have hi' : i < N := by omega
    have hp : posW N m i = i := by unfold posW; rw [if_pos hi']
    have hn : negW N m i = ew N m i := by unfold negW; rw [if_pos hi']
    rw [hp, hn, Wd_in N m cg o x i hi', Cw_in N cg x i hi', E_val N m cg o x i hi']
    have h1 := pre_suf N x i
    have h2 := suf_succ N x i hi'
    refine ⟨rfl, ?_⟩
    rw [Bool.eq_iff_iff]
    cases hx : x ⟨i, hi'⟩ <;> simp [hx] at h2 ⊢ <;> omega
  | succ j ih =>
    intro hj i hi
    by_cases hlt : i < N + j
    · exact ih (by omega) i hlt
    have hiq : i = N + j := by omega
    subst hiq
    have hjl : j < cg.length := by omega
    have hsrc : Cw N cg x (N + j) = (cg[j]).op.eval ((cg[j]).inputs.map fun i =>
        if i < N + j then Cw N cg x i else false) := by
      have h := local_eq cg (List.ofFn x) j hjl
      simp only [List.length_ofFn] at h
      exact h
    have hpm : ∀ i, Wd N m cg o x (pm N m j i) = (if i < N + j then Cw N cg x i else false) := by
      intro i; unfold pm; split_ifs with h
      · exact (ih (by omega) i h).1
      · exact Wd_F N m cg o x
    have hnm : ∀ i, Wd N m cg o x (nm N m j i) = !(if i < N + j then Cw N cg x i else false) := by
      intro i; unfold nm; split_ifs with h
      · exact (ih (by omega) i h).2
      · simp [Wd_T]
    have hp : posW N m (N + j) = N + (dbase N m + 2 * j) := by
      unfold posW; rw [if_neg (by omega), show N + j - N = j by omega]
    have hn : negW N m (N + j) = N + (dbase N m + 2 * j + 1) := by
      unfold negW; rw [if_neg (by omega), show N + j - N = j by omega]
    have hb := bases N m
    rw [hp, hn, dl N m cg o x _ (by omega) (by rw [G_dP _ _ _ _ _ hjl]; exact dualP_in _ _ _ _),
      dl N m cg o x _ (by omega)
        (by rw [G_dN _ _ _ _ _ hjl]; intro i hi; have := dualN_in N m j cg[j] i hi; omega),
      G_dP _ _ _ _ _ hjl, G_dN _ _ _ _ _ hjl, hsrc]
    obtain ⟨hop, hlen⟩ := hfan cg[j] (List.getElem_mem hjl)
    have htake : (cg[j]).inputs.take 2 = (cg[j]).inputs := List.take_of_length_le hlen
    have e1 : (cg[j]).inputs.map (fun i => Wd N m cg o x (pm N m j i)) =
        (cg[j]).inputs.map (fun i => if i < N + j then Cw N cg x i else false) :=
      List.map_congr_left (fun i _ => hpm i)
    have e2 : (cg[j]).inputs.map (fun i => Wd N m cg o x (nm N m j i)) =
        (cg[j]).inputs.map (fun i => !(if i < N + j then Cw N cg x i else false)) :=
      List.map_congr_left (fun i _ => hnm i)
    rcases hop with hop | hop | hop
    · simp only [dualP, dualN, hop, htake, List.map_map, Function.comp_def]
      rw [e1, e2]
      simp only [GateOp.eval, any_not]
      constructor <;> first | trivial | rfl
    · simp only [dualP, dualN, hop, htake, List.map_map, Function.comp_def]
      rw [e1, e2]
      simp only [GateOp.eval, all_not]
      constructor <;> first | trivial | rfl
    · simp only [dualP, dualN, hop]
      have hh : ((cg[j]).inputs.map fun i => if i < N + j then Cw N cg x i else false).headD false =
          (if (cg[j]).inputs.headD (N + j) < N + j then Cw N cg x ((cg[j]).inputs.headD (N + j)) else false) := by
        cases (cg[j]).inputs with
        | nil => simp
        | cons a l => simp
      simp only [GateOp.eval, List.map_cons, List.map_nil, hh, hpm, hnm]
      cases (if (cg[j]).inputs.headD (N + j) < N + j then Cw N cg x ((cg[j]).inputs.headD (N + j)) else false) <;> simp

end Sem3

theorem main_thm (N s m : ℕ) (f : (Fin N → Bool) → Bool)
    (h : PEqualNP.MetaComplexity.HasCircuitSize N f s) :
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      D.size ≤ 2 * s + 6 * N * m + 3 * N + 4 ∧
      ∀ x : Fin N → Bool, D.eval (List.ofFn x) = (if (Finset.univ.filter (fun i => x i = true)).card < m then false else if m < (Finset.univ.filter (fun i => x i = true)).card then true else f x) := by
  obtain ⟨C, hfan, hsz, hC⟩ := h
  refine ⟨⟨gL N m C.gates C.output, N + (dbase N m + 2 * C.gates.length + 1)⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [gL, List.mem_ofFn] at hg
    obtain ⟨k, rfl⟩ := hg
    exact G_mono N m C.gates C.output k
  · show (gL N m C.gates C.output).length ≤ _
    simp only [gL, List.length_ofFn]
    rw [dbase_eq]
    have : 6 * N * m = 6 * (N * m) := by ring
    unfold Circuit.size at hsz
    omega
  · intro x
    have hfan' : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
      intro g hg
      obtain ⟨h1, h2⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      exact ⟨h1, h2⟩
    show Wd N m C.gates C.output x (N + (dbase N m + 2 * C.gates.length + 1)) = _
    have hb := bases N m
    rw [dl_or2 N m C.gates C.output x _ (pw N m N (m + 1)) (N + (dbase N m + 2 * C.gates.length))
      (by omega) (G_o2 _ _ _ _) (by have := pw_lt_q N m N (m + 1) le_rfl le_rfl; omega) (by omega)]
    rw [dl_and2 N m C.gates C.output x _ (pw N m N m) (pm N m C.gates.length C.output) (by omega)
      (G_o1 _ _ _ _) (by have := pw_lt_q N m N m le_rfl (by omega); omega) (pm_lt _ _ _ _)]
    rw [P_val N m C.gates C.output x N le_rfl (m + 1) le_rfl,
      P_val N m C.gates C.output x N le_rfl m (by omega), card_pre]
    rcases lt_trichotomy (pre N x N) m with hl | he | hg
    · rw [if_pos hl]; simp; omega
    · rw [if_neg (by omega), if_neg (by omega)]
      have hpm : Wd N m C.gates C.output x (pm N m C.gates.length C.output) = Cw N C.gates x C.output := by
        unfold pm; split_ifs with h
        · exact (dual N m C.gates C.output x hfan' he C.gates.length le_rfl C.output h).1
        · rw [Wd_F]; unfold Cw; rw [List.getD_eq_default _ _ (by rw [W_length]; simp; omega)]
      rw [hpm, ← hC x]
      have : Cw N C.gates x C.output = C.eval (List.ofFn x) := rfl
      rw [this]
      simp [he]
    · rw [if_neg (by omega), if_pos hg]; simp; omega

end PEqualNP.Outside.L_clb_720_aux

theorem PEqualNP.Outside.L_clb_720 : (
  ∀ (N s m : ℕ) (f : (Fin N → Bool) → Bool),
    PEqualNP.MetaComplexity.HasCircuitSize N f s →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      D.size ≤ 2 * s + 6 * N * m + 3 * N + 4 ∧
      ∀ x : Fin N → Bool, D.eval (List.ofFn x) = (if (Finset.univ.filter (fun i => x i = true)).card < m then false else if m < (Finset.univ.filter (fun i => x i = true)).card then true else f x)
  ) := by
  intro N s m f h
  exact PEqualNP.Outside.L_clb_720_aux.main_thm N s m f h
