import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_894
open CircuitLowerBounds

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun s g => s ++ [g.op.eval (g.inputs.map (fun j => s.getD j false))]) w


private def legal (t : Bool) (op : GateOp) :=
  op = .and ∨ op = .or ∨ t = true ∧ op = .not
private def ok (t : Bool) (gs : List Gate) :=
  ∀ g ∈ gs, legal t g.op ∧ g.inputs.length ≤ 2
private lemma okAppend {t gs hs} (h : ok t gs) (h' : ok t hs) : ok t (gs++hs) := by
  intro g hg
  rcases List.mem_append.mp hg with hg|hg
  · exact h g hg
  · exact h' g hg

private theorem runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by simp [run]

private theorem runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

private theorem runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

private def Grows (t : Bool) (c d : List Gate) (k : ℕ) :=
  ∃ r, d = c ++ r ∧ ok t r ∧ r.length ≤ k
private lemma idle {t : Bool} (c : List Gate) (k : ℕ) : Grows t c c k :=
  ⟨[], by simp, by simp [ok], by simp⟩
private lemma compose {t c d e k l m} (h : Grows t c d k) (h' : Grows t d e l)
    (hle : k+l ≤ m) : Grows t c e m := by
  obtain ⟨t,rfl,ht,hk⟩ := h
  obtain ⟨s,rfl,hs,hl⟩ := h'
  exact ⟨t++s, by simp, okAppend ht hs, by simp; omega⟩
private lemma batch {t : Bool} {α : Type} [DecidableEq α] (s : Finset α) (c : List Gate) (k : ℕ)
    (P : List Gate → α → Prop)
    (liftP : ∀ {a b l i}, P a i → Grows t a b l → P b i)
    (one : ∀ i ∈ s, ∀ d l, Grows t c d l → ∃ e, Grows t d e k ∧ P e i) :
    ∃ e, Grows t c e (s.card*k) ∧ ∀ i ∈ s, P e i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hp⟩ := ih (fun i hi => one i (Finset.mem_insert_of_mem hi))
    obtain ⟨e,he,hq⟩ := one a (Finset.mem_insert_self ..) d _ hd
    refine ⟨e,compose hd he (by simp [ha,Nat.add_mul]),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hq
    · exact liftP (hp i hi) he
private lemma appRead {α} (s : List α) (d b : α) (j : ℕ) :
    (s++[b]).getD j d = if j=s.length then b else s.getD j d := by
  by_cases hj : j < s.length
  · rw [List.getD_append _ _ _ _ hj]; simp [Nat.ne_of_lt hj]
  · have h := Nat.le_of_not_gt hj
    by_cases h' : j = s.length
    · simp [h',List.getD_eq_getElem?_getD]
    · have hl : (s++[b]).length ≤ j := by simp; omega
      simp [h',List.getD_eq_getElem?_getD,List.getElem?_eq_none h,List.getElem?_eq_none hl]
private def Read {α : Type} {m : ℕ} (I : α → Fin m → Bool) (c : List Gate) (f : α → Bool) :=
  ∃ j, ∀ x, (run c (List.ofFn (I x))).getD j false = f x
private lemma Read.lift {α m t c d k} {I : α → Fin m → Bool} {f} (h : Read I c f)
    (hd : Grows t c d k) : Read I d f := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨r,rfl,_,_⟩ := hd
  by_cases hlt : j < m+c.length
  · exact ⟨j,fun x => by rw [runAppend,runOld _ _ (by simpa [runLength] using hlt),hj]⟩
  · refine ⟨m+(c++r).length,fun x => ?_⟩
    rw [← hj,List.getD_eq_default _ _ (by simp [runLength]),
      List.getD_eq_default _ _ (by simp [runLength]; omega)]
private lemma zeroRead {α m} (I : α → Fin m → Bool) (c : List Gate) : Read I c (fun _ => false) :=
  ⟨m+c.length,fun x => List.getD_eq_default _ _ (by simp [runLength])⟩
private lemma inputRead {α m} (I : α → Fin m → Bool) (j : Fin m) :
    Read I [] (fun x => I x j) :=
  ⟨j, fun x => by simp [run,List.getD_eq_getElem?_getD]⟩
private lemma emit {α m t} (I : α → Fin m → Bool) (c : List Gate) (g : Gate)
    (hg : legal t g.op ∧ g.inputs.length ≤ 2) (f : α → Bool)
    (hf : ∀ x, g.op.eval (g.inputs.map fun j => (run c (List.ofFn (I x))).getD j false) = f x) :
    ∃ d, Grows t c d 1 ∧ Read I d f := by
  refine ⟨c++[g],⟨[g],rfl,by simpa [ok] using hg,by simp⟩,m+c.length,fun x => ?_⟩
  rw [runAppend]
  change ((_ ++ [_]) : List Bool).getD _ false = _
  rw [appRead]
  simpa [runLength] using hf x
private lemma applyGate {α m t c} {I : α → Fin m → Bool} (op : GateOp) (ho : legal t op)
    (fs : List (α → Bool)) (hl : fs.length ≤ 2) (hf : ∀ f ∈ fs, Read I c f) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => op.eval (fs.map fun f => f x)) := by
  classical
  let idx (f : α → Bool) := if h : Read I c f then h.choose else 0
  apply emit I c ⟨op,fs.map idx⟩ ⟨ho,by simpa using hl⟩
  intro x
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro f h
  exact (by simpa [idx,hf f h] using (hf f h).choose_spec x)
private lemma trueGate {α m t} (I : α → Fin m → Bool) (c : List Gate) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun _ => true) :=
  emit I c ⟨.and,[]⟩ ⟨Or.inl rfl,by simp⟩ _ (fun _ => rfl)
private lemma andGate {α m t c} {I : α → Fin m → Bool} {f g}
    (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x && g x) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact emit I c ⟨.and,[j,k]⟩ ⟨Or.inl rfl,by simp⟩ _ (fun x => by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.all_cons,id_eq,List.all_nil,Bool.and_true,hj,hk])
private lemma orGate {α m t c} {I : α → Fin m → Bool} {f g}
    (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x || g x) := by
  obtain ⟨j,hj⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact emit I c ⟨.or,[j,k]⟩ ⟨Or.inr (Or.inl rfl),by simp⟩ _ (fun x => by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,id_eq,List.any_nil,Bool.or_false,hj,hk])
private lemma sim {α m t} (I : α → Fin m → Bool) (gs : List Gate) (hg : ok t gs)
    (c : List Gate) (w : α → List Bool) (l : ℕ) (hl : ∀ x, (w x).length=l)
    (hw : ∀ j, Read I c (fun x => (w x).getD j false)) :
    ∃ d, Grows t c d gs.length ∧ ∀ j, Read I d (fun x => (run gs (w x)).getD j false) := by
  induction gs generalizing c w l with
  | nil => exact ⟨c,idle c _,hw⟩
  | cons g gs ih =>
    let v := fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false)
    have hg' := hg g (by simp)
    obtain ⟨e,he,hv⟩ := applyGate g.op hg'.1 (g.inputs.map fun j x => (w x).getD j false)
      (by simpa using hg'.2) (fun _ h => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact hw j)
    have hr : Read I e v := by simpa [v,List.map_map,Function.comp_def] using hv
    obtain ⟨d,hd,h⟩ := ih (fun q hq => hg q (by simp [hq])) e (fun x => w x ++ [v x])
      (l+1) (by simp [hl]) (fun j => by
        by_cases hj : j=l
        · simpa only [appRead,hl,hj,ite_true] using hr
        · simpa only [appRead,hl,ite_eq_right_iff.mpr (fun h => (hj h).elim)] using (hw j).lift he)
    exact ⟨d,compose he hd (by simp; omega),h⟩
private lemma monoOk {N : Circuit} : ok false N.gates ↔ MetaComplexity.Monotone2 N := by
  simp [ok,legal,MetaComplexity.Monotone2]
private lemma fanOk {N : Circuit} : ok true N.gates ↔ MetaComplexity.FanInTwo N := by
  simp [ok,legal,MetaComplexity.FanInTwo]
private lemma ofFnReads {α m n c} {I : α → Fin m → Bool} (f : α → Fin n → Bool)
    (h : ∀ j, Read I c (fun x => f x j)) (k : ℕ) :
    Read I c (fun x => (List.ofFn (f x)).getD k false) := by
  by_cases hk : k<n
  · simpa [List.getD_eq_getElem?_getD,hk] using h ⟨k,hk⟩
  · simpa [List.getD_eq_getElem?_getD,hk] using zeroRead I c
private abbrev Bits (n : ℕ) := Fin n → Bool

private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Bits n} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def usual (g : Gate) (l : List Bool) :=
  g.op.eval (g.inputs.map (fun i => l.getD i false))

private theorem usualMono {g : Gate} (hg : g.op = .and ∨ g.op = .or)
    {l r : List Bool} (h : List.Forall₂ (· ≤ ·) l r) : usual g l ≤ usual g r := by
  apply Bool.le_iff_imp.mpr
  rcases hg with ha | ho
  · simp [usual, ha, GateOp.eval, List.all_eq_true]
    intro hall i hi
    exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
  · simp [usual, ho, GateOp.eval, List.any_eq_true]
    intro i hi hv
    exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

private lemma runMono (gs : List Gate) (hg : ok false gs) {w v : List Bool}
    (h : List.Forall₂ (· ≤ ·) w v) : List.Forall₂ (· ≤ ·) (run gs w) (run gs v) := by
  induction gs generalizing w v with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun q hq => hg q (by simp [hq]))
    apply List.rel_append h (.cons (usualMono ?_ h) .nil)
    simpa [legal] using (hg g (by simp)).1


private def count {n} (S : Finset (Fin n)) (x : Bits n) :=
  (S.filter (fun i => x i = true)).card

private def thr {n} (S : Finset (Fin n)) (k : ℕ) (x : Bits n) := decide (k ≤ count S x)

private lemma thrStep {n} (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) (j : ℕ) (x : Bits n) :
    thr (insert i S) (j+1) x = (thr S (j+1) x || (x i && thr S j x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [thr,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  cases hx : x i <;> simp [count,Finset.filter_insert,hi,hx]; omega

private lemma thresholds {n} (S : Finset (Fin n)) (b : ℕ) (c : List Gate)
    (one : Read (@id (Bits n)) c (fun _ => true))
    (bits : ∀ i, Read (@id (Bits n)) c (fun x => x i)) :
    ∃ d, Grows false c d (S.card * (2*b)) ∧
      ∀ j ≤ b, Read (@id (Bits n)) d (thr S j) := by
  let I := @id (Bits n)
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨c,idle c _,?_⟩
    intro j _
    cases j with
    | zero => exact one
    | succ j => convert zeroRead I c using 1
                funext x
                simp [thr,count]
  | @insert i S hi ih =>
    obtain ⟨a,ha,prev⟩ := ih
    obtain ⟨d,hd,outs⟩ := batch (t := false) (Finset.range b) a 2
      (fun d j => Read I d (thr (insert i S) (j+1))) (fun h he => h.lift he)
      (fun j hj d _ hd => by
        have hj' := Finset.mem_range.mp hj
        obtain ⟨p,hp,hv⟩ := andGate (t := false) (((bits i).lift ha).lift hd)
          ((prev j (by omega)).lift hd)
        obtain ⟨q,hq,h⟩ := orGate (t := false) (((prev (j+1) (by omega)).lift hd).lift hp) hv
        exact ⟨q,compose hp hq (by decide),by convert h using 1; funext x; exact thrStep S i hi j x⟩)
    refine ⟨d,compose ha hd (by simp [hi,Nat.add_mul]; omega),?_⟩
    intro j hj
    cases j with
    | zero => exact (one.lift ha).lift hd
    | succ j => exact outs j (Finset.mem_range.mpr hj)

private lemma cardLe {n} (x : Bits n) : count Finset.univ x ≤ n := by
  unfold count
  exact (Finset.card_le_univ _).trans (by simp)

private lemma thrMin {n} (k : ℕ) (x : Bits n) :
    thr Finset.univ (min k (n+1)) x = thr Finset.univ k x := by
  have := cardLe x
  unfold thr
  by_cases hk : k ≤ n+1
  · rw [min_eq_left hk]
  · rw [min_eq_right (by omega)]
    simp only [decide_eq_decide]
    omega

private lemma build {n : ℕ} (M : Circuit) (hM : MetaComplexity.Monotone2 M) (a b : ℕ) :
    ∃ H : Circuit, MetaComplexity.Monotone2 H ∧ H.size ≤ M.size + (n * (2*(n+1)) + 3) ∧
      ∀ x : Bits n, H.eval (List.ofFn x) =
        ((M.eval (List.ofFn x) && thr Finset.univ a x) || thr Finset.univ b x) := by
  let I := @id (Bits n)
  have hw : ∀ j, Read I [] (fun x => (List.ofFn x).getD j false) :=
    ofFnReads (I := I) (c := []) (fun x => x) (fun j => inputRead I j)
  obtain ⟨d1, hd1, outs⟩ := sim (t := false) I M.gates (monoOk.mpr hM) []
    (fun x => List.ofFn x) n (by simp) hw
  have hm : Read I d1 (fun x => M.eval (List.ofFn x)) := outs M.output
  obtain ⟨d2, hd2, one⟩ := trueGate (t := false) I d1
  have h12 := compose hd1 hd2 le_rfl
  obtain ⟨d3, hd3, ths⟩ := thresholds (Finset.univ : Finset (Fin n)) (n+1) d2 one
    (fun i => (inputRead I i).lift h12)
  have ta : Read I d3 (thr Finset.univ a) := by
    have := ths (min a (n+1)) (min_le_right _ _)
    have e1 : thr Finset.univ (min a (n+1)) = thr (n := n) Finset.univ a := funext (thrMin a)
    rw [e1] at this
    exact this
  have tb : Read I d3 (thr Finset.univ b) := by
    have := ths (min b (n+1)) (min_le_right _ _)
    have e1 : thr Finset.univ (min b (n+1)) = thr (n := n) Finset.univ b := funext (thrMin b)
    rw [e1] at this
    exact this
  obtain ⟨d4, hd4, hand⟩ := andGate (t := false) ((hm.lift hd2).lift hd3) ta
  obtain ⟨d5, hd5, hor⟩ := orGate (t := false) hand (tb.lift hd4)
  have hall := compose (compose (compose h12 hd3 le_rfl) hd4 le_rfl) hd5
    (m := M.size + (n * (2*(n+1)) + 3)) (by simp [Circuit.size]; omega)
  obtain ⟨r, hr, hok, hlen⟩ := hall
  simp only [List.nil_append] at hr
  subst hr
  obtain ⟨j, hj⟩ := hor
  exact ⟨⟨d5, j⟩, monoOk.mp hok, hlen, fun x => hj x⟩

private lemma evalMono {n} (H : Circuit) (hH : MetaComplexity.Monotone2 H) (x y : Bits n)
    (h : ∀ i, x i ≤ y i) : H.eval (List.ofFn x) ≤ H.eval (List.ofFn y) :=
  lookup (runMono H.gates (monoOk.mpr hH) (inputs h)) H.output

private lemma sizeBound (n s c m : ℕ) (hm : m ≤ (n + s + 2) ^ c) :
    m + (n * (2*(n+1)) + 3) ≤ (n + s + 2) ^ (c + 5) := by
  set N := n + s + 2 with hN
  have h2 : 2 ≤ N := by omega
  have hp : 1 ≤ N ^ c := Nat.one_le_pow _ _ (by omega)
  have h5 : n * (2*(n+1)) + 3 + 1 ≤ N ^ 5 := by
    have hn : n + 2 ≤ N := by omega
    have : N ^ 5 = N ^ 2 * N ^ 3 := by ring
    have h3 : 8 ≤ N ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ N ^ 3 := Nat.pow_le_pow_left h2 3
    have hsq : (n+2)^2 ≤ N ^ 2 := Nat.pow_le_pow_left hn 2
    nlinarith
  calc m + (n * (2*(n+1)) + 3) ≤ N ^ c + (n * (2*(n+1)) + 3) * N ^ c := by
        have := Nat.le_mul_of_pos_right (n * (2*(n+1)) + 3) hp
        omega
    _ = N ^ c * (n * (2*(n+1)) + 3 + 1) := by ring
    _ ≤ N ^ c * N ^ 5 := Nat.mul_le_mul_left _ h5
    _ = N ^ (c + 5) := by ring

end PEqualNP.Outside.L_clb_894

theorem PEqualNP.Outside.L_clb_894 : (¬ (∀ c : ℕ, ∃ (n s e : ℕ) (f : (Fin n → Bool) → Bool),
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) ∧
  PEqualNP.MetaComplexity.HasCircuitSize n f s ∧
  ∀ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M →
    (∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + Nat.clog 2 n →
      M.eval (List.ofFn x) = f x) →
    (n + s + 2) ^ c < M.size) →
(∃ c : ℕ, ∀ (n s e : ℕ) (f : (Fin n → Bool) → Bool),
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  PEqualNP.MetaComplexity.HasCircuitSize n f s →
  ∀ i : Fin n, ∃ H : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 H ∧ H.size ≤ (n + s + 2) ^ c ∧
    ∀ x : Fin n → Bool,
      ((if (Finset.univ.filter (fun j : Fin n => Function.update x i false j = true)).card < e then False
        else if e + Nat.clog 2 n <
          (Finset.univ.filter (fun j : Fin n => Function.update x i false j = true)).card then True
        else f (Function.update x i false) = true) →
        H.eval (List.ofFn x) = true) ∧
      (H.eval (List.ofFn x) = true →
        (if (Finset.univ.filter (fun j : Fin n => Function.update x i true j = true)).card < e then False
        else if e + Nat.clog 2 n <
          (Finset.univ.filter (fun j : Fin n => Function.update x i true j = true)).card then True
        else f (Function.update x i true) = true)))) := by
  intro h
  obtain ⟨c', hc'⟩ := not_forall.mp h
  refine ⟨c' + 5, ?_⟩
  intro n s e f hmono hsize i
  have hM : ∃ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ (n + s + 2) ^ c' ∧
      ∀ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + Nat.clog 2 n →
        M.eval (List.ofFn x) = f x := by
    by_contra hne
    apply hc'
    refine ⟨n, s, e, f, hmono, hsize, fun M hM hag => ?_⟩
    by_contra hle
    exact hne ⟨M, hM, not_lt.mp hle, hag⟩
  obtain ⟨M, hMm, hMs, hMa⟩ := hM
  obtain ⟨H, hH, hHs, hHe⟩ := PEqualNP.Outside.L_clb_894.build (n := n) M hMm e (e + Nat.clog 2 n + 1)
  have band : ∀ z : Fin n → Bool, H.eval (List.ofFn z) = true ↔
      (if (Finset.univ.filter (fun j : Fin n => z j = true)).card < e then False
        else if e + Nat.clog 2 n < (Finset.univ.filter (fun j : Fin n => z j = true)).card then True
        else f z = true) := by
    intro z
    rw [hHe z]
    unfold PEqualNP.Outside.L_clb_894.thr PEqualNP.Outside.L_clb_894.count
    by_cases h1 : (Finset.univ.filter (fun j : Fin n => z j = true)).card < e
    · have a1 : ¬ e ≤ (Finset.univ.filter (fun j : Fin n => z j = true)).card := by omega
      have a2 : ¬ e + Nat.clog 2 n + 1 ≤ (Finset.univ.filter (fun j : Fin n => z j = true)).card := by
        omega
      simp [h1, a1, a2]
    · by_cases h2 : e + Nat.clog 2 n < (Finset.univ.filter (fun j : Fin n => z j = true)).card
      · have a2 : e + Nat.clog 2 n + 1 ≤ (Finset.univ.filter (fun j : Fin n => z j = true)).card := by
          omega
        simp [h1, h2, a2]
      · have a1 : e ≤ (Finset.univ.filter (fun j : Fin n => z j = true)).card := by omega
        have a2 : ¬ e + Nat.clog 2 n + 1 ≤ (Finset.univ.filter (fun j : Fin n => z j = true)).card := by
          omega
        rw [hMa z a1 (by omega)]
        simp [h1, h2, a1, a2]
  refine ⟨H, hH, le_trans hHs (PEqualNP.Outside.L_clb_894.sizeBound n s c' M.size hMs),
    fun x => ⟨fun hb => ?_, fun hx => ?_⟩⟩
  · have h0 := (band _).mpr hb
    have hle := PEqualNP.Outside.L_clb_894.evalMono H hH (Function.update x i false) x (fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj])
    rw [h0] at hle
    exact le_antisymm (by simp) hle
  · have hle := PEqualNP.Outside.L_clb_894.evalMono H hH x (Function.update x i true) (fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj])
    rw [hx] at hle
    exact (band _).mp (le_antisymm (by simp) hle)
