import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_885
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
private lemma ofFnReads {α m n c} {I : α → Fin m → Bool} (f : α → Fin n → Bool)
    (h : ∀ j, Read I c (fun x => f x j)) (k : ℕ) :
    Read I c (fun x => (List.ofFn (f x)).getD k false) := by
  by_cases hk : k<n
  · simpa [List.getD_eq_getElem?_getD,hk] using h ⟨k,hk⟩
  · simpa [List.getD_eq_getElem?_getD,hk] using zeroRead I c
private theorem lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih => cases i with
    | zero => exact hab
    | succ i => exact ih i

private theorem inputs {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private theorem gatesMono (gs : List Gate)
    (hm : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) {x y : List Bool}
    (h : List.Forall₂ (· ≤ ·) x y) :
    List.Forall₂ (· ≤ ·) (gs.foldl step x) (gs.foldl step y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun k hk => hm k (List.mem_cons_of_mem _ hk))
    apply List.rel_append h
    apply List.Forall₂.cons _ .nil
    apply Bool.le_iff_imp.mpr
    rcases hm g (by simp) with ha | ho
    · simp [ha, GateOp.eval, List.all_eq_true]
      intro hall i hi
      exact Bool.le_iff_imp.mp (lookup h i) (hall i hi)
    · simp [ho, GateOp.eval, List.any_eq_true]
      intro i hi hv
      exact ⟨i, hi, Bool.le_iff_imp.mp (lookup h i) hv⟩

private theorem evalMono (D : Circuit) (hm : PEqualNP.MetaComplexity.Monotone2 D)
    {x y : List Bool} (h : List.Forall₂ (· ≤ ·) x y) : D.eval x ≤ D.eval y := by
  apply lookup (gatesMono D.gates _ h)
  intro g hg
  simpa using (hm g hg).1

private abbrev X (n : ℕ) := Fin n → Bool
private def ident (n : ℕ) (x : X n) := x
private lemma inWire {n} (c : List Gate) (i : Fin n) : Read (ident n) c (fun x => x i) := by
  refine ⟨i,fun x => ?_⟩
  rw [runOld _ _ (by simp)]
  simp [ident,List.getD_eq_getElem?_getD]
private lemma concatReads {n c} (y z : X n → X n) (hy : ∀ j, Read (ident n) c (fun x => y x j))
    (hz : ∀ j, Read (ident n) c (fun x => z x j)) (k : ℕ) :
    Read (ident n) c (fun x => (List.ofFn (y x) ++ List.ofFn (z x)).getD k false) := by
  by_cases hk : k<n
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hk : k < (List.ofFn _).length)] using ofFnReads y hy k
  · convert ofFnReads z hz (k-n) using 1
    funext x
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD]
private lemma manyOr {α m t} {I : α → Fin m → Bool} {β : Type} [DecidableEq β]
    (s : Finset β) (f : β → α → Bool) (c : List Gate) (hf : ∀ j ∈ s, Read I c (f j)) :
    ∃ d, Grows t c d s.card ∧ Read I d (fun x => decide (∃ j ∈ s, f j x = true)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simpa using zeroRead I c⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hh⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨e,he,h⟩ := orGate (t := t) ((hf a (Finset.mem_insert_self ..)).lift hd) hh
    refine ⟨e,compose hd he (by simp [ha]),?_⟩
    convert h using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp

private lemma factorialBound (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (by positivity) k
  have h₁ : Real.exp k = Real.exp 1 ^ k := by simp
  rw [h₁] at h
  have h₂ : Real.exp 1 ^ k ≤ (3 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have h₃ := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp (h.trans h₂)
  exact_mod_cast h₃

private abbrev Hash (n k : ℕ) := Fin n → Fin k

private lemma countSeparating {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    k.factorial * k ^ (n-k) ≤ Fintype.card {h : Hash n k // Set.InjOn h (↑s)} := by
  classical
  let iso := s.equivFinOfCardEq hs
  let encode (p : Equiv.Perm (Fin k) × ({i : Fin n // i ∉ s} → Fin k)) :
      {h : Hash n k // Set.InjOn h (↑s)} :=
    ⟨fun i => if hi : i ∈ s then p.1 (iso ⟨i,hi⟩) else p.2 ⟨i,hi⟩, by
      intro i hi j hj he
      simp only [Finset.mem_coe] at hi hj
      simp only [dite_eq_left hi, dite_eq_left hj] at he
      exact congrArg Subtype.val (iso.injective (p.1.injective he))⟩
  have inj : Function.Injective encode := by
    intro p q eq
    have atIndex (i : Fin n) := congrFun (congrArg Subtype.val eq) i
    apply Prod.ext
    · apply Equiv.ext
      intro j
      obtain ⟨i, rfl⟩ := iso.surjective j
      simpa [encode, i.property] using atIndex i.val
    · funext i
      simpa [encode, i.property] using atIndex i.val
  simpa [Fintype.card_perm, Fintype.card_fun, Fintype.card_subtype_compl, hs] using
    Fintype.card_le_of_injective encode inj

private lemma firstTerms (b g m : ℕ) :
    b^(m+1) + (m+1)*g*b^m ≤ (b+g)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ ≤ (b^(m+1) + (m+1)*g*b^m) * (b+g) := by
        simp only [pow_succ]
        nlinarith only [Nat.zero_le ((m+1)*g*b^m*g)]
      _ ≤ _ := by rw [pow_succ (b+g) (m+1)]; gcongr

private lemma failureBound {a g K : ℕ} (hg : 0 < g) (hga : g ≤ a)
    (hK : 0 < K) (hcover : a ≤ K*g) (B : ℕ) :
    2^B * (a-g)^(K*B+1) < a^(K*B+1) := by
  let b := a-g
  have hab : b+g=a := Nat.sub_add_cancel hga
  have half : 2*b^K ≤ a^K := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
    subst K
    have ht := firstTerms b g m
    rw [hab] at ht
    have hh : b^(m+1) ≤ (m+1)*g*b^m := by
      rw [pow_succ, Nat.mul_comm (b^m) b]
      exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hcover)
    change 2*b^(m+1) ≤ a^(m+1)
    omega
  change 2^B * b^(K*B+1) < a^(K*B+1)
  calc
    _ = (2*b^K)^B * b := by rw [mul_pow, ← pow_mul, pow_succ]; ring
    _ ≤ (a^K)^B * b := by gcongr
    _ < (a^K)^B * a := by
      apply Nat.mul_lt_mul_of_pos_left (by omega)
      exact pow_pos (pow_pos (by omega) _) _
    _ = _ := by rw [← pow_mul, pow_succ]

private lemma existsHashes (n k : ℕ) (hk : 1 ≤ k) :
    ∃ H : Finset (Hash n k), H.card ≤ 3^k*k*Nat.clog 2 n + 1 ∧
      ∀ s : Finset (Fin n), s.card ≤ k → ∃ h ∈ H, Set.InjOn h (↑s) := by
  classical
  by_cases hnk : n ≤ k
  · refine ⟨{Fin.castLE hnk}, by simp, ?_⟩
    intro s _
    exact ⟨_, Finset.mem_singleton_self _, (Fin.castLE_injective hnk).injOn⟩
  have hkn : k ≤ n := by omega
  let K := 3^k
  let B := k*Nat.clog 2 n
  let L := K*B+1
  let a := k^n
  let g := k.factorial * k^(n-k)
  let b := a-g
  have hn : k + (n-k) = n := by omega
  have hcover : a ≤ K*g := by
    change k^n ≤ 3^k*(k.factorial*k^(n-k))
    calc k^n = k^k*k^(n-k) := by rw [← pow_add, hn]
         _ ≤ (3^k*k.factorial)*k^(n-k) := Nat.mul_le_mul_right _ (factorialBound k)
         _ = _ := Nat.mul_assoc ..
  have hg : 0 < g := Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by omega) _)
  let sets := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsets : sets.card ≤ 2^B := by
    calc sets.card = n.choose k := by simp [sets]
         _ ≤ n^k := Nat.choose_le_pow _ _
         _ ≤ (2^(Nat.clog 2 n))^k := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
         _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have hga : g ≤ a := by
    obtain ⟨s,_,hs⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset (Fin n)))
      (by simp : (∅ : Finset (Fin n)).card ≤ k) (by simpa using hkn)
    exact (countSeparating s hs).trans (by simpa [a, Fintype.card_fun] using (Fintype.card_subtype_le (fun h : Hash n k => Set.InjOn h (↑s))))
  let bad (s : Finset (Fin n)) := (Finset.univ : Finset (Fin L → Hash n k)).filter
    (fun v => ∀ j, ¬ Set.InjOn (v j) (↑s))
  have hbad (s) (hs : s ∈ sets) : (bad s).card ≤ b^L := by
    have hsc := (Finset.mem_powersetCard.mp hs).2
    let E := {h : Hash n k // ¬ Set.InjOn h (↑s)}
    have he : Fintype.card E ≤ b := by
      change Fintype.card {h : Hash n k // ¬ Set.InjOn h (↑s)} ≤ _
      rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.sub_le_sub_left (countSeparating s hsc) _
    let enc (v : ↥(bad s)) (j : Fin L) : E := ⟨v.val j, (Finset.mem_filter.mp v.property).2 j⟩
    have hi : Function.Injective enc := by
      intro v w h
      apply Subtype.ext
      funext j
      exact congrArg Subtype.val (congrFun h j)
    calc (bad s).card ≤ Fintype.card (Fin L → E) := by
           simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc hi
         _ ≤ b^L := by simp only [Fintype.card_fun, Fintype.card_fin]; gcongr
  have ht : (sets.biUnion bad).card < (Finset.univ : Finset (Fin L → Hash n k)).card := by
    calc
      _ ≤ ∑ s ∈ sets, (bad s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ sets, b^L := Finset.sum_le_sum hbad
      _ = sets.card * b^L := by simp
      _ ≤ 2^B * b^L := Nat.mul_le_mul_right _ hsets
      _ < a^L := failureBound hg hga (by positivity : 0 < 3^k) hcover B
      _ = _ := by simp [a, Hash]
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  refine ⟨Finset.univ.image v, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [L,K,B,Nat.mul_assoc])
  · intro s hs
    obtain ⟨t,hst,htc⟩ := Finset.exists_superset_card_eq hs (by simpa using hkn)
    have htmem : t ∈ sets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htc⟩
    have hnmem : v ∉ bad t := fun h => hv (Finset.mem_biUnion.mpr ⟨t,htmem,h⟩)
    classical
    have hj : ∃ j, Set.InjOn (v j) (↑t) := by
      by_contra! hh
      exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    obtain ⟨j,hj⟩ := hj
    exact ⟨v j,Finset.mem_image_of_mem _ (Finset.mem_univ _),hj.mono hst⟩

private lemma batchWeighted {α : Type} [DecidableEq α] (s : Finset α) (c : List Gate)
    (cost : α → ℕ) (P : List Gate → α → Prop)
    (liftP : ∀ {d b l i}, P d i → Grows false d b l → P b i)
    (one : ∀ i ∈ s, ∀ d l, Grows false c d l → ∃ e, Grows false d e (cost i) ∧ P e i) :
    ∃ e, Grows false c e (∑ i ∈ s, cost i) ∧ ∀ i ∈ s, P e i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hp⟩ := ih (fun i hi => one i (Finset.mem_insert_of_mem hi))
    obtain ⟨e,he,hq⟩ := one a (Finset.mem_insert_self ..) d _ hd
    refine ⟨e,compose hd he (by simp [ha,Nat.add_comm]),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hq
    · exact liftP (hp i hi) he

private lemma manyAnd {α m} {I : α → Fin m → Bool} {β : Type} [DecidableEq β]
    (s : Finset β) (f : β → α → Bool) (c : List Gate) (one : Read I c (fun _ => true))
    (hf : ∀ j ∈ s, Read I c (f j)) :
    ∃ d, Grows false c d s.card ∧ Read I d (fun x => decide (∀ j ∈ s, f j x = true)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨c,idle c _,by simpa using one⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd,hh⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    obtain ⟨e,he,h⟩ := andGate (t := false) ((hf a (Finset.mem_insert_self ..)).lift hd) hh
    refine ⟨e,compose hd he (by simp [ha]),?_⟩
    convert h using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp

private def weight {n} (s : Finset (Fin n)) (x : X n) := (s.filter (fun i => x i = true)).card

private lemma thresholds {n} (s : Finset (Fin n)) (e : ℕ) (c : List Gate)
    (one : Read (ident n) c (fun _ => true)) :
    ∃ d, Grows false c d (s.card*((e+1)*2)) ∧
      ∀ j ≤ e, Read (ident n) d (fun x => decide (j ≤ weight s x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨c,idle c _,?_⟩
    intro j _
    cases j with
    | zero => simpa [weight] using one
    | succ j => simpa [weight] using zeroRead (ident n) c
  | @insert a s ha ih =>
    obtain ⟨d,hd,row⟩ := ih
    obtain ⟨v,hv,hr⟩ := batch (t := false) (Finset.range (e+1)) d 2
      (fun v j => Read (ident n) v (fun x => decide (j ≤ weight (insert a s) x)))
      (fun h hv => h.lift hv) (fun j hj v _ hv => by
        have hj' : j ≤ e := by simpa [Nat.lt_succ_iff] using hj
        cases j with
        | zero => exact ⟨v,idle v _,by simpa using (one.lift hd).lift hv⟩
        | succ j =>
          obtain ⟨u,hu,ha'⟩ := andGate (t := false) (inWire v a) ((row j (by omega)).lift hv)
          obtain ⟨w,hw,hb⟩ := orGate (t := false) (((row (j+1) hj').lift hv).lift hu) ha'
          refine ⟨w,compose hu hw (by decide),?_⟩
          convert hb using 1
          funext x
          have hnot : a ∉ s.filter (fun i => x i = true) := fun h => ha (Finset.mem_filter.mp h).1
          have wstep : weight (insert a s) x = (if x a then weight s x + 1 else weight s x) := by
            cases hx : x a <;> simp [weight,Finset.filter_insert,hx,hnot]
          rw [wstep]
          apply Bool.eq_iff_iff.mpr
          cases hx : x a <;> simp
          omega)
    refine ⟨v,compose hd hv (by simp [ha,Nat.add_mul]),?_⟩
    intro j hj
    exact hr j (Finset.mem_range.mpr (by omega))

private def outerBit {n} (F : Finset (Fin n)) (e : ℕ) (x : X n) (i : Fin n) :=
  decide (e ≤ weight (Fᶜ.erase i) x)

private lemma outerBuild {n} (F : Finset (Fin n)) (e : ℕ) (c : List Gate)
    (one : Read (ident n) c (fun _ => true)) :
    ∃ d, Grows false c d (2*n*n*(e+1)) ∧
      ∀ i, Read (ident n) d (fun x => outerBit F e x i) := by
  classical
  obtain ⟨d,hd,hr⟩ := batch (t := false) (Finset.univ : Finset (Fin n)) c (n*((e+1)*2))
    (fun d i => Read (ident n) d (fun x => outerBit F e x i)) (fun h he => h.lift he)
    (fun i _ v _ hv => by
      obtain ⟨u,hu,hh⟩ := thresholds (Fᶜ.erase i) e v (one.lift hv)
      have hcard : (Fᶜ.erase i).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      exact ⟨u,compose hu (idle u 0) (by simpa using Nat.mul_le_mul_right ((e+1)*2) hcard),hh e le_rfl⟩)
  exact ⟨d,compose hd (idle d 0) (by simp; ring_nf; rfl), fun i => hr i (Finset.mem_univ _)⟩

private lemma outerExact {n} {F : Finset (Fin n)} {e} {x : X n} (hw : weight Fᶜ x = e)
    (i : Fin n) (hi : i ∉ F) : outerBit F e x i = !x i := by
  classical
  have hset : ((Fᶜ.erase i).filter (fun j => x j = true)) =
      (Fᶜ.filter (fun j => x j = true)).erase i := by ext j; simp; tauto
  cases hxi : x i with
  | false =>
    have hx : i ∉ Fᶜ.filter (fun j => x j = true) := by simp [hxi]
    simp [outerBit,weight,hset,Finset.erase_eq_of_notMem hx, ← hw,weight]
  | true =>
    have hx : i ∈ Fᶜ.filter (fun j => x j = true) := by simp [hi,hxi]
    have hh := Finset.card_erase_add_one hx
    simp only [weight] at hw
    simp [outerBit,weight,hset]
    omega

private def anyBit {n} (s : Finset (Fin n)) (x : X n) :=
  decide (∃ j ∈ s, x j = true)

private lemma otherOrs {n} (s : Finset (Fin n)) (acc : X n → Bool) (c : List Gate)
    (hacc : Read (ident n) c acc) :
    ∃ d, Grows false c d (3*s.card) ∧ Read (ident n) d (anyBit s) ∧
      ∀ i ∈ s, Read (ident n) d (fun x => acc x || anyBit (s.erase i) x) := by
  classical
  induction s using Finset.induction_on generalizing c acc with
  | empty => exact ⟨c,idle c _,by change Read (ident n) c (fun x : X n => decide (∃ j ∈ (∅ : Finset (Fin n)), x j = true)); simpa using zeroRead (ident n) c,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨p,hp,hprefix⟩ := orGate (t := false) hacc (inWire c a)
    obtain ⟨q,hq,htail,hothers⟩ := ih _ _ hprefix
    obtain ⟨r,hr,hfirst⟩ := orGate (t := false) ((hacc.lift hp).lift hq) htail
    obtain ⟨d,hd,hall⟩ := orGate (t := false) (inWire r a) (htail.lift hr)
    refine ⟨d,compose hp (compose hq (compose hr hd (le_refl _)) (le_refl _))
      (by simp [ha,Nat.mul_add]; omega),?_,?_⟩
    · convert hall using 1
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [anyBit]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [Finset.erase_insert ha] using hfirst.lift hd
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        convert ((hothers i hi).lift hr).lift hd using 1
        funext x
        apply Bool.eq_iff_iff.mpr
        simp [anyBit,or_assoc]
        grind

private def otherBit {n k} (F : Finset (Fin n)) (h : Fin n → Fin k) (x : X n) (i : Fin n) :=
  anyBit ((F.filter (fun j => h j = h i)).erase i) x

private lemma otherSpec {n k} {F : Finset (Fin n)} {h : Fin n → Fin k} {i : Fin n} {x : X n} :
    otherBit F h x i = true ↔ ∃ j ∈ F, j ≠ i ∧ h j = h i ∧ x j = true := by
  simp only [otherBit,anyBit,decide_eq_true_eq,Finset.mem_erase,Finset.mem_filter]
  grind

private lemma groupsBuild {n k} (F : Finset (Fin n)) (h : Fin n → Fin k) (c : List Gate) :
    ∃ d, Grows false c d (3*n) ∧
      ∀ i ∈ F, Read (ident n) d (fun x => otherBit F h x i) := by
  classical
  let fiber (a : Fin k) := F.filter (fun i => h i = a)
  obtain ⟨d,hd,hr⟩ := batchWeighted Finset.univ c (fun a => 3*(fiber a).card)
    (fun d a => ∀ i ∈ fiber a, Read (ident n) d (fun x => anyBit ((fiber a).erase i) x))
    (fun h he i hi => (h i hi).lift he) (fun a _ v _ _ => by
      obtain ⟨u,hu,_,ho⟩ := otherOrs (fiber a) (fun _ => false) v (zeroRead (ident n) v)
      exact ⟨u,hu,fun i hi => by simpa using ho i hi⟩)
  have hsum : ∑ a : Fin k, (fiber a).card = F.card := by
    simpa [fiber] using Finset.sum_card_fiberwise_eq_card_filter F Finset.univ h
  have hcard : F.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨d,compose hd (idle d 0) (by rw [← Finset.mul_sum,hsum]; omega),?_⟩
  intro i hi
  exact hr (h i) (Finset.mem_univ _) i (Finset.mem_filter.mpr ⟨hi,rfl⟩)

private def loRail {n k} (F : Finset (Fin n)) (h : Fin n → Fin k) (K : Finset (Fin k))
    (x : X n) (i : Fin n) := if i ∈ F ∧ h i ∉ K then false else x i

private def hiRail {n k} (F : Finset (Fin n)) (e : ℕ) (h : Fin n → Fin k)
    (K : Finset (Fin k)) (x : X n) (i : Fin n) :=
  if i ∈ F then (if h i ∈ K then otherBit F h x i else true) else outerBit F e x i

private def response {n k} (D : Circuit) (F : Finset (Fin n)) (e : ℕ)
    (h : Fin n → Fin k) (K : Finset (Fin k)) (x : X n) :=
  D.eval (List.ofFn (loRail F h K x) ++ List.ofFn (hiRail F e h K x))

private noncomputable def someResponse {n k} (D : Circuit) (F : Finset (Fin n)) (e : ℕ)
    (h : Fin n → Fin k) (x : X n) : Bool := by
  classical
  exact decide (∃ K : Finset (Fin k), response D F e h K x = true)

private noncomputable def allResponse {n k} (D : Circuit) (F : Finset (Fin n)) (e : ℕ)
    (H : Finset (Fin n → Fin k)) (x : X n) : Bool := by
  classical
  exact decide (∀ h ∈ H, someResponse D F e h x = true)

private lemma agrees {n k e} {D : Circuit} {F : Finset (Fin n)} {f : X n → Bool}
    (inc : ∀ x y : X n, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (hm : MetaComplexity.Monotone2 D)
    (hd : ∀ y : X n, D.eval (List.ofFn y ++ List.ofFn (fun i => !y i)) = f y)
    (H : Finset (Fin n → Fin k))
    (separates : ∀ s : Finset (Fin n), s.card ≤ k → ∃ h ∈ H, Set.InjOn h (↑s))
    (x : X n) (hwo : weight Fᶜ x = e) (hwi : weight F x ≤ k) :
    allResponse D F e H x = f x := by
  classical
  let s := F.filter (fun i => x i = true)
  apply Bool.eq_iff_iff.mpr
  simp only [allResponse, someResponse, decide_eq_true_eq]
  constructor
  · intro successes
    obtain ⟨h,hh,hinj⟩ := separates s hwi
    obtain ⟨K,hK⟩ := successes h hh
    let y := loRail F h K x
    have yle : ∀ i, y i = true → x i = true := by
      intro i
      by_cases hcond : i ∈ F ∧ h i ∉ K <;> simp [y,loRail,hcond]
    have neg : ∀ i, hiRail F e h K x i ≤ !y i := by
      intro i
      by_cases hi : i ∈ F
      · by_cases hc : h i ∈ K
        · simp only [hiRail,hi,hc,ite_true,y,loRail,not_true_eq_false,and_false,ite_false]
          apply Bool.le_iff_imp.mpr
          intro hz
          obtain ⟨j,hj,hji,hclass,hxj⟩ := otherSpec.mp hz
          cases hxi : x i with
          | false => rfl
          | true =>
            have heq := hinj (Finset.mem_filter.mpr ⟨hj,hxj⟩ : j ∈ s)
              (Finset.mem_filter.mpr ⟨hi,hxi⟩ : i ∈ s) hclass
            exact (hji heq).elim
        · simp [hiRail,loRail,y,hi,hc]
      · simp [hiRail,loRail,y,hi,outerExact hwo i hi]
    have bound := evalMono D hm (List.rel_append (inputs (fun i => le_refl (y i))) (inputs neg))
    have hy : f y = true := by
      rw [← hd]
      exact Bool.le_iff_imp.mp bound hK
    exact inc y x yle hy
  · intro hfx h _
    let K := s.image h
    refine ⟨K,?_⟩
    have pos : ∀ i, x i ≤ loRail F h K x i := by
      intro i
      apply Bool.le_iff_imp.mpr
      intro hxi
      by_cases hi : i ∈ F
      · have hc : h i ∈ K := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hxi⟩)
        simp [loRail,hi,hc,hxi]
      · simp [loRail,hi,hxi]
    have neg : ∀ i, (!x i) ≤ hiRail F e h K x i := by
      intro i
      by_cases hi : i ∈ F
      · by_cases hc : h i ∈ K
        · simp only [hiRail,hi,hc,ite_true]
          apply Bool.le_iff_imp.mpr
          intro zn
          obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hc
          obtain ⟨hjF,hxj⟩ := Finset.mem_filter.mp hj
          apply otherSpec.mpr
          refine ⟨j,hjF,?_,hji,hxj⟩
          rintro rfl
          simp [hxj] at zn
        · simp [hiRail,hi,hc]
      · simp [hiRail,hi,outerExact hwo i hi]
    have bound := evalMono D hm (List.rel_append (inputs pos) (inputs neg))
    exact Bool.le_iff_imp.mp bound ((hd x).trans hfx)

private lemma buildColoring {n k e S} {D : Circuit} (hm : MetaComplexity.Monotone2 D)
    (hs : D.size ≤ S) (F : Finset (Fin n)) (h : Fin n → Fin k) (c : List Gate)
    (one : Read (ident n) c (fun _ => true))
    (outer : ∀ i, Read (ident n) c (fun x => outerBit F e x i)) :
    ∃ d, Grows false c d (2^k*(S+1)+3*n) ∧ Read (ident n) d (someResponse D F e h) := by
  classical
  obtain ⟨v,hv,other⟩ := groupsBuild F h c
  let masks := (Finset.univ : Finset (Finset (Fin k)))
  have maskCount : masks.card = 2^k := by simp [masks]
  obtain ⟨w,hw,hr⟩ := batch (t := false) masks v S
    (fun u K => Read (ident n) u (response D F e h K)) (fun hh hq => hh.lift hq)
    (fun K _ u _ hu => by
      have pos (i) : Read (ident n) u (fun x => loRail F h K x i) := by
        by_cases hi : i ∈ F ∧ h i ∉ K
        · simpa [loRail,hi] using zeroRead (ident n) u
        · simpa [loRail,hi] using inWire u i
      have neg (i) : Read (ident n) u (fun x => hiRail F e h K x i) := by
        by_cases hi : i ∈ F
        · by_cases hc : h i ∈ K
          · simpa [hiRail,hi,hc] using (other i hi).lift hu
          · simpa [hiRail,hi,hc] using (one.lift hv).lift hu
        · simpa [hiRail,hi] using ((outer i).lift hv).lift hu
      obtain ⟨q,hq,out⟩ := sim (ident n) D.gates (monoOk.mpr hm) u
        (fun x => List.ofFn (loRail F h K x) ++ List.ofFn (hiRail F e h K x)) (n+n)
        (by simp) (concatReads _ _ pos neg)
      exact ⟨q,compose hq (idle q 0) (by simpa [Circuit.size] using hs),out D.output⟩)
  obtain ⟨u,hu,out⟩ := manyOr (t := false) masks (response D F e h) w hr
  refine ⟨u,compose hv (compose hw hu (le_refl _)) (by rw [maskCount]; simp [Nat.mul_add]; omega),?_⟩
  convert out using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [someResponse,masks]

private lemma buildFamily {n k e S} {D : Circuit} (hm : MetaComplexity.Monotone2 D)
    (hs : D.size ≤ S) (F : Finset (Fin n)) (H : Finset (Fin n → Fin k)) :
    ∃ d, Grows false [] d (H.card*(2^k*(S+1)+3*n+1) + 2*n*n*(e+1) + 1) ∧
      Read (ident n) d (allResponse D F e H) := by
  classical
  obtain ⟨c,hc,one⟩ := trueGate (t := false) (ident n) []
  obtain ⟨u,hu,outer⟩ := outerBuild F e c one
  obtain ⟨v,hv,hh⟩ := batch (t := false) H u (2^k*(S+1)+3*n)
    (fun v h => Read (ident n) v (someResponse D F e h)) (fun h he => h.lift he)
    (fun h _ d _ hd => buildColoring hm hs F h d ((one.lift hu).lift hd) (fun i => (outer i).lift hd))
  obtain ⟨d,hd,final⟩ := manyAnd H (someResponse D F e) v ((one.lift hu).lift hv) hh
  refine ⟨d,compose hc (compose hu (compose hv hd (le_refl _)) (le_refl _))
    (by rw [Nat.mul_add H.card _ 1, Nat.mul_one]; omega),?_⟩
  convert final using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [allResponse]

end PEqualNP.Outside.L_clb_885

theorem PEqualNP.Outside.L_clb_885 : (∀ (n e k S : ℕ) (F : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
  (D : PEqualNP.CircuitLowerBounds.Circuit),
  1 ≤ k →
  (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
  PEqualNP.MetaComplexity.Monotone2 D → D.size ≤ S →
  (∀ y : Fin n → Bool, D.eval (List.ofFn y ++ List.ofFn (fun i : Fin n => !y i)) = f y) →
  ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧
    M.size ≤ (3 ^ k * k * Nat.clog 2 n + 1) * (2 ^ k * (S + 1) + 3 * n + 1) + 2 * n * n * (e + 1) + 2 ∧
    ∀ x : Fin n → Bool,
      (Finset.univ.filter (fun i : Fin n => i ∉ F ∧ x i = true)).card = e →
      (Finset.univ.filter (fun i : Fin n => i ∈ F ∧ x i = true)).card ≤ k →
      M.eval (List.ofFn x) = f x) := by
  open L_clb_885 in
  intro n e k S F f D hk inc hm hs hd
  obtain ⟨H,hH,separates⟩ := existsHashes n k hk
  obtain ⟨d,hgrow,j,hj⟩ := buildFamily (e := e) hm hs F H
  obtain ⟨g,heq,hok,hlen⟩ := hgrow
  simp only [List.nil_append] at heq
  subst g
  refine ⟨⟨d,j⟩,monoOk.mp hok,?_,?_⟩
  · apply hlen.trans
    have hmul := Nat.mul_le_mul_right (2^k*(S+1)+3*n+1) hH
    omega
  · intro x hwo hwi
    change (run d (List.ofFn (ident n x))).getD j false = _
    rw [hj]
    have count (A : Finset (Fin n)) : weight A x =
        (Finset.univ.filter (fun i => i ∈ A ∧ x i = true)).card := by
      apply congrArg Finset.card
      ext i
      simp
    apply agrees inc hm hd H separates x
    · rw [count]
      simpa using hwo
    · rw [count]
      exact hwi
