import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2269_aux

open PEqualNP.CircuitLowerBounds

private abbrev Menu (k n : ℕ) := Fin k → Finset (Fin n)
private abbrev Tuple (k n : ℕ) := Fin k → Fin n
private abbrev contained {k n : ℕ} (x y : Menu k n) := ∀ i, x i ⊆ y i

private noncomputable def live {k n : ℕ} (x : Menu k n) : Finset (Tuple k n) := by
  classical
  exact Finset.univ.filter (fun a => ∀ i, a i ∈ x i)

private theorem mem_live {k n : ℕ} (x : Menu k n) (a : Tuple k n) :
    a ∈ live x ↔ ∀ i, a i ∈ x i := by simp [live]

private theorem live_nonempty {k n : ℕ} (x : Menu k n) (h : ∀ i, (x i).Nonempty) :
    (live x).Nonempty := by
  classical
  exact ⟨fun i => Classical.choose (h i),(mem_live _ _).mpr (fun i => Classical.choose_spec (h i))⟩

private theorem blocks {I : Type} [DecidableEq I] (S : Finset I) (t b : ℕ) (h : t*b ≤ S.card) :
    ∃ f : Fin t → Finset I, (∀ i, f i ⊆ S ∧ (f i).card = b) ∧
      ∀ i j, i ≠ j → Disjoint (f i) (f j) := by
  classical
  obtain ⟨U,hU,hc⟩ := Finset.exists_subset_card_eq h
  let e : Fin t × Fin b ≃ ↥U := Fintype.equivOfCardEq (by simp [hc])
  let g (i : Fin t) (j : Fin b) := (e (i,j)).val
  let f (i : Fin t) := Finset.univ.image (g i)
  refine ⟨f,?_,?_⟩
  · intro i
    constructor
    · intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact hU (e (i,j)).property
    · have hi : Function.Injective (g i) := fun j l he =>
        congrArg Prod.snd (e.injective (Subtype.ext he))
      change (Finset.univ.image (g i)).card = b
      rw [Finset.card_image_of_injective _ hi]
      simp
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hi
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hj
    exact hij (congrArg Prod.fst (e.injective (Subtype.ext (hz.trans hl.symm))))

private theorem shrink {k n t w m : ℕ} (ht : 0 < t) (z : Fin k) (x : Menu k n)
    (F : Finset (Tuple k n)) (hw : F.card ≤ w) (hx : ∀ i ≠ z, t^(m+1) ≤ (x i).card) :
    ∃ y : Menu k n, contained y x ∧ (∀ i ≠ z, t^m ≤ (y i).card) ∧
      t^(k-1)*(x z).card ≤ t^(k-1)*(y z).card+w ∧ Disjoint F (live y) := by
  classical
  let bank := (Finset.univ : Finset (Fin k)).erase z
  let I := ↥bank
  let Q := I → Fin t
  let R := t^(k-1)
  have hQ : Fintype.card Q = R := by
    simp only [Q,R,Fintype.card_fun,Fintype.card_fin,I,Fintype.card_coe,bank,
      Finset.card_erase_of_mem (Finset.mem_univ z),Finset.card_univ]
  have hp (i : I) := blocks (x i.val) t (t^m)
    (by rw [← pow_succ']; exact hx _ (Finset.ne_of_mem_erase i.property))
  let part (i : I) := Classical.choose (hp i)
  have spec (i : I) := Classical.choose_spec (hp i)
  let group (q : Q) := F.filter (fun a => ∀ i, a i.val ∈ part i (q i))
  have hG : ((Finset.univ : Finset Q) : Set Q).PairwiseDisjoint group := by
    intro q _ r _ hqr
    apply Finset.disjoint_left.mpr
    intro a ha hb
    apply hqr
    funext i
    by_contra hn
    exact Finset.disjoint_left.mp ((spec i).2 _ _ hn)
      ((Finset.mem_filter.mp ha).2 i) ((Finset.mem_filter.mp hb).2 i)
  have hs : (∑ q : Q, (group q).card) ≤ w := by
    rw [← Finset.card_biUnion hG]
    apply (Finset.card_le_card _).trans hw
    intro a ha
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp hq).1
  haveI : Nonempty Q := ⟨fun _ => ⟨0,ht⟩⟩
  obtain ⟨q,_,hq⟩ := Finset.exists_min_image (Finset.univ : Finset Q) (fun q => (group q).card)
    Finset.univ_nonempty
  have hmin : R*(group q).card ≤ w := calc
    _ = ∑ _r : Q, (group q).card := by simp [hQ]
    _ ≤ _ := (Finset.sum_le_sum (fun r hr => hq r hr)).trans hs
  let kill := (group q).image (fun a => a z)
  let y (i : Fin k) := if hi : i = z then x z \ kill else
    part ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩
      (q ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩)
  have hz : y z = x z \ kill := dite_eq_left rfl
  have hy (i : I) : y i.val = part i (q i) := dite_eq_right (Finset.ne_of_mem_erase i.property)
  refine ⟨y,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i = z
    · rw [hi,hz]
      exact Finset.sdiff_subset
    · let j : I := ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩
      rw [show y i = _ from hy j]
      exact ((spec j).1 (q j)).1
  · intro i hi
    let j : I := ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩
    rw [show y i = _ from hy j,((spec j).1 (q j)).2]
  · have hk : R*kill.card ≤ w := (Nat.mul_le_mul_left R Finset.card_image_le).trans hmin
    calc
      _ ≤ R*((y z).card+kill.card) := Nat.mul_le_mul_left _
        (by rw [hz]; exact Finset.card_le_card_sdiff_add_card)
      _ = R*(y z).card+R*kill.card := Nat.mul_add ..
      _ ≤ _ := Nat.add_le_add_left hk _
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    have hy' := (mem_live y a).mp hb
    have hq' : a ∈ group q := Finset.mem_filter.mpr ⟨ha,fun i => by simpa only [hy i] using hy' i.val⟩
    have hk : a z ∈ kill := Finset.mem_image.mpr ⟨a,hq',rfl⟩
    exact (Finset.mem_sdiff.mp (hz ▸ hy' z)).2 hk

private theorem menus_chain {k n t w : ℕ} (ht : 0 < t) (z : Fin k)
    (W : Menu k n → Finset (Tuple k n)) (hw : ∀ x, (W x).card ≤ w)
    (hs : ∀ x, W x ⊆ live x) (hn : ∀ x, (live x).Nonempty → (W x).Nonempty)
    (l : ℕ) (x : Menu k n) (hx : l*w < t^(k-1)*(x z).card)
    (hp : ∀ i ≠ z, t^l ≤ (x i).card) :
    ∃ f : ℕ → Menu k n, f 0 = x ∧
      (∀ j < l, contained (f (j+1)) (f j) ∧ Disjoint (W (f j)) (live (f (j+1)))) ∧
      ∀ j ≤ l, (W (f j)).Nonempty := by
  have hInitial : (W x).Nonempty := by
    apply hn
    apply live_nonempty
    intro i
    apply Finset.card_pos.mp
    by_cases hi : i = z
    · subst i
      by_contra! hc
      rw [show (x z).card = 0 by omega,mul_zero] at hx
      omega
    · exact (Nat.pow_pos ht).trans_le (hp i hi)
  induction l generalizing x with
  | zero => exact ⟨fun _ => x,rfl,by omega,fun _ _ => hInitial⟩
  | succ l ih =>
    obtain ⟨y,hy,hyPow,hyCard,hyW⟩ := shrink ht z x (W x) (hw x) hp
    have hyFirst : l*w < t^(k-1)*(y z).card := by
      rw [Nat.add_mul,one_mul] at hx
      omega
    have hyN : (live y).Nonempty := by
      apply live_nonempty
      intro i
      apply Finset.card_pos.mp
      by_cases hi : i = z
      · subst i
        by_contra! hc
        rw [show (y z).card = 0 by omega,mul_zero] at hyFirst
        omega
      · exact (Nat.pow_pos ht).trans_le (hyPow i hi)
    obtain ⟨g,hg,hstep,hnon⟩ := ih y hyFirst hyPow (hn y hyN)
    let f : ℕ → Menu k n
      | 0 => x
      | m+1 => g m
    refine ⟨f,rfl,?_,?_⟩
    · intro j hj
      cases j with
      | zero =>
        change contained (g 0) x ∧ Disjoint (W x) (live (g 0))
        rw [hg]
        exact ⟨hy,hyW⟩
      | succ i => exact hstep i (by omega)
    · intro j hj
      cases j with
      | zero => exact hInitial
      | succ i => exact hnon i (by omega)

private abbrev Memory := ℕ → Bool

private def partial_exec {I : Type} (g : Gate) (s : I → Memory) (wire : ℕ) (j : I) : Memory :=
  fun i => if i = wire then g.op.eval (g.inputs.map (s j)) else s j i

private def increasing {k n : ℕ} (f : ℕ → Menu k n) (l : ℕ) :=
  ∀ j < l, contained (f (j+1)) (f j)

private def ordered (l : ℕ) (s : ℕ → Memory) (a b : Fin (l+1)) :=
  ∀ i : ℕ, s b.val i = true → s a.val i = true

private def block_ok (l : ℕ) (s : ℕ → Memory) (f : Fin (l+1) → Nat) :=
  ∀ a b : Fin (l+1), a.val ≤ b.val → f a = f b → ordered l s a b

private noncomputable def nots (g : List Gate) : ℕ :=
  (g.filter (fun g => @decide (g.op = GateOp.not) (Classical.propDecidable _))).length

private theorem gate_mono (g : Gate) (h : g.op = .and ∨ g.op = .or) (u v : Memory)
    (hm : ∀ i, v i = true → u i = true) :
    g.op.eval (g.inputs.map v) = true → g.op.eval (g.inputs.map u) = true := by
  rcases h with h | h
  · simp only [h,GateOp.eval,List.all_eq_true,List.mem_map]
    intro hh y hy
    obtain ⟨i,hi,rfl⟩ := hy
    exact hm i (hh (v i) ⟨i,hi,rfl⟩)
  · simp only [h,GateOp.eval,List.any_eq_true,List.mem_map]
    rintro ⟨_,⟨i,hi,rfl⟩,hv⟩
    exact ⟨u i,⟨i,hi,rfl⟩,hm i hv⟩

private theorem assign_tree (l base : ℕ) (g : List Gate)
    (good : ∀ q ∈ g, q.op = .and ∨ q.op = .or ∨ q.op = .not)
    (s : ℕ → Memory) (f : Fin (l+1) → Nat) (m : ℕ)
    (hm : ∀ a, f a < m) (hf : block_ok l s f)
    (run : List Gate → ℕ → (ℕ → Memory) → ℕ → Memory)
    (rnil : ∀ w u, run [] w u = u)
    (rcons : ∀ q qs w u, run (q::qs) w u = run qs (w+1) (partial_exec q u w)) :
    ∃ F : Fin (l+1) → Nat, (∀ a, F a < m*2^nots g) ∧ block_ok l (run g base s) F := by
  classical
  induction g generalizing base s f m with
  | nil => simpa [rnil,nots] using (show ∃ F : Fin (l+1) → ℕ, (∀ a, F a < m) ∧ block_ok l s F from ⟨f,hm,hf⟩)
  | cons q qs ih =>
    have hq := good q (by simp)
    have hqs : ∀ q ∈ qs, q.op = .and ∨ q.op = .or ∨ q.op = .not :=
      fun q h => good q (List.mem_cons_of_mem _ h)
    rw [rcons]
    by_cases hn : q.op = .not
    · let div (a : Fin (l+1)) := if partial_exec q s base a.val base then 1 else 0
      let F (a : Fin (l+1)) := 2*f a + div a
      have hdiv (a : Fin (l+1)) : div a ≤ 1 := by simp [div]; split <;> decide
      have hF (a : Fin (l+1)) : F a < m*2 := by
        have h := hm a
        have d := hdiv a
        dsimp [F]
        omega
      have hBlock : block_ok l (partial_exec q s base) F := by
        intro a b hab he i hi
        have hda := hdiv a
        have hdb := hdiv b
        dsimp [F] at he
        have hd : div a = div b := by omega
        have hOld : f a = f b := by omega
        by_cases hi' : i = base
        · subst i
          by_cases h : partial_exec q s base a.val base = true
          · exact h
          · simp [div,hi,h] at hd
        · have hh : s b.val i = true := by simpa only [partial_exec,ite_eq_right hi'] using hi
          simpa only [partial_exec,ite_eq_right hi'] using hf a b hab hOld i hh
      obtain ⟨G,hG,ho⟩ := ih (base+1) hqs (partial_exec q s base) F (m*2) hF hBlock
      have he : nots (q::qs) = 1+nots qs := by simp [nots,hn,Nat.add_comm]
      refine ⟨G,?_,ho⟩
      simpa only [he,pow_add,pow_one,Nat.mul_assoc] using hG
    · have hBlock : block_ok l (partial_exec q s base) f := by
        intro a b hab he i hi
        by_cases hi' : i = base
        · subst i
          simp only [partial_exec,ite_eq_left rfl] at hi ⊢
          exact gate_mono q (hq.elim Or.inl (fun hh => Or.inr (hh.resolve_right hn))) _ _
            (hf a b hab he) hi
        · have hh : s b.val i = true := by simpa only [partial_exec,ite_eq_right hi'] using hi
          simpa only [partial_exec,ite_eq_right hi'] using hf a b hab he i hh
      have h := ih (base+1) hqs (partial_exec q s base) f m hm hBlock
      have he : nots (q::qs) = nots qs := by simp [nots,hn]
      exact he.symm ▸ h

private def run (g : List Gate) (base : ℕ) (s : ℕ → Memory) : ℕ → Memory :=
  match g with
  | [] => s
  | q::qs => run qs (base+1) (partial_exec q s base)

private def raw {k n : ℕ} (x : Menu k n) : List Bool :=
  (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]

private def get (x : List Bool) : Memory := fun i => x.getD i false

private theorem get_extend (x : List Bool) (b : Bool) (i : ℕ) :
    get (x++[b]) i = (if i = x.length then b else get x i) := by
  by_cases hj : i < x.length
  · rw [get,List.getD_append _ _ _ _ hj,ite_eq_right (by omega)]
    rfl
  · by_cases h : i = x.length
    · subst i
      simp [get,List.getD_eq_getElem?_getD,List.getElem?_append_right]
    · have hi : x.length+1 ≤ i := by omega
      rw [ite_eq_right h]
      have hc : i ≥ (x ++ [b]).length := by simp; omega
      have hd : i ≥ x.length := by omega
      simp [get,List.getD_eq_getElem?_getD,List.getElem?_eq_none hc,List.getElem?_eq_none hd]

private theorem run_wires (g : List Gate) (base : ℕ) (X : ℕ → List Bool)
    (hX : ∀ j, (X j).length = base) :
    run g base (fun j => get (X j)) = fun j => get ((Circuit.mk g 0).wires (X j)) := by
  induction g generalizing base X with
  | nil => rfl
  | cons q qs ih =>
    let X' (j : ℕ) := X j ++ [q.op.eval (q.inputs.map (get (X j)))]
    have hx : ∀ j, (X' j).length = base+1 := by simp [X',hX]
    have he : partial_exec q (fun j => get (X j)) base = fun j => get (X' j) := by
      funext j i
      simp only [partial_exec,X',get_extend,hX]
    change run qs (base+1) (partial_exec q (fun j => get (X j)) base) = _
    rw [he,ih _ X' hx]
    rfl

private theorem raw_len {k n : ℕ} (x : Menu k n) : (raw x).length = k*n+2 := by
  unfold raw
  rw [List.length_append,List.length_flatten]
  simp [List.map_ofFn,List.sum_ofFn]

private def dominates (x y : List Bool) := ∀ i, get y i = true → get x i = true

private theorem dominate_append (x x' y y' : List Bool) (h : x.length = y.length)
    (h₀ : dominates x y) (h₁ : dominates x' y') :
    dominates (x++x') (y++y') := by
  intro i hi
  by_cases he : i < x.length
  · have hy : i < y.length := h ▸ he
    unfold get at hi ⊢
    rw [List.getD_append _ _ _ _ hy] at hi
    rw [List.getD_append _ _ _ _ he]
    exact h₀ i hi
  · have hx : x.length ≤ i := by omega
    have hy : y.length ≤ i := h ▸ hx
    simp only [get,List.getD_eq_getElem?_getD] at hi ⊢
    rw [List.getElem?_append_right hy,← h] at hi
    rw [List.getElem?_append_right hx]
    exact h₁ (i-x.length) hi

private theorem dominate_fn {n : ℕ} (x y : Fin n → Bool)
    (h : ∀ i, y i = true → x i = true) : dominates (List.ofFn x) (List.ofFn y) := by
  intro i hi
  by_cases he : i < n
  · rw [get,List.getD_eq_getElem _ _ (by simpa using he),List.getElem_ofFn] at hi ⊢
    exact h ⟨i,he⟩ hi
  · have hlen : (List.ofFn y).length ≤ i := by simp; omega
    simp [get,List.getD_eq_getElem?_getD,List.getElem?_eq_none hlen] at hi

private theorem flat_len {I : Type} {k n : ℕ} (f : Fin k → Fin n → I) :
    ((List.ofFn (fun j => List.ofFn (f j))).flatten).length = k*n := by
  rw [List.length_flatten]
  simp [List.map_ofFn,List.sum_ofFn]

private theorem dominate_flat {k n : ℕ} (x y : Fin k → Fin n → Bool)
    (h : ∀ i j, y i j = true → x i j = true) :
    dominates (List.ofFn (fun j => List.ofFn (x j))).flatten
      (List.ofFn (fun j => List.ofFn (y j))).flatten := by
  induction k with
  | zero => simp [dominates]
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatten_cons,List.flatten_cons]
    exact dominate_append _ _ _ _ (by simp) (dominate_fn _ _ (h 0))
      (ih (fun i => x i.succ) (fun i => y i.succ) (fun i => h i.succ))

private theorem raw_mono {k n : ℕ} (x y : Menu k n) (h : contained y x) :
    dominates (raw x) (raw y) := by
  unfold raw
  refine dominate_append _ _ _ _ (by rw [flat_len,flat_len]) (dominate_flat _ _ ?_) (fun _ h => h)
  intro i j hj
  exact decide_eq_true (h i (of_decide_eq_true hj))

private theorem contained_sub {k n l : ℕ} (f : ℕ → Menu k n) (hf : increasing f l) :
    ∀ {i j}, i ≤ j → j ≤ l → contained (f j) (f i) := by
  intro i j h
  induction h with
  | refl => exact fun _ _ _ h => h
  | @step m hm ih =>
    intro hml d v hv
    exact ih (by omega) d (hf m (by omega) d hv)

private theorem gate_filter (g : List Gate) :
    nots g = PEqualNP.NotBracket.notCount (Circuit.mk g 0) := by
  unfold nots PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro a _
  by_cases h : a.op = .not <;> simp [h]

private theorem spectrum {k n r l : ℕ} (C : Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hR : PEqualNP.NotBracket.notCount C ≤ r)
    (f : ℕ → Menu k n) (hf : increasing f l) :
    ∃ code : Fin (l+1) → Fin (2^r),
      ∀ i j : Fin (l+1), i.val ≤ j.val → code i = code j →
        dominates (C.wires (raw (f i.val))) (C.wires (raw (f j.val))) := by
  let s (j : ℕ) := get (raw (f j))
  have hbase : block_ok l s (fun _ => 0) := by
    intro i j hij _
    exact raw_mono _ _ (contained_sub f hf hij (by have := j.isLt; omega))
  have hgood (g : Gate) (hg : g ∈ C.gates) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
    have h := (hC g hg).1
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using h
  obtain ⟨F,hBound,hF⟩ := assign_tree l (k*n+2) C.gates hgood s (fun _ => 0) 1
    (fun _ => by omega) hbase run (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  have hg : nots C.gates ≤ r := (gate_filter _).trans_le hR
  let code (i : Fin (l+1)) : Fin (2^r) := ⟨F i,(by simpa only [one_mul] using hBound i : F i < 2^nots C.gates).trans_le
    (Nat.pow_le_pow_right (by omega) hg)⟩
  have hx := run_wires C.gates (k*n+2) (fun j => raw (f j)) (fun j => raw_len (f j))
  refine ⟨code,?_⟩
  intro i j hij heq
  have h := hF i j hij (congrArg Fin.val heq)
  unfold block_ok ordered at hF
  change dominates (((Circuit.mk C.gates 0).wires) (raw (f i.val)))
    (((Circuit.mk C.gates 0).wires) (raw (f j.val)))
  change ∀ z, run C.gates (k*n+2) s j.val z = true → run C.gates (k*n+2) s i.val z = true at h
  rw [show s = (fun j => get (raw (f j))) from rfl,hx] at h
  exact h

private theorem down_count {l : ℕ} (f : Fin (l+1) → Fin l)
    (h : ∀ i j : Fin (l+1), i.val < j.val → f i ≠ f j) : False := by
  have hi : Function.Injective f := by
    intro a b he
    rcases lt_trichotomy a.val b.val with hlt | eq | hgt
    · exact (h _ _ hlt he).elim
    · exact Fin.ext eq
    · exact (h _ _ hgt he.symm).elim
  have hbound := Fintype.card_le_of_injective f hi
  simp at hbound

private def reports {k n : ℕ} (C : Circuit) (tap : Tuple k n → Fin (k*n+2+C.size)) (x : Menu k n) :
    Finset (Tuple k n) := by
  classical
  exact Finset.univ.filter (fun a => get (C.wires (raw x)) (tap a).val = true)

private theorem mem_reports {k n : ℕ} (C : Circuit) (tap : Tuple k n → Fin (k*n+2+C.size))
    (x : Menu k n) (a : Tuple k n) :
    a ∈ reports C tap x ↔ get (C.wires (raw x)) (tap a).val = true := by simp [reports]

private theorem lower {k n r t w : ℕ} (hk : 2 ≤ k)
    (htn : t^(2^r) ≤ n) (C : Circuit) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hR : PEqualNP.NotBracket.notCount C ≤ r) (tap : Tuple k n → Fin (k*n+2+C.size))
    (H : ∀ x, reports C tap x ⊆ live x ∧ (reports C tap x).card ≤ w ∧
      ((reports C tap x).Nonempty ↔ (live x).Nonempty)) :
    n*t^(k-1) ≤ 2^r*w := by
  classical
  by_cases he : t = 0
  · subst t
    rw [zero_pow (by omega : k-1 ≠ 0),mul_zero]
    exact Nat.zero_le _
  have ht : 0 < t := Nat.pos_of_ne_zero he
  by_contra! h
  let l := 2^r
  let z : Fin k := ⟨0,by omega⟩
  let U (_ : Fin k) : Finset (Fin n) := Finset.univ
  let W := reports C tap
  have hw : l*w < t^(k-1)*(U z).card := by simpa [l,U,Nat.mul_comm] using h
  have hp (i : Fin k) (_ : i ≠ z) : t^l ≤ (U i).card := by simpa [l,U] using htn
  obtain ⟨f,_,hf,hn⟩ := menus_chain ht z W (fun x => (H x).2.1) (fun x => (H x).1)
    (fun x => (H x).2.2.mpr) l U hw hp
  obtain ⟨g,hg⟩ := spectrum C hC hR f (fun j hj => (hf j hj).1)
  apply down_count g
  intro i j hij heq
  have hle : i.val < l := by have := j.isLt; omega
  obtain ⟨a,hja⟩ := hn j.val (by have := j.isLt; omega)
  have hsub : contained (f j.val) (f (i.val+1)) :=
    contained_sub f (fun q hq => (hf q hq).1) (by omega) (by omega)
  have hwa : a ∈ W (f i.val) :=
    (mem_reports _ _ _ _).mpr (hg i j (by omega) heq _ ((mem_reports _ _ _ _).mp hja))
  have hl : a ∈ live (f (i.val+1)) :=
    (mem_live _ _).mpr (fun d => hsub d ((mem_live _ _).mp ((H (f j.val)).1 hja) d))
  exact Finset.disjoint_left.mp (hf i.val hle).2 hwa hl

end PEqualNP.Outside.L_lib_2269_aux

theorem PEqualNP.Outside.L_lib_2269 :
    ∀ (k n r : Nat), 2 ≤ k → 0 < n →
  let D := Fin k → Fin n
  let M := Fin k → Finset (Fin n)
  let b := k*n+2
  let L := 2^r
  let works := fun (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
    ∃ tap : D → Fin (b+C.size), ∀ x : M,
      let wires := (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
      let live := Finset.univ.filter (fun a : D => ∀ i, a i ∈ x i)
      let W := Finset.univ.filter (fun a : D => (C.wires wires).getD (tap a).val false = true)
      W ⊆ live ∧ W.card ≤ w ∧ (W.Nonempty ↔ live.Nonempty) ∧
        (C.eval wires = true ↔ live.Nonempty)
  ∀ (t w : Nat), t^L ≤ n → ∀ C, works w C → n*t^(k-1) ≤ L*w := by
  intro k n r hk hn D M b L works t w htn C hw
  obtain ⟨hc,_,_,hr,tap,h⟩ := hw
  apply PEqualNP.Outside.L_lib_2269_aux.lower hk htn C hc hr tap
  intro x
  have hl : PEqualNP.Outside.L_lib_2269_aux.live x =
      (Finset.univ.filter (fun a : D => ∀ i, a i ∈ x i)) := by
    ext a
    simp only [PEqualNP.Outside.L_lib_2269_aux.mem_live,Finset.mem_filter,Finset.mem_univ,true_and]
  have hh : PEqualNP.Outside.L_lib_2269_aux.reports C tap x =
      (Finset.univ.filter (fun a : D => (C.wires
       ((List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true])).getD
        (tap a).val false = true)) := by
    ext a
    simp only [PEqualNP.Outside.L_lib_2269_aux.mem_reports,Finset.mem_filter,Finset.mem_univ,true_and,
      PEqualNP.Outside.L_lib_2269_aux.get,PEqualNP.Outside.L_lib_2269_aux.raw]
  rw [hl,hh]
  exact ⟨(h x).1,(h x).2.1,(h x).2.2.1⟩
