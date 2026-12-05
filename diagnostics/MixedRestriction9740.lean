import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9740_partial.Decoder.Restriction
variable {α : Type} [DecidableEq α]
def Admission (F : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
  (F w).card ≤ 1 ∨ (∃ i<w, F w ⊆ F i) ∨
  (w∈O ∧ ∃ a<w, ∃ b<w, F w ⊆ F a ∪ F b)
theorem thinout (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α) (N : ℕ) :
    ∃ R : Finset α, R.card ≤ (O.filter (·<N)).card ∧ z∉R ∧ ∀ i<N, (F i \ R).card ≤ 1 := by
  classical
  induction N with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hz,prior⟩ := ih
    have sub : O.filter (·<n) ⊆ O.filter (·<n+1) :=
      fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,by have := (Finset.mem_filter.mp hi).2;omega⟩
    have keep (small : (F n \ R).card ≤ 1) :
        ∃ R' : Finset α, R'.card ≤ (O.filter (·<n+1)).card ∧ z∉R' ∧ ∀ i<n+1, (F i \ R').card ≤ 1 :=
      ⟨R,hR.trans (Finset.card_le_card sub),hz,fun i hi => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact prior _ hi
        · exact small⟩
    by_cases tiny : (F n \ R).card ≤ 1
    · exact keep tiny
    obtain h0|⟨a,ha,hs⟩|⟨ho,a,ha,b,hb,hu⟩ := h n
    · exact keep ((Finset.card_le_card Finset.sdiff_subset).trans h0)
    · apply keep
      exact (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _))).trans (prior a ha)
    · have all : F n \ R ⊆ (F a \ R) ∪ (F b \ R) := by
        intro i hi
        obtain ⟨good,old⟩ := Finset.mem_sdiff.mp hi
        rcases Finset.mem_union.mp (hu good) with hx|hx
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,old⟩)
      have two : (F n \ R).card ≤ 2 :=
        (Finset.card_le_card all).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (prior a ha) (prior b hb)))
      have ex : ∃ x ∈ F n \ R, x ≠ z := by
        obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge tiny)
        by_cases h : x=z
        · exact ⟨y,hy,fun e => hxy (h.trans e.symm)⟩
        · exact ⟨x,hx,h⟩
      obtain ⟨x,hx,hne⟩ := ex
      have ns : O.filter (·<n+1) = insert n (O.filter (·<n)) := by
        ext i
        simp only [Finset.mem_filter,Finset.mem_insert]
        constructor
        · rintro ⟨hi,lt⟩
          by_cases eq : i=n
          · exact Or.inl eq
          · exact Or.inr ⟨hi,by omega⟩
        · rintro (rfl|⟨hi,lt⟩)
          · exact ⟨ho,by omega⟩
          · exact ⟨hi,by omega⟩
      have card : (O.filter (·<n+1)).card = (O.filter (·<n)).card+1 := by rw [ns];simp
      refine ⟨insert x R, (Finset.card_insert_le ..).trans (by omega), by simpa [hz] using Ne.symm hne, ?_⟩
      intro i hi
      have eq : F i \ insert x R = (F i \ R).erase x := by ext u; simp;tauto
      rw [eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact (Finset.card_le_card (Finset.erase_subset ..)).trans (prior _ hi)
      · rw [Finset.card_erase_of_mem hx];omega

theorem many (F : ℕ → Finset α) (O : Finset ℕ) (h : Admission F O) (z : α)
    (roots : Finset ℕ) (N : ℕ) (before : ∀ i∈roots, i<N) :
    (roots.biUnion F).card ≤ O.card + roots.card := by
  classical
  obtain ⟨R,size,_,tiny⟩:=thinout F O h z N
  have contain : roots.biUnion F ⊆ R ∪ roots.biUnion (fun i=>F i \ R) := by
    intro x hx
    by_cases inR : x∈R
    · exact Finset.mem_union_left _ inR
    · obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_sdiff.mpr ⟨hx,inR⟩⟩)
  have past := size.trans (Finset.card_filter_le ..)
  have sum : (∑i∈roots,(F i \ R).card) ≤ ∑_i∈roots,1 :=
    Finset.sum_le_sum (fun i hi=>tiny i (before i hi))
  have small := (Finset.card_biUnion_le).trans sum
  simp at small
  exact (Finset.card_le_card contain).trans ((Finset.card_union_le ..).trans (Nat.add_le_add past small))

def primitiveGraph (P : ℕ → Finset α) (O : Finset ℕ) := ∀ w,
    (P w).card ≤ 1 ∨ (∃ i < w, P w = P i) ∨
    (w ∈ O ∧ ∃ a < w, ∃ b < w, P w = P a ∪ P b)

def localSupport (P : ℕ → Finset α) (T : Finset α) (w : ℕ) := if P w ⊆ T then P w else ∅
def multi (P : ℕ → Finset α) (O : Finset ℕ) (T : Finset α) :=
  O.filter fun w=>P w ⊆ T ∧ 2≤(P w).card

theorem localRoots (P : ℕ → Finset α) (O : Finset ℕ) (graph : primitiveGraph P O)
    (T : Finset α) (roots : Finset ℕ) (N : ℕ) (z : α) (before : ∀ i∈roots, i<N)
    (inside : ∀ i∈roots, P i ⊆ T) :
    (roots.biUnion P).card ≤ (multi P O T).card + roots.card := by
  classical
  have ok : Admission (localSupport P T) (multi P O T) := by
    intro w
    by_cases here : P w ⊆ T
    · by_cases small : (P w).card≤1
      · exact Or.inl (by simpa [localSupport,here] using small)
      · rcases graph w with base|⟨a,ha,eq⟩|⟨pay,a,ha,b,hb,eq⟩
        · exact False.elim (small base)
        · exact Or.inr (Or.inl ⟨a,ha,by simp [localSupport,eq]⟩)
        · have ap : P a ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_left _ h)
          have bp : P b ⊆ T := fun _ h=>here (eq ▸ Finset.mem_union_right _ h)
          exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨pay,here,by omega⟩,a,ha,b,hb,
            by simp only [localSupport,if_pos here,if_pos ap,if_pos bp]; rw [eq]⟩)
    · exact Or.inl (by simp [localSupport,here])
  have same : roots.biUnion P = roots.biUnion (localSupport P T) := by
    ext x
    simp only [Finset.mem_biUnion]
    exact exists_congr fun i=> and_congr_right (fun hi=>by simp [localSupport,inside i hi])
  rw [same]
  exact many _ _ ok z roots N before


def Black (P : ℕ→Finset α) (R : Finset α) (w : ℕ) := P w⊆R
instance (P : ℕ→Finset α) (R : Finset α) (w : ℕ) : Decidable (Black P R w) :=
  inferInstanceAs (Decidable (P w⊆R))
def boundary (P : ℕ→Finset α) (R : Finset α) (G : Finset ℕ) (l r : ℕ→ℕ) :=
  G.filter (fun w=> ¬Black P R w ∧ (Black P R (l w) ∨ Black P R (r w)))
def rootAt (P : ℕ→Finset α) (R : Finset α) (l r : ℕ→ℕ) (w : ℕ) :=
  if Black P R (l w) then l w else r w

theorem erasedCount (P : ℕ→Finset α) (R : Finset α) (G : Finset ℕ) (l r : ℕ→ℕ)
    (root N : ℕ) (z : α) (bound : ∀w∈G,w<N) (back : ∀w∈G,l w<w ∧ r w<w)
    (shape : ∀w, (P w).card≤1 ∨ (w∈G ∧ l w<w ∧ r w<w ∧ P w=P (l w)∪P (r w)))
    (needed : R⊆P root) (kept : ¬Black P R root) :
    R.card ≤ (G.filter (fun w=>Black P R (l w) ∨ Black P R (r w))).card := by
  classical
  let B := boundary P R G l r
  let collect := B.image (rootAt P R l r)
  have structure' : primitiveGraph P G := by
    intro w
    rcases shape w with h|⟨m,lt,rt,e⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨m,l w,lt,r w,rt,e⟩)
  have blackAt (w) (hw:w∈B) : Black P R (rootAt P R l r w) := by
    rcases (Finset.mem_filter.mp hw).2.2 with ha|hb
    · simp [rootAt,ha]
    · by_cases ha:Black P R (l w) <;> simp [rootAt,ha,hb]
  have before (i) (hi:i∈collect) : i<N := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hi
    have hg := (Finset.mem_filter.mp hw).1
    have hn := bound w hg
    obtain ⟨la,ra⟩ := back w hg
    unfold rootAt
    split <;> omega
  have coverage (w : ℕ) : ¬Black P R w → P w∩R⊆collect.biUnion P := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro imp x hx
      obtain ⟨px,rx⟩:=Finset.mem_inter.mp hx
      rcases shape w with sm|⟨m,la,ra,e⟩
      · exfalso
        apply imp
        intro y hy
        have eq:=Finset.card_le_one_iff.mp sm hy px
        rw [eq];exact rx
      · rcases Finset.mem_union.mp (e ▸ px) with h|h
        · by_cases p:Black P R (l w)
          · have bm:w∈B := Finset.mem_filter.mpr ⟨m,imp,Or.inl p⟩
            apply Finset.mem_biUnion.mpr
            exact ⟨l w,Finset.mem_image.mpr ⟨w,bm,by simp [rootAt,p]⟩,h⟩
          · exact ih _ la p (Finset.mem_inter.mpr ⟨h,rx⟩)
        · by_cases p:Black P R (r w)
          · have np:¬Black P R (l w) := by
              intro q
              apply imp
              rw [Black,e]
              exact Finset.union_subset q p
            have bm:w∈B := Finset.mem_filter.mpr ⟨m,imp,Or.inr p⟩
            exact Finset.mem_biUnion.mpr ⟨r w,Finset.mem_image.mpr ⟨w,bm,by simp [rootAt,np]⟩,h⟩
          · exact ih _ ra p (Finset.mem_inter.mpr ⟨h,rx⟩)
  have all : R⊆collect.biUnion P := fun x hx=>coverage root kept (Finset.mem_inter.mpr ⟨needed hx,hx⟩)
  have inside (i) (hi:i∈collect) : P i⊆R := by
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hi
    exact blackAt w hw
  have first:= localRoots P G structure' R collect N z before inside
  have roots : collect.card≤B.card := Finset.card_image_le
  have dis : Disjoint (multi P G R) B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2.1
  have inc : multi P G R ∪ B ⊆ G.filter (fun w=>Black P R (l w) ∨ Black P R (r w)) := by
    intro w hw
    rcases Finset.mem_union.mp hw with a|b
    · obtain ⟨m,all',big⟩:=Finset.mem_filter.mp a
      rcases shape w with sm|⟨_,_,_,e⟩
      · omega
      · exact Finset.mem_filter.mpr ⟨m,Or.inl (fun x hx=>all' (e.symm ▸ Finset.mem_union_left _ hx))⟩
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp b).1,(Finset.mem_filter.mp b).2.2⟩
  have last:=Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dis] at last
  have := Finset.card_le_card all
  omega
end PEqualNP.Outside.L_meta_9740_partial.Decoder.Restriction



namespace PEqualNP.Outside.L_meta_9740_partial.Decoder.Binary

open PEqualNP.MetaComplexity

section BinCircuitCore

private def bstep (w : List Bool) (g : BinaryGate) : List Bool :=
  w ++ [g.op (w.getD g.left false) (w.getD g.right false)]

private def wval {n : ℕ} (C : BinaryCircuit) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

private lemma foldl_len (gs : List BinaryGate) (W : List Bool) :
    (gs.foldl bstep W).length = W.length + gs.length := by
  induction gs generalizing W with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, List.length_cons, ih, bstep, List.length_append, List.length_nil]; omega

private lemma foldl_prefix (gs : List BinaryGate) (W : List Bool) (i : ℕ) (hi : i < W.length) :
    (gs.foldl bstep W).getD i false = W.getD i false := by
  induction gs generalizing W with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by simp [bstep]; omega)]
    exact List.getD_append W _ false i hi

private lemma wval_input {n : ℕ} (C : BinaryCircuit) (x : Fin n → Bool) (i : Fin n) :
    wval C x i.val = x i := by
  unfold wval BinaryCircuit.wires
  change (C.gates.foldl bstep (List.ofFn x)).getD i.val false = x i
  rw [foldl_prefix _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp

private lemma wval_ge {n : ℕ} (C : BinaryCircuit) (x : Fin n → Bool) (w : ℕ)
    (hw : n + C.gates.length ≤ w) : wval C x w = false := by
  unfold wval BinaryCircuit.wires
  change (C.gates.foldl bstep (List.ofFn x)).getD w false = false
  exact List.getD_eq_default _ _ (by rw [foldl_len]; simp; omega)

private lemma wval_gate {n : ℕ} (C : BinaryCircuit) (x : Fin n → Bool) (k : ℕ)
    (hk : k < C.gates.length) :
    let g := C.gates[k]
    wval C x (n + k) =
      g.op (if g.left < n + k then wval C x g.left else false)
           (if g.right < n + k then wval C x g.right else false) := by
  let g := C.gates[k]
  let pre := C.gates.take k
  let post := C.gates.drop (k + 1)
  have hsplit : C.gates = pre ++ g :: post := by
    have h1 := List.take_append_drop k C.gates
    have h2 : C.gates.drop k = g :: post := List.drop_eq_getElem_cons hk
    rw [← h2]; exact h1.symm
  let W := pre.foldl bstep (List.ofFn x)
  have hWlen : W.length = n + k := by
    simp [W, pre, foldl_len, Nat.min_eq_left hk.le]
  have hfull : C.gates.foldl bstep (List.ofFn x) = post.foldl bstep (bstep W g) := by
    conv_lhs => rw [hsplit]
    simp only [List.foldl_append, List.foldl_cons, W]
  have hread : ∀ r : ℕ, W.getD r false = if r < n + k then wval C x r else false := by
    intro r
    by_cases hr : r < n + k
    · simp only [hr, ↓reduceIte]
      unfold wval BinaryCircuit.wires
      change W.getD r false = (C.gates.foldl bstep (List.ofFn x)).getD r false
      rw [hfull, foldl_prefix post _ r (by simp [bstep, hWlen]; omega)]
      exact (List.getD_append W _ false r (by omega)).symm
    · simp only [hr, ↓reduceIte]
      exact List.getD_eq_default _ _ (by omega)
  unfold wval BinaryCircuit.wires
  change (C.gates.foldl bstep (List.ofFn x)).getD (n + k) false = _
  rw [hfull, foldl_prefix post _ (n + k) (by simp [bstep, hWlen])]
  simp only [bstep, ← hWlen]
  rw [List.getD_append_right _ _ _ _ (le_refl _)]
  simp only [Nat.sub_self, List.getD_cons_zero]
  rw [hWlen]
  exact congrArg₂ g.op (hread g.left) (hread g.right)

private lemma wval_take {n : ℕ} (gs : List BinaryGate) (x : Fin n → Bool) (m w : ℕ)
    (hm : m ≤ gs.length) (hw : w < n + m) :
    wval ⟨gs.take m, 0⟩ x w = wval ⟨gs, 0⟩ x w := by
  unfold wval BinaryCircuit.wires
  have hsp : gs = gs.take m ++ gs.drop m := (List.take_append_drop m gs).symm
  change ((gs.take m).foldl bstep (List.ofFn x)).getD w false =
    (gs.foldl bstep (List.ofFn x)).getD w false
  conv_rhs => rw [hsp, List.foldl_append]
  rw [foldl_prefix (gs.drop m) _ w (by rw [foldl_len]; simp [Nat.min_eq_left hm]; omega)]

private lemma flip_last_gate {n : ℕ} (gs : List BinaryGate) (m : ℕ) (hm : m < gs.length) :
    ∃ C' : BinaryCircuit, C'.size ≤ m + 1 ∧
      ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = !(wval ⟨gs, 0⟩ x (n + m)) := by
  let g := gs[m]
  let gs' := gs.take m ++ [⟨fun a b => !(g.op a b), g.left, g.right⟩]
  refine ⟨⟨gs', n + m⟩, ?_, ?_⟩
  · simp [BinaryCircuit.size, gs', Nat.min_eq_left hm.le]
  · intro x
    have hlen : (gs.take m).length = m := by simp [Nat.min_eq_left hm.le]
    have hWlen : ((gs.take m).foldl bstep (List.ofFn x)).length = n + m := by
      rw [foldl_len, hlen]; simp
    have hlhs : (BinaryCircuit.mk gs' (n + m)).eval (List.ofFn x) =
        !(g.op (((gs.take m).foldl bstep (List.ofFn x)).getD g.left false)
               (((gs.take m).foldl bstep (List.ofFn x)).getD g.right false)) := by
      unfold BinaryCircuit.eval BinaryCircuit.wires
      change (gs'.foldl bstep (List.ofFn x)).getD (n + m) false = _
      simp only [gs', List.foldl_append, List.foldl_cons, List.foldl_nil, bstep]
      rw [← hWlen, List.getD_append_right _ _ _ _ (le_refl _)]
      simp
    have hread : ∀ r : ℕ, ((gs.take m).foldl bstep (List.ofFn x)).getD r false =
        if r < n + m then wval ⟨gs, 0⟩ x r else false := by
      intro r
      by_cases hr : r < n + m
      · simp only [hr, ↓reduceIte]
        exact wval_take gs x m r hm.le hr
      · simp only [hr, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    rw [hlhs, hread g.left, hread g.right]
    have hg := wval_gate ⟨gs, 0⟩ x m hm
    dsimp only at hg
    rw [hg]

private inductive WRef where
  | const (b : Bool)
  | wire (idx : ℕ) (flip : Bool)

private def evalWRef (W : List Bool) : WRef → Bool
  | WRef.const b => b
  | WRef.wire idx fl => xor fl (W.getD idx false)

private lemma evalWRef_prefix (gs : List BinaryGate) (W : List Bool) (r : WRef)
    (hr : ∀ idx fl, r = WRef.wire idx fl → idx < W.length) :
    evalWRef (gs.foldl bstep W) r = evalWRef W r := by
  cases r with
  | const b => rfl
  | wire idx fl =>
    simp only [evalWRef]
    rw [foldl_prefix gs W idx (hr idx fl rfl)]

private def unaryRef (u : Bool → Bool) (idx : ℕ) : WRef :=
  if u false = u true then WRef.const (u false) else WRef.wire idx (u false)

private lemma evalWRef_unaryRef (W : List Bool) (u : Bool → Bool) (idx : ℕ) :
    evalWRef W (unaryRef u idx) = u (W.getD idx false) := by
  unfold unaryRef
  split_ifs with h
  · simp only [evalWRef]; cases W.getD idx false <;> simp [h]
  · simp only [evalWRef]
    cases hu0 : u false <;> cases hu1 : u true <;> cases W.getD idx false <;> simp_all

private structure CompState where
  gs' : List BinaryGate
  env : ℕ → WRef
  skipped : Finset ℕ

private def compStep (n : ℕ) (ov : ℕ → Option Bool) (k : ℕ) (g : BinaryGate)
    (st : CompState) : CompState :=
  match ov (n + k) with
  | some b =>
    ⟨st.gs', Function.update st.env (n + k) (WRef.const b), insert k st.skipped⟩
  | none =>
    let rL := if g.left < n + k then st.env g.left else WRef.const false
    let rR := if g.right < n + k then st.env g.right else WRef.const false
    match rL, rR with
    | WRef.const b1, WRef.const b2 =>
      ⟨st.gs', Function.update st.env (n + k) (WRef.const (g.op b1 b2)), insert k st.skipped⟩
    | WRef.const b1, WRef.wire j2 f2 =>
      let u := fun y => g.op b1 (xor f2 y)
      ⟨st.gs', Function.update st.env (n + k) (unaryRef u j2), insert k st.skipped⟩
    | WRef.wire j1 f1, WRef.const b2 =>
      let u := fun y => g.op (xor f1 y) b2
      ⟨st.gs', Function.update st.env (n + k) (unaryRef u j1), insert k st.skipped⟩
    | WRef.wire j1 f1, WRef.wire j2 f2 =>
      if j1 = j2 then
        let u := fun y => g.op (xor f1 y) (xor f2 y)
        ⟨st.gs', Function.update st.env (n + k) (unaryRef u j1), insert k st.skipped⟩
      else
        let g' : BinaryGate := ⟨fun a b => g.op (xor f1 a) (xor f2 b), j1, j2⟩
        ⟨st.gs' ++ [g'], Function.update st.env (n + k) (WRef.wire (n + st.gs'.length) false), st.skipped⟩

private def compInit (n : ℕ) (ov : ℕ → Option Bool) : CompState :=
  ⟨[], fun w => if w < n then
    match ov w with
    | some b => WRef.const b
    | none => WRef.wire w false
  else WRef.const false, ∅⟩

private def compileRec (n : ℕ) (ov : ℕ → Option Bool) :
    ℕ → List BinaryGate → CompState → CompState
  | _, [], st => st
  | k, g :: gs, st => compileRec n ov (k + 1) gs (compStep n ov k g st)

private def compile (n : ℕ) (ov : ℕ → Option Bool) (gs : List BinaryGate) : CompState :=
  compileRec n ov 0 gs (compInit n ov)

private lemma unaryRef_wire_idx (u : Bool → Bool) (j idx : ℕ) (fl : Bool)
    (he : unaryRef u j = WRef.wire idx fl) : idx = j := by
  unfold unaryRef at he
  by_cases h : u false = u true
  · simp [h] at he
  · simp [h] at he; exact he.1.symm

private lemma compileRec_inv (n : ℕ) (ov : ℕ → Option Bool) (C : BinaryCircuit)
    (k : ℕ) (rest : List BinaryGate) (st : CompState)
    (hrest : rest = C.gates.drop k) (hk : k ≤ C.gates.length)
    (hsize : st.gs'.length + st.skipped.card = k)
    (hskip_lt : ∀ j ∈ st.skipped, j < k)
    (hbound : ∀ w < n + k, ∀ idx fl, st.env w = WRef.wire idx fl → idx < n + st.gs'.length)
    (hval : ∀ x : Fin n → Bool,
      (∀ w b, ov w = some b → wval C x w = b) →
      ∀ w < n + k, evalWRef (st.gs'.foldl bstep (List.ofFn x)) (st.env w) = wval C x w) :
    let stf := compileRec n ov k rest st
    stf.gs'.length + stf.skipped.card = C.gates.length ∧
    (∀ j ∈ st.skipped, j ∈ stf.skipped) ∧
    (∀ w < n + k, stf.env w = st.env w) ∧
    (∀ w < n + C.gates.length, ∀ idx fl, stf.env w = WRef.wire idx fl → idx < n + stf.gs'.length) ∧
    (∀ x : Fin n → Bool,
      (∀ w b, ov w = some b → wval C x w = b) →
      ∀ w < n + C.gates.length, evalWRef (stf.gs'.foldl bstep (List.ofFn x)) (stf.env w) = wval C x w) := by
  induction rest generalizing k st with
  | nil =>
    have hkeq : k = C.gates.length := by
      have hlen := congrArg List.length hrest
      simp only [List.length_nil, List.length_drop] at hlen
      omega
    subst hkeq
    exact ⟨hsize, fun _ h => h, fun _ _ => rfl, hbound, hval⟩
  | cons g gs ih =>
    have hklt : k < C.gates.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (by omega)] at hrest
      exact List.cons_ne_nil g gs hrest
    have hgk : g = C.gates[k] := by
      have hdrop := List.drop_eq_getElem_cons hklt
      rw [hdrop] at hrest
      exact (List.cons.inj hrest).1
    have hgs : gs = C.gates.drop (k + 1) := by
      have hdrop := List.drop_eq_getElem_cons hklt
      rw [hdrop] at hrest
      exact (List.cons.inj hrest).2
    let st1 := compStep n ov k g st
    have hnotmem : k ∉ st.skipped := fun h => absurd (hskip_lt k h) (lt_irrefl k)
    have hstep :
        st1.gs'.length + st1.skipped.card = k + 1 ∧
        (∀ j ∈ st.skipped, j ∈ st1.skipped) ∧
        (∀ j ∈ st1.skipped, j < k + 1) ∧
        (∀ w < n + k, st1.env w = st.env w) ∧
        (∀ w < n + (k + 1), ∀ idx fl, st1.env w = WRef.wire idx fl → idx < n + st1.gs'.length) ∧
        (∀ x : Fin n → Bool,
          (∀ w b, ov w = some b → wval C x w = b) →
          ∀ w < n + (k + 1), evalWRef (st1.gs'.foldl bstep (List.ofFn x)) (st1.env w) = wval C x w) := by
      have hWlen : ∀ x : Fin n → Bool, (st.gs'.foldl bstep (List.ofFn x)).length = n + st.gs'.length := fun x => by
        rw [foldl_len]; simp
      have hgate_eq : ∀ x : Fin n → Bool,
          wval C x (n + k) =
            g.op (if g.left < n + k then wval C x g.left else false)
                 (if g.right < n + k then wval C x g.right else false) := by
        intro x; rw [hgk]; exact wval_gate C x k hklt
      have hr_eval : ∀ (x : Fin n → Bool) (hov : ∀ w b, ov w = some b → wval C x w = b) (r : ℕ),
          evalWRef (st.gs'.foldl bstep (List.ofFn x)) (if r < n + k then st.env r else WRef.const false) =
            if r < n + k then wval C x r else false := by
        intro x hov r
        by_cases hr : r < n + k
        · simp only [hr, ↓reduceIte]; exact hval x hov r hr
        · simp only [hr, ↓reduceIte]; rfl
      have hr_bound : ∀ (r idx : ℕ) (fl : Bool),
          (if r < n + k then st.env r else WRef.const false) = WRef.wire idx fl → idx < n + st.gs'.length := by
        intro r idx fl he
        by_cases hr : r < n + k
        · simp only [hr, ↓reduceIte] at he; exact hbound r hr idx fl he
        · simp only [hr, ↓reduceIte] at he; cases he
      dsimp only [st1, compStep]
      cases hovk : ov (n + k) with
      | some b =>
        dsimp only
        refine ⟨by rw [Finset.card_insert_of_notMem hnotmem]; omega,
          fun j hj => Finset.mem_insert_of_mem hj,
          fun j hj => by rcases Finset.mem_insert.mp hj with rfl | hj'; omega; have := hskip_lt j hj'; omega,
          fun w hw => Function.update_of_ne (by omega) _ _,
          fun w hw idx fl hwe => ?_,
          fun x hov w hw => ?_⟩
        · by_cases hwk : w = n + k
          · rw [hwk, Function.update_self] at hwe; cases hwe
          · rw [Function.update_of_ne hwk] at hwe; exact hbound w (by omega) idx fl hwe
        · by_cases hwk : w = n + k
          · rw [hwk, Function.update_self]; exact (hov (n + k) b hovk).symm
          · rw [Function.update_of_ne hwk]; exact hval x hov w (by omega)
      | none =>
        dsimp only
        generalize hL : (if g.left < n + k then st.env g.left else WRef.const false) = rL
        generalize hR : (if g.right < n + k then st.env g.right else WRef.const false) = rR
        cases rL with
        | const b1 =>
          cases rR with
          | const b2 =>
            dsimp only
            refine ⟨by rw [Finset.card_insert_of_notMem hnotmem]; omega,
              fun j hj => Finset.mem_insert_of_mem hj,
              fun j hj => by rcases Finset.mem_insert.mp hj with rfl | hj'; omega; have := hskip_lt j hj'; omega,
              fun w hw => Function.update_of_ne (by omega) _ _,
              fun w hw idx fl hwe => ?_,
              fun x hov w hw => ?_⟩
            · by_cases hwk : w = n + k
              · rw [hwk, Function.update_self] at hwe; cases hwe
              · rw [Function.update_of_ne hwk] at hwe; exact hbound w (by omega) idx fl hwe
            · by_cases hwk : w = n + k
              · rw [hwk, Function.update_self, hgate_eq x]
                have eL := hr_eval x hov g.left; rw [hL] at eL
                have eR := hr_eval x hov g.right; rw [hR] at eR
                rw [← eL, ← eR]; rfl
              · rw [Function.update_of_ne hwk]; exact hval x hov w (by omega)
          | wire j2 f2 =>
            dsimp only
            have hj2 : j2 < n + st.gs'.length := hr_bound g.right j2 f2 hR
            refine ⟨by rw [Finset.card_insert_of_notMem hnotmem]; omega,
              fun j hj => Finset.mem_insert_of_mem hj,
              fun j hj => by rcases Finset.mem_insert.mp hj with rfl | hj'; omega; have := hskip_lt j hj'; omega,
              fun w hw => Function.update_of_ne (by omega) _ _,
              fun w hw idx fl hwe => ?_,
              fun x hov w hw => ?_⟩
            · by_cases hwk : w = n + k
              · rw [hwk, Function.update_self] at hwe
                rw [unaryRef_wire_idx _ _ _ _ hwe]; exact hj2
              · rw [Function.update_of_ne hwk] at hwe; exact hbound w (by omega) idx fl hwe
            · by_cases hwk : w = n + k
              · rw [hwk, Function.update_self, evalWRef_unaryRef, hgate_eq x]
                have eL := hr_eval x hov g.left; rw [hL] at eL
                have eR := hr_eval x hov g.right; rw [hR] at eR
                rw [← eL, ← eR]; rfl
              · rw [Function.update_of_ne hwk]; exact hval x hov w (by omega)
        | wire j1 f1 =>
          have hj1 : j1 < n + st.gs'.length := hr_bound g.left j1 f1 hL
          cases rR with
          | const b2 =>
            dsimp only
            refine ⟨by rw [Finset.card_insert_of_notMem hnotmem]; omega,
              fun j hj => Finset.mem_insert_of_mem hj,
              fun j hj => by rcases Finset.mem_insert.mp hj with rfl | hj'; omega; have := hskip_lt j hj'; omega,
              fun w hw => Function.update_of_ne (by omega) _ _,
              fun w hw idx fl hwe => ?_,
              fun x hov w hw => ?_⟩
            · by_cases hwk : w = n + k
              · rw [hwk, Function.update_self] at hwe
                rw [unaryRef_wire_idx _ _ _ _ hwe]; exact hj1
              · rw [Function.update_of_ne hwk] at hwe; exact hbound w (by omega) idx fl hwe
            · by_cases hwk : w = n + k
              · rw [hwk, Function.update_self, evalWRef_unaryRef, hgate_eq x]
                have eL := hr_eval x hov g.left; rw [hL] at eL
                have eR := hr_eval x hov g.right; rw [hR] at eR
                rw [← eL, ← eR]; rfl
              · rw [Function.update_of_ne hwk]; exact hval x hov w (by omega)
          | wire j2 f2 =>
            dsimp only
            by_cases hjeq : j1 = j2
            · simp only [hjeq, ↓reduceIte]
              refine ⟨by rw [Finset.card_insert_of_notMem hnotmem]; omega,
                fun j hj => Finset.mem_insert_of_mem hj,
                fun j hj => by rcases Finset.mem_insert.mp hj with rfl | hj'; omega; have := hskip_lt j hj'; omega,
                fun w hw => Function.update_of_ne (by omega) _ _,
                fun w hw idx fl hwe => ?_,
                fun x hov w hw => ?_⟩
              · by_cases hwk : w = n + k
                · rw [hwk, Function.update_self] at hwe
                  rw [unaryRef_wire_idx _ _ _ _ hwe]; omega
                · rw [Function.update_of_ne hwk] at hwe; exact hbound w (by omega) idx fl hwe
              · by_cases hwk : w = n + k
                · rw [hwk, Function.update_self, evalWRef_unaryRef, hgate_eq x]
                  have eL := hr_eval x hov g.left; rw [hL] at eL
                  have eR := hr_eval x hov g.right; rw [hR] at eR
                  rw [← eL, ← eR, hjeq]; rfl
                · rw [Function.update_of_ne hwk]; exact hval x hov w (by omega)
            · simp only [hjeq, ↓reduceIte]
              refine ⟨by simp; omega,
                fun j hj => hj,
                fun j hj => by have := hskip_lt j hj; omega,
                fun w hw => Function.update_of_ne (by omega) _ _,
                fun w hw idx fl hwe => ?_,
                fun x hov w hw => ?_⟩
              · by_cases hwk : w = n + k
                · rw [hwk, Function.update_self] at hwe; injection hwe with h1 _; simp [← h1]
                · rw [Function.update_of_ne hwk] at hwe
                  have := hbound w (by omega) idx fl hwe; simp; omega
              · let g' : BinaryGate := ⟨fun a b => g.op (xor f1 a) (xor f2 b), j1, j2⟩
                have hfold : (st.gs' ++ [g']).foldl bstep (List.ofFn x) =
                    bstep (st.gs'.foldl bstep (List.ofFn x)) g' := by
                  simp [List.foldl_append]
                rw [hfold]
                by_cases hwk : w = n + k
                · rw [hwk, Function.update_self, hgate_eq x]
                  have eL := hr_eval x hov g.left; rw [hL] at eL
                  have eR := hr_eval x hov g.right; rw [hR] at eR
                  rw [← eL, ← eR]
                  simp only [evalWRef, bstep, ← hWlen x]
                  rw [List.getD_append_right _ _ _ _ (le_refl _)]
                  simp [g']
                · rw [Function.update_of_ne hwk]
                  have hev := evalWRef_prefix [g'] (st.gs'.foldl bstep (List.ofFn x)) (st.env w)
                    (fun idx fl he => by rw [hWlen x]; exact hbound w (by omega) idx fl he)
                  simp only [List.foldl_cons, List.foldl_nil] at hev
                  rw [hev]
                  exact hval x hov w (by omega)
    obtain ⟨hs1, hsk1, hsklt1, henv1, hb1, hv1⟩ := hstep
    obtain ⟨hsf, hskf, henvf, hbf, hvf⟩ := ih (k + 1) st1 hgs (by omega) hs1 hsklt1 hb1 hv1
    refine ⟨hsf, fun j hj => hskf j (hsk1 j hj), fun w hw => ?_, hbf, hvf⟩
    have h1 := henvf w (by omega)
    have h2 := henv1 w hw
    exact h1.trans h2

private lemma compile_spec (n : ℕ) (ov : ℕ → Option Bool) (C : BinaryCircuit) :
    let stf := compile n ov C.gates
    stf.gs'.length + stf.skipped.card = C.gates.length ∧
    (∀ w < n + C.gates.length, ∀ idx fl, stf.env w = WRef.wire idx fl → idx < n + stf.gs'.length) ∧
    (∀ x : Fin n → Bool,
      (∀ w b, ov w = some b → wval C x w = b) →
      ∀ w < n + C.gates.length, evalWRef (stf.gs'.foldl bstep (List.ofFn x)) (stf.env w) = wval C x w) := by
  have h := compileRec_inv n ov C 0 C.gates (compInit n ov) rfl (Nat.zero_le _)
    (by simp [compInit]) (fun j hj => absurd hj (Finset.notMem_empty j))
    (fun w hw idx fl he => by
      simp only [compInit, Nat.add_zero] at hw he
      simp only [hw, ↓reduceIte] at he
      cases hovw : ov w with
      | some _ => rw [hovw] at he; cases he
      | none => rw [hovw] at he; cases he; simp [compInit]; exact hw)
    (fun x hov w hw => by
      simp only [compInit, Nat.add_zero, List.foldl_nil] at hw ⊢
      simp only [hw, ↓reduceIte]
      cases hovw : ov w with
      | some b => exact (hov w b hovw).symm
      | none =>
        simp only [evalWRef, Bool.false_xor]
        let i : Fin n := ⟨w, hw⟩
        have hwi := wval_input C x i
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hw)]
        simp only [List.getElem_ofFn]
        exact hwi.symm)
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

private def NoDead (dead : ℕ → Prop) (r : WRef) : Prop :=
  ∀ idx fl, r = WRef.wire idx fl → ¬ dead idx

private def StepProps (n : ℕ) (ov : ℕ → Option Bool) (C : BinaryCircuit) (k : ℕ)
    (st : CompState) : Prop :=
  ∀ j < k, ∀ g, C.gates[j]? = some g →
    (ov (n + j) ≠ none → j ∈ st.skipped ∧ ∃ b, st.env (n + j) = WRef.const b) ∧
    ((g.left ≥ n + j ∨ (g.left < n + j ∧ ∃ b, st.env g.left = WRef.const b)) → j ∈ st.skipped) ∧
    ((g.right ≥ n + j ∨ (g.right < n + j ∧ ∃ b, st.env g.right = WRef.const b)) → j ∈ st.skipped) ∧
    ((g.left < n + j ∧ g.right < n + j ∧ g.left = g.right) → j ∈ st.skipped) ∧
    (((g.left ≥ n + j ∨ (g.left < n + j ∧ ∃ b, st.env g.left = WRef.const b)) ∧
      (g.right ≥ n + j ∨ (g.right < n + j ∧ ∃ b, st.env g.right = WRef.const b))) →
      ∃ b, st.env (n + j) = WRef.const b) ∧
    ((∃ b, g.left < n + j ∧ st.env g.left = WRef.const b ∧ g.op b false = g.op b true) →
      ∃ b', st.env (n + j) = WRef.const b') ∧
    ((∃ b, g.right < n + j ∧ st.env g.right = WRef.const b ∧ g.op false b = g.op true b) →
      ∃ b', st.env (n + j) = WRef.const b')

private lemma compileRec_step_props (n : ℕ) (ov : ℕ → Option Bool) (C : BinaryCircuit)
    (k : ℕ) (rest : List BinaryGate) (st : CompState)
    (hrest : rest = C.gates.drop k) (hk : k ≤ C.gates.length)
    (hprev : StepProps n ov C k st) :
    let stf := compileRec n ov k rest st
    (∀ j ∈ st.skipped, j ∈ stf.skipped) ∧
    (∀ w < n + k, stf.env w = st.env w) ∧
    StepProps n ov C C.gates.length stf := by
  induction rest generalizing k st with
  | nil =>
    have hkeq : k = C.gates.length := by
      have hlen := congrArg List.length hrest
      simp only [List.length_nil, List.length_drop] at hlen; omega
    subst hkeq
    exact ⟨fun _ h => h, fun _ _ => rfl, hprev⟩
  | cons g0 gs ih =>
    have hklt : k < C.gates.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (by omega)] at hrest
      exact List.cons_ne_nil g0 gs hrest
    have hg0 : g0 = C.gates[k] := by
      rw [List.drop_eq_getElem_cons hklt] at hrest
      exact (List.cons.inj hrest).1
    have hgs : gs = C.gates.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons hklt] at hrest
      exact (List.cons.inj hrest).2
    let st1 := compStep n ov k g0 st
    have hstep_skip : ∀ j ∈ st.skipped, j ∈ st1.skipped := by
      dsimp only [st1, compStep]
      cases ov (n + k) with
      | some _ => dsimp only; intro j hj; exact Finset.mem_insert_of_mem hj
      | none =>
        dsimp only
        cases (if g0.left < n + k then st.env g0.left else WRef.const false) <;>
        cases (if g0.right < n + k then st.env g0.right else WRef.const false) <;> dsimp only
        · intro j hj; exact Finset.mem_insert_of_mem hj
        · intro j hj; exact Finset.mem_insert_of_mem hj
        · intro j hj; exact Finset.mem_insert_of_mem hj
        · split_ifs
          · intro j hj; exact Finset.mem_insert_of_mem hj
          · intro j hj; exact hj
    have hstep_env_lt : ∀ w < n + k, st1.env w = st.env w := by
      intro w hw
      dsimp only [st1, compStep]
      cases ov (n + k) with
      | some _ => dsimp only; exact Function.update_of_ne (by omega) _ _
      | none =>
        dsimp only
        cases (if g0.left < n + k then st.env g0.left else WRef.const false) <;>
        cases (if g0.right < n + k then st.env g0.right else WRef.const false) <;> dsimp only
        · exact Function.update_of_ne (by omega) _ _
        · exact Function.update_of_ne (by omega) _ _
        · exact Function.update_of_ne (by omega) _ _
        · split_ifs <;> exact Function.update_of_ne (by omega) _ _
    have hprev1 : StepProps n ov C (k + 1) st1 := by
      intro j hj g hgj
      by_cases hjk : j < k
      · have hp := hprev j hjk g hgj
        have hrew_j : st1.env (n + j) = st.env (n + j) := hstep_env_lt (n + j) (by omega)
        have hrew_lt : ∀ w < n + j, st1.env w = st.env w := fun w hw => hstep_env_lt w (by omega)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hne; obtain ⟨hs, b, hb⟩ := hp.1 hne; exact ⟨hstep_skip _ hs, b, by rw [hrew_j, hb]⟩
        · rintro (hge | ⟨hlt, b, hb⟩)
          · exact hstep_skip _ (hp.2.1 (Or.inl hge))
          · rw [hrew_lt _ hlt] at hb; exact hstep_skip _ (hp.2.1 (Or.inr ⟨hlt, b, hb⟩))
        · rintro (hge | ⟨hlt, b, hb⟩)
          · exact hstep_skip _ (hp.2.2.1 (Or.inl hge))
          · rw [hrew_lt _ hlt] at hb; exact hstep_skip _ (hp.2.2.1 (Or.inr ⟨hlt, b, hb⟩))
        · intro h; exact hstep_skip _ (hp.2.2.2.1 h)
        · rintro ⟨hL, hR⟩
          have hL' : g.left ≥ n + j ∨ (g.left < n + j ∧ ∃ b, st.env g.left = WRef.const b) := by
            rcases hL with hge | ⟨hlt, b, hb⟩
            · exact Or.inl hge
            · rw [hrew_lt _ hlt] at hb; exact Or.inr ⟨hlt, b, hb⟩
          have hR' : g.right ≥ n + j ∨ (g.right < n + j ∧ ∃ b, st.env g.right = WRef.const b) := by
            rcases hR with hge | ⟨hlt, b, hb⟩
            · exact Or.inl hge
            · rw [hrew_lt _ hlt] at hb; exact Or.inr ⟨hlt, b, hb⟩
          obtain ⟨b, hb⟩ := hp.2.2.2.2.1 ⟨hL', hR'⟩
          exact ⟨b, by rw [hrew_j, hb]⟩
        · rintro ⟨b, hlt, hb, hop⟩
          rw [hrew_lt _ hlt] at hb
          obtain ⟨b', hb'⟩ := hp.2.2.2.2.2.1 ⟨b, hlt, hb, hop⟩
          exact ⟨b', by rw [hrew_j, hb']⟩
        · rintro ⟨b, hlt, hb, hop⟩
          rw [hrew_lt _ hlt] at hb
          obtain ⟨b', hb'⟩ := hp.2.2.2.2.2.2 ⟨b, hlt, hb, hop⟩
          exact ⟨b', by rw [hrew_j, hb']⟩
      · have hjeq : k = j := by omega
        rcases hjeq with rfl
        have hgeq : g0 = g := by
          rw [List.getElem?_eq_getElem hklt] at hgj
          injection hgj with hgj'; rw [← hgj', hg0]
        rcases hgeq with rfl
        have hLconst : (g0.left ≥ n + k ∨ (g0.left < n + k ∧ ∃ b, st1.env g0.left = WRef.const b)) →
            ∃ b, (if g0.left < n + k then st.env g0.left else WRef.const false) = WRef.const b := by
          rintro (hge | ⟨hlt, b, hb⟩)
          · exact ⟨false, by simp [show ¬ g0.left < n + k by omega]⟩
          · rw [hstep_env_lt _ hlt] at hb; exact ⟨b, by simp [hlt, hb]⟩
        have hRconst : (g0.right ≥ n + k ∨ (g0.right < n + k ∧ ∃ b, st1.env g0.right = WRef.const b)) →
            ∃ b, (if g0.right < n + k then st.env g0.right else WRef.const false) = WRef.const b := by
          rintro (hge | ⟨hlt, b, hb⟩)
          · exact ⟨false, by simp [show ¬ g0.right < n + k by omega]⟩
          · rw [hstep_env_lt _ hlt] at hb; exact ⟨b, by simp [hlt, hb]⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hne
          cases hovk : ov (n + k) with
          | none => exact absurd hovk hne
          | some b =>
            dsimp only [st1, compStep]; rw [hovk]; dsimp only
            exact ⟨Finset.mem_insert_self _ _, b, Function.update_self _ _ _⟩
        · intro hLc
          obtain ⟨b, hb⟩ := hLconst hLc
          dsimp only [st1, compStep]
          cases ov (n + k) with
          | some _ => dsimp only; exact Finset.mem_insert_self _ _
          | none =>
            dsimp only; rw [hb]
            cases (if g0.right < n + k then st.env g0.right else WRef.const false) <;>
              exact Finset.mem_insert_self _ _
        · intro hRc
          obtain ⟨b, hb⟩ := hRconst hRc
          dsimp only [st1, compStep]
          cases ov (n + k) with
          | some _ => dsimp only; exact Finset.mem_insert_self _ _
          | none =>
            dsimp only; rw [hb]
            cases (if g0.left < n + k then st.env g0.left else WRef.const false) <;>
              exact Finset.mem_insert_self _ _
        · rintro ⟨_, hr, heq⟩
          dsimp only [st1, compStep]
          cases ov (n + k) with
          | some _ => dsimp only; exact Finset.mem_insert_self _ _
          | none =>
            dsimp only; simp only [hr, ↓reduceIte, heq]
            cases st.env g0.right with
            | const _ => exact Finset.mem_insert_self _ _
            | wire j f => simp
        · rintro ⟨hLc, hRc⟩
          obtain ⟨b1, hb1⟩ := hLconst hLc
          obtain ⟨b2, hb2⟩ := hRconst hRc
          dsimp only [st1, compStep]
          cases ov (n + k) with
          | some b => dsimp only; exact ⟨b, Function.update_self _ _ _⟩
          | none => dsimp only; rw [hb1, hb2]; exact ⟨g0.op b1 b2, Function.update_self _ _ _⟩
        · rintro ⟨b, hlt, hb, hop⟩
          rw [hstep_env_lt _ hlt] at hb
          dsimp only [st1, compStep]
          cases ov (n + k) with
          | some b0 => dsimp only; exact ⟨b0, Function.update_self _ _ _⟩
          | none =>
            dsimp only; simp only [hlt, ↓reduceIte, hb]
            cases (if g0.right < n + k then st.env g0.right else WRef.const false) with
            | const b2 => exact ⟨g0.op b b2, Function.update_self _ _ _⟩
            | wire j2 f2 =>
              refine ⟨g0.op b (xor f2 false), ?_⟩
              dsimp only; rw [Function.update_self]; unfold unaryRef
              have hconst : g0.op b (xor f2 false) = g0.op b (xor f2 true) := by cases f2 <;> simp [hop]
              simp only [hconst, ↓reduceIte]
        · rintro ⟨b, hlt, hb, hop⟩
          rw [hstep_env_lt _ hlt] at hb
          dsimp only [st1, compStep]
          cases ov (n + k) with
          | some b0 => dsimp only; exact ⟨b0, Function.update_self _ _ _⟩
          | none =>
            dsimp only; simp only [hlt, ↓reduceIte, hb]
            cases (if g0.left < n + k then st.env g0.left else WRef.const false) with
            | const b1 => exact ⟨g0.op b1 b, Function.update_self _ _ _⟩
            | wire j1 f1 =>
              refine ⟨g0.op (xor f1 false) b, ?_⟩
              dsimp only; rw [Function.update_self]; unfold unaryRef
              have hconst : g0.op (xor f1 false) b = g0.op (xor f1 true) b := by cases f1 <;> simp [hop]
              simp only [hconst, ↓reduceIte]
    obtain ⟨hskf, henvf, hpf⟩ := ih (k + 1) st1 hgs (by omega) hprev1
    exact ⟨fun j hj => hskf j (hstep_skip j hj),
      fun w hw => (henvf w (by omega)).trans (hstep_env_lt w hw), hpf⟩

private lemma compile_step_props (n : ℕ) (ov : ℕ → Option Bool) (C : BinaryCircuit) :
    let stf := compile n ov C.gates
    (∀ w < n, ∀ b, ov w = some b → stf.env w = WRef.const b) ∧
    StepProps n ov C C.gates.length stf := by
  have h := compileRec_step_props n ov C 0 C.gates (compInit n ov) rfl (Nat.zero_le _)
    (fun j hj => absurd hj (Nat.not_lt_zero j))
  refine ⟨fun w hw b hb => ?_, h.2.2⟩
  change (compileRec n ov 0 C.gates (compInit n ov)).env w = WRef.const b
  rw [h.2.1 w (by omega)]
  simp [compInit, hw, hb]

private lemma compileRec_noDead (n : ℕ) (ov : ℕ → Option Bool) (C : BinaryCircuit)
    (dead : ℕ → Prop)
    (hdead : ∀ w, dead w → w < n ∧
      (ov w ≠ none ∨ ∀ j (hj : j < C.gates.length),
        ((C.gates[j]'hj).left = w ∨ (C.gates[j]'hj).right = w) → ov (n + j) ≠ none))
    (k : ℕ) (rest : List BinaryGate) (st : CompState)
    (hrest : rest = C.gates.drop k) (hk : k ≤ C.gates.length)
    (hgs_nd : ∀ g ∈ st.gs', ¬ dead g.left ∧ ¬ dead g.right)
    (henv_nd : ∀ w < n + k, (¬ dead w ∨ ov w ≠ none) → NoDead dead (st.env w)) :
    let stf := compileRec n ov k rest st
    (∀ g ∈ stf.gs', ¬ dead g.left ∧ ¬ dead g.right) ∧
    (∀ w < n + C.gates.length, (¬ dead w ∨ ov w ≠ none) → NoDead dead (stf.env w)) := by
  induction rest generalizing k st with
  | nil =>
    have hkeq : k = C.gates.length := by
      have hlen := congrArg List.length hrest
      simp only [List.length_nil, List.length_drop] at hlen; omega
    subst hkeq; exact ⟨hgs_nd, henv_nd⟩
  | cons g0 gs ih =>
    have hklt : k < C.gates.length := by
      by_contra hge; rw [List.drop_eq_nil_of_le (by omega)] at hrest; exact List.cons_ne_nil g0 gs hrest
    have hg0 : g0 = C.gates[k] := by rw [List.drop_eq_getElem_cons hklt] at hrest; exact (List.cons.inj hrest).1
    have hgs : gs = C.gates.drop (k + 1) := by rw [List.drop_eq_getElem_cons hklt] at hrest; exact (List.cons.inj hrest).2
    let st1 := compStep n ov k g0 st
    have hunary_nd : ∀ (u : Bool → Bool) (j : ℕ), ¬ dead j → NoDead dead (unaryRef u j) := by
      intro u j hj idx fl he
      rw [unaryRef_wire_idx u j idx fl he]; exact hj
    have hnd_step :
        (∀ g ∈ st1.gs', ¬ dead g.left ∧ ¬ dead g.right) ∧
        (∀ w < n + (k + 1), (¬ dead w ∨ ov w ≠ none) → NoDead dead (st1.env w)) := by
      dsimp only [st1, compStep]
      cases hovk : ov (n + k) with
      | some b =>
        dsimp only
        refine ⟨hgs_nd, fun w hw hwd idx fl hwe => ?_⟩
        by_cases hwk : w = n + k
        · rw [hwk, Function.update_self] at hwe; cases hwe
        · rw [Function.update_of_ne hwk] at hwe; exact henv_nd w (by omega) hwd idx fl hwe
      | none =>
        dsimp only
        have hL_nd : NoDead dead (if g0.left < n + k then st.env g0.left else WRef.const false) := by
          by_cases hlt : g0.left < n + k
          · simp only [hlt, ↓reduceIte]
            apply henv_nd g0.left hlt
            by_cases hd : dead g0.left
            · rcases (hdead g0.left hd).2 with hov' | hread
              · exact Or.inr hov'
              · exact absurd hovk (hread k hklt (Or.inl (by rw [← hg0])))
            · exact Or.inl hd
          · simp only [hlt, ↓reduceIte]; intro idx fl he; cases he
        have hR_nd : NoDead dead (if g0.right < n + k then st.env g0.right else WRef.const false) := by
          by_cases hlt : g0.right < n + k
          · simp only [hlt, ↓reduceIte]
            apply henv_nd g0.right hlt
            by_cases hd : dead g0.right
            · rcases (hdead g0.right hd).2 with hov' | hread
              · exact Or.inr hov'
              · exact absurd hovk (hread k hklt (Or.inr (by rw [← hg0])))
            · exact Or.inl hd
          · simp only [hlt, ↓reduceIte]; intro idx fl he; cases he
        generalize hL : (if g0.left < n + k then st.env g0.left else WRef.const false) = rL at hL_nd ⊢
        generalize hR : (if g0.right < n + k then st.env g0.right else WRef.const false) = rR at hR_nd ⊢
        cases rL with
        | const b1 =>
          cases rR with
          | const b2 =>
            dsimp only
            refine ⟨hgs_nd, fun w hw hwd idx fl hwe => ?_⟩
            by_cases hwk : w = n + k
            · rw [hwk, Function.update_self] at hwe; cases hwe
            · rw [Function.update_of_ne hwk] at hwe; exact henv_nd w (by omega) hwd idx fl hwe
          | wire j2 f2 =>
            dsimp only
            have hj2 : ¬ dead j2 := hR_nd j2 f2 rfl
            refine ⟨hgs_nd, fun w hw hwd idx fl hwe => ?_⟩
            by_cases hwk : w = n + k
            · rw [hwk, Function.update_self] at hwe; exact hunary_nd _ j2 hj2 idx fl hwe
            · rw [Function.update_of_ne hwk] at hwe; exact henv_nd w (by omega) hwd idx fl hwe
        | wire j1 f1 =>
          have hj1 : ¬ dead j1 := hL_nd j1 f1 rfl
          cases rR with
          | const b2 =>
            dsimp only
            refine ⟨hgs_nd, fun w hw hwd idx fl hwe => ?_⟩
            by_cases hwk : w = n + k
            · rw [hwk, Function.update_self] at hwe; exact hunary_nd _ j1 hj1 idx fl hwe
            · rw [Function.update_of_ne hwk] at hwe; exact henv_nd w (by omega) hwd idx fl hwe
          | wire j2 f2 =>
            dsimp only
            have hj2 : ¬ dead j2 := hR_nd j2 f2 rfl
            by_cases hjeq : j1 = j2
            · simp only [hjeq, ↓reduceIte]
              refine ⟨hgs_nd, fun w hw hwd idx fl hwe => ?_⟩
              by_cases hwk : w = n + k
              · rw [hwk, Function.update_self] at hwe; exact hunary_nd _ j2 hj2 idx fl hwe
              · rw [Function.update_of_ne hwk] at hwe; exact henv_nd w (by omega) hwd idx fl hwe
            · simp only [hjeq, ↓reduceIte]
              refine ⟨fun g hg => ?_, fun w hw hwd idx fl hwe => ?_⟩
              · rcases List.mem_append.mp hg with hg1 | hg2
                · exact hgs_nd g hg1
                · rw [List.mem_singleton.mp hg2]; exact ⟨hj1, hj2⟩
              · by_cases hwk : w = n + k
                · rw [hwk, Function.update_self] at hwe
                  injection hwe with h1 _; rw [← h1]
                  intro hd; have := (hdead _ hd).1; omega
                · rw [Function.update_of_ne hwk] at hwe; exact henv_nd w (by omega) hwd idx fl hwe
    exact ih (k + 1) st1 hgs (by omega) hnd_step.1 hnd_step.2

private lemma compile_noDead (n : ℕ) (ov : ℕ → Option Bool) (C : BinaryCircuit)
    (dead : ℕ → Prop)
    (hdead : ∀ w, dead w → w < n ∧
      (ov w ≠ none ∨ ∀ j (hj : j < C.gates.length),
        ((C.gates[j]'hj).left = w ∨ (C.gates[j]'hj).right = w) → ov (n + j) ≠ none)) :
    let stf := compile n ov C.gates
    (∀ g ∈ stf.gs', ¬ dead g.left ∧ ¬ dead g.right) ∧
    (∀ w < n + C.gates.length, (¬ dead w ∨ ov w ≠ none) → NoDead dead (stf.env w)) := by
  exact compileRec_noDead n ov C dead hdead 0 C.gates (compInit n ov) rfl (Nat.zero_le _)
    (fun _ h => nomatch h)
    (fun w hw hwd idx fl he => by
      simp only [compInit, Nat.add_zero] at hw he
      simp only [hw, ↓reduceIte] at he
      cases hovw : ov w with
      | some _ => rw [hovw] at he; cases he
      | none =>
        rw [hovw] at he
        injection he with h1 _
        rw [← h1]
        rcases hwd with hnd | hne
        · exact hnd
        · exact absurd hovw hne)

private lemma foldl_eq_of_noDead {n : ℕ} (dead : ℕ → Prop) (_hdead_lt : ∀ w, dead w → w < n)
    (gs : List BinaryGate) (hgs : ∀ g ∈ gs, ¬ dead g.left ∧ ¬ dead g.right)
    (W1 W2 : List Bool) (hlen : W1.length = W2.length) (hn : n ≤ W1.length)
    (hagree : ∀ w, ¬ dead w → W1.getD w false = W2.getD w false) :
    ∀ w, ¬ dead w → (gs.foldl bstep W1).getD w false = (gs.foldl bstep W2).getD w false := by
  induction gs generalizing W1 W2 with
  | nil => exact hagree
  | cons g gs ih =>
    have hg := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, ¬ dead g'.left ∧ ¬ dead g'.right :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    simp only [List.foldl_cons]
    apply ih hgs' (bstep W1 g) (bstep W2 g) (by simp [bstep, hlen]) (by simp [bstep]; omega)
    intro w hnd
    by_cases hw : w < W1.length
    · simp only [bstep]
      rw [List.getD_append W1 _ false w hw, List.getD_append W2 _ false w (by omega)]
      exact hagree w hnd
    · by_cases hweq : w = W1.length
      · subst hweq
        simp only [bstep]
        rw [List.getD_append_right W1 _ false W1.length (le_refl _), hlen,
            List.getD_append_right W2 _ false W2.length (le_refl _)]
        simp only [Nat.sub_self, List.getD_cons_zero]
        rw [hagree g.left hg.1, hagree g.right hg.2]
      · rw [List.getD_eq_default _ _ (by simp [bstep]; omega),
            List.getD_eq_default _ _ (by simp [bstep]; omega)]

private lemma evalWRef_eq_of_noDead {n : ℕ} (dead : ℕ → Prop) (hdead_lt : ∀ w, dead w → w < n)
    (gs : List BinaryGate) (hgs : ∀ g ∈ gs, ¬ dead g.left ∧ ¬ dead g.right)
    (x x' : Fin n → Bool) (hagree : ∀ i : Fin n, ¬ dead i.val → x i = x' i)
    (r : WRef) (hr : NoDead dead r) :
    evalWRef (gs.foldl bstep (List.ofFn x)) r = evalWRef (gs.foldl bstep (List.ofFn x')) r := by
  cases r with
  | const b => rfl
  | wire idx fl =>
    simp only [evalWRef]
    congr 1
    apply foldl_eq_of_noDead dead hdead_lt gs hgs (List.ofFn x) (List.ofFn x')
      (by simp) (by simp) (fun w hnd => by
        by_cases hw : w < n
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn]
          exact hagree ⟨w, hw⟩ hnd
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      idx (hr idx fl rfl)

private lemma compile_circuit {n : ℕ} (C : BinaryCircuit) (ov : ℕ → Option Bool)
    (dead : ℕ → Prop)
    (hdead : ∀ w, dead w → w < n ∧
      (ov w ≠ none ∨ ∀ j (hj : j < C.gates.length),
        ((C.gates[j]'hj).left = w ∨ (C.gates[j]'hj).right = w) → ov (n + j) ≠ none))
    (hout_nd : ¬ dead C.output ∨ ov C.output ≠ none)
    (f' : (Fin n → Bool) → Bool)
    (hf0 : f' (fun _ => false) = false)
    (hf1 : ∃ x : Fin n → Bool, f' x = true)
    (hsim : ∀ x : Fin n → Bool, ∃ x' : Fin n → Bool,
      (∀ i : Fin n, ¬ dead i.val → x' i = x i) ∧
      (∀ w b, ov w = some b → wval C x' w = b) ∧
      C.eval (List.ofFn x') = f' x) :
    HasBinarySize n f' (C.size - (compile n ov C.gates).skipped.card) ∧
    (∀ b, (compile n ov C.gates).env C.output ≠ WRef.const b) := by
  let stf := compile n ov C.gates
  obtain ⟨hcard, hbound, hval⟩ := compile_spec n ov C
  obtain ⟨hgs_nd, henv_nd⟩ := compile_noDead n ov C dead hdead
  have hout_lt : C.output < n + C.gates.length := by
    by_contra hge
    obtain ⟨x1, hx1⟩ := hf1
    obtain ⟨x', _, _, hev⟩ := hsim x1
    have h0 : C.eval (List.ofFn x') = false := wval_ge C x' C.output (by omega)
    rw [h0] at hev; rw [hx1] at hev; exact Bool.false_ne_true hev
  have heval_all : ∀ x : Fin n → Bool,
      evalWRef (stf.gs'.foldl bstep (List.ofFn x)) (stf.env C.output) = f' x := by
    intro x
    obtain ⟨x', hag, hov', hev⟩ := hsim x
    rw [evalWRef_eq_of_noDead dead (fun w hw => (hdead w hw).1) stf.gs' hgs_nd x x'
      (fun i hi => (hag i hi).symm) (stf.env C.output) (henv_nd C.output hout_lt hout_nd)]
    rw [hval x' hov' C.output hout_lt]
    exact hev
  have hnot_const : ∀ b, stf.env C.output ≠ WRef.const b := by
    intro b hb
    have h0 := heval_all (fun _ => false)
    obtain ⟨x1, hx1⟩ := hf1
    have h1 := heval_all x1
    rw [hb] at h0 h1; simp only [evalWRef] at h0 h1
    rw [hf0] at h0; rw [hx1] at h1
    rw [h0] at h1; exact Bool.false_ne_true h1
  refine ⟨?_, hnot_const⟩
  cases hro : stf.env C.output with
  | const b => exact absurd hro (hnot_const b)
  | wire idx fl =>
    have hidx : idx < n + stf.gs'.length := hbound C.output hout_lt idx fl hro
    have hsz : stf.gs'.length = C.size - (compile n ov C.gates).skipped.card := by
      dsimp only [stf, BinaryCircuit.size] at hcard ⊢; omega
    cases fl with
    | false =>
      refine ⟨⟨stf.gs', idx⟩, hsz.le, fun x => ?_⟩
      have h := heval_all x
      rw [hro] at h; simp only [evalWRef, Bool.false_xor] at h
      exact h
    | true =>
      by_cases hlt : idx < n
      · exfalso
        have h0 := heval_all (fun _ => false)
        rw [hro] at h0; simp only [evalWRef, Bool.true_xor] at h0
        have hget : (stf.gs'.foldl bstep (List.ofFn (fun _ : Fin n => false))).getD idx false = false := by
          rw [foldl_prefix _ _ idx (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        rw [hget, hf0] at h0; exact Bool.false_ne_true h0.symm
      · have hm : idx - n < stf.gs'.length := by omega
        obtain ⟨C', hC'sz, hC'ev⟩ := flip_last_gate (n := n) stf.gs' (idx - n) hm
        refine ⟨C', by omega, fun x => ?_⟩
        rw [hC'ev x]
        have h := heval_all x
        rw [hro] at h
        simp only [evalWRef, Bool.true_xor] at h
        have hadd : n + (idx - n) = idx := by omega
        rw [hadd]
        exact h


private def gate (C : BinaryCircuit) (j : ℕ) := C.gates.getD j ⟨fun _ _ => false,0,0⟩
def strict (n : ℕ) (C : BinaryCircuit) := ∀ j<C.size,(gate C j).left<n+j ∧ (gate C j).right<n+j

def supp (n : ℕ) (C : BinaryCircuit) (w : ℕ) : Finset (Fin n) :=
  if h:w<n then {⟨w,h⟩} else
  if w<n+C.size then
    let g := gate C (w-n)
    (if h:g.left<w then supp n C g.left else ∅)∪(if h:g.right<w then supp n C g.right else ∅)
  else ∅
termination_by w

private theorem supp_raw {n} (C : BinaryCircuit) (i : Fin n) : supp n C i.val={i} := by
  rw [supp,dif_pos i.isLt]

private theorem supp_gate {n} (C : BinaryCircuit) (st : strict n C) (j : ℕ) (hj : j<C.size) :
    supp n C (n+j)=supp n C (gate C j).left∪supp n C (gate C j).right := by
  rw [supp,dif_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  dsimp only
  simp only [(st j hj).1,(st j hj).2,dif_pos]

private theorem agreement {n} (C : BinaryCircuit) (st : strict n C) (x y : Fin n→Bool) (w : ℕ) :
    (∀i∈supp n C w,x i=y i) → wval C x w=wval C y w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro ha
    by_cases raw:w<n
    · let i : Fin n := ⟨w,raw⟩
      exact (wval_input C x i).trans ((ha i (by rw [←show i.val=w from rfl,supp_raw];simp)).trans
        (wval_input C y i).symm)
    by_cases live:w<n+C.size
    · let j:=w-n
      have h:w=n+j := by dsimp [j];omega
      have hj:j<C.gates.length := by change j<C.size;omega
      have le:=st j hj
      have eqn := supp_gate C st j hj
      have hg : gate C j=C.gates[j] := by unfold gate;exact List.getD_eq_getElem _ _ hj
      have ux:=wval_gate C x j hj
      have uy:=wval_gate C y j hj
      rw [←hg] at ux uy
      simp [le.1,le.2] at ux uy
      rw [h,ux,uy]
      rw [h,eqn] at ha
      exact congrArg₂ _ (ih _ (h ▸ le.1) (fun i hi=>ha i (Finset.mem_union_left _ hi)))
        (ih _ (h ▸ le.2) (fun i hi=>ha i (Finset.mem_union_right _ hi)))
    exact (wval_ge C x w (by change n+C.size≤w;omega)).trans (wval_ge C y w (by change n+C.size≤w;omega)).symm

def sensitive {n} (C : BinaryCircuit) (i : Fin n) := ∃ x y : Fin n→Bool,
    (∀ j, j≠i → x j=y j) ∧ C.eval (List.ofFn x)≠C.eval (List.ofFn y)
private theorem in_supp {n} (C : BinaryCircuit) (st : strict n C) (i : Fin n) (h:sensitive C i) :
    i∈supp n C C.output := by
  obtain ⟨x,y,away,diff⟩:=h
  by_contra no
  apply diff
  exact agreement C st x y _ (fun j hj=>away j (fun e=>no (e ▸ hj)))

def mask {n} (pins : Fin n → Bool) (R : Finset (Fin n)) (x : Fin n→Bool) (i : Fin n) := if i∈R then pins i else x i
private def fix {n} (pins : Fin n → Bool) (R : Finset (Fin n)) (w : ℕ) : Option Bool :=
  if h:w<n then (if (⟨w,h⟩:Fin n)∈R then some (pins ⟨w,h⟩) else none) else none

private theorem black_const {n} (C : BinaryCircuit) (st : strict n C) (pins : Fin n → Bool) (R : Finset (Fin n)) (w : ℕ)
    (hw:w<n+C.size) (bl:supp n C w⊆R) : ∃b,(compile n (fix pins R) C.gates).env w=.const b := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases h:w<n
    · let i : Fin n:=⟨w,h⟩
      have hi:i∈R := bl (by change i∈supp n C i.val;rw [supp_raw];simp)
      exact ⟨pins i,(compile_step_props n (fix pins R) C).1 w h (pins i) (by simp [fix,h,hi,i] at *)⟩
    let j:=w-n
    have wj:w=n+j:=by dsimp [j];omega
    have hj:j<C.gates.length := by change j<C.size;omega
    have back:=st j hj
    have prop:=(compile_step_props n (fix pins R) C).2 j hj (gate C j) (by
      simp [gate,List.getD_eq_getElem _ _ hj,List.getElem?_eq_getElem hj])
    rw [wj,supp_gate C st j hj] at bl
    rw [wj]
    apply prop.2.2.2.2.1
    constructor
    · exact Or.inr ⟨back.1,ih _ (by omega) (by omega) (fun i hi=>bl (Finset.mem_union_left _ hi))⟩
    · exact Or.inr ⟨back.2,ih _ (by omega) (by omega) (fun i hi=>bl (Finset.mem_union_right _ hi))⟩

private theorem compiled {n} (C : BinaryCircuit) (pins : Fin n → Bool) (R : Finset (Fin n))
    (f : (Fin n→Bool)→Bool) (spec : ∀x,C.eval (List.ofFn (mask pins R x))=f x)
    (zero : f (fun _=>false)=false) (one : ∃x,f x=true) :
    HasBinarySize n f (C.size-(compile n (fix pins R) C.gates).skipped.card) := by
  let dead : ℕ→Prop := fun w=> ∃i:Fin n,i∈R ∧ i.val=w
  have hd : ∀w,dead w → w<n ∧ (fix pins R w≠none ∨ ∀j(hj:j<C.gates.length),
      (C.gates[j].left=w ∨ C.gates[j].right=w) → fix pins R (n+j)≠none) := by
    rintro w ⟨i,hi,rfl⟩
    exact ⟨i.isLt,Or.inl (by simp [fix,i.isLt,hi])⟩
  have hout : ¬dead C.output ∨ fix pins R C.output≠none := by
    by_cases h:dead C.output
    · obtain ⟨i,hi,e⟩:=h
      exact Or.inr (by rw [←e];simp [fix,i.isLt,hi])
    · exact Or.inl h
  apply (compile_circuit C (fix pins R) dead hd hout f zero one ?_).1
  intro x
  refine ⟨mask pins R x,?_,?_,spec x⟩
  · intro i hi
    have no : i∉R := fun m=>hi ⟨i,m,rfl⟩
    simp [mask,no]
  · intro w b h
    by_cases hw:w<n
    · let i : Fin n:=⟨w,hw⟩
      by_cases hi:i∈R
      · have eb:b=pins i := by simpa [fix,hw,hi,i] using h.symm
        rw [←show i.val=w from rfl,wval_input,eb]
        simp [mask,hi]
      · simp [fix,hw,hi,i] at h
    · simp [fix,hw] at h
theorem used_mixed_restriction_floor {n} (C : BinaryCircuit) (st : strict n C) (pins : Fin n → Bool) (R : Finset (Fin n))
    (z : Fin n) (needed : R ⊆ supp n C C.output) (kept : ¬supp n C C.output ⊆ R)
    (f : (Fin n→Bool)→Bool) (spec : ∀x,C.eval (List.ofFn (mask pins R x))=f x)
    (zero : f (fun _=>false)=false) (one : ∃x,f x=true) :
    HasBinarySize n f (C.size-R.card) := by
  classical
  let P := supp n C
  let G := (Finset.range C.size).image (fun j=>n+j)
  let l := fun w=> (gate C (w-n)).left
  let r := fun w=> (gate C (w-n)).right
  let A := G.filter (fun w=>P (l w)⊆R ∨ P (r w)⊆R)
  have member (w) : w∈G ↔ n≤w ∧ w<n+C.size := by
    constructor
    · intro h;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      have h:=Finset.mem_range.mp hj
      omega
    · rintro ⟨lo,hi⟩
      exact Finset.mem_image.mpr ⟨w-n,Finset.mem_range.mpr (by omega),by omega⟩
  have ends (w) (hw:w∈G) : l w<w ∧ r w<w := by
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hw
    simpa [l,r] using st j (Finset.mem_range.mp hj)
  have shape (w) : (P w).card≤1 ∨ w∈G ∧ l w<w ∧ r w<w ∧ P w=P (l w)∪P (r w) := by
    by_cases h:w<n
    · left
      rw [show P w={⟨w,h⟩} from supp_raw C ⟨w,h⟩];simp
    by_cases k:w∈G
    · obtain ⟨j,hj,wj⟩:=Finset.mem_image.mp k
      refine Or.inr ⟨k,(ends w k).1,(ends w k).2,?_⟩
      subst w
      simpa [P,l,r] using supp_gate C st j (Finset.mem_range.mp hj)
    · left
      have h' : ¬w<n+C.size := by intro x;exact k ((member w).mpr ⟨by omega,x⟩)
      simp [P,supp,h,h']
  have charge : R.card≤A.card := PEqualNP.Outside.L_meta_9740_partial.Decoder.Restriction.erasedCount P R G l r
    C.output (n+C.size) z (fun w hw=>((member w).mp hw).2) ends shape needed kept
  let skipped := (compile n (fix pins R) C.gates).skipped
  have sub : A ⊆ skipped.image (fun j=>n+j) := by
    intro w hw
    obtain ⟨wG,side⟩:=Finset.mem_filter.mp hw
    obtain ⟨j,hj,e⟩:=Finset.mem_image.mp wG
    subst w
    have len : j<C.gates.length := Finset.mem_range.mp hj
    have back:=st j len
    have prop:=(compile_step_props n (fix pins R) C).2 j len (gate C j) (by
      simp [gate,List.getD_eq_getElem _ _ len,List.getElem?_eq_getElem len])
    refine Finset.mem_image.mpr ⟨j,?_,rfl⟩
    rcases side with hl|hr
    · apply prop.2.1
      exact Or.inr ⟨back.1,black_const C st pins R _ (by change _<n+C.gates.length;omega) (by simpa [l,P] using hl)⟩
    · apply prop.2.2.1
      exact Or.inr ⟨back.2,black_const C st pins R _ (by change _<n+C.gates.length;omega) (by simpa [r,P] using hr)⟩
  have skip : R.card ≤ skipped.card := charge.trans ((Finset.card_le_card sub).trans Finset.card_image_le)
  obtain ⟨D,s,e⟩:=compiled C pins R f spec zero one
  exact ⟨D,s.trans (Nat.sub_le_sub_left skip _),e⟩

end BinCircuitCore
end PEqualNP.Outside.L_meta_9740_partial.Decoder.Binary
