import PEqualNP.Defs

namespace Joint98981Topo12
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0
def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]
theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp
theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]
theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]
theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]
theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]
abbrev Word := BitVec 64
def norm (x : Word) := if x.getLsbD 0 then ~~~x else x
def op (d : Fin 4) (x y : Word) : Word :=
  match d.val with
  | 0 => x &&& y
  | 1 => x &&& ~~~y
  | 2 => ~~~x &&& y
  | _ => x ||| y
theorem normNot (w : Word) : norm (~~~w) = norm w := by
  simp [norm,BitVec.getLsbD_not]; split <;> simp_all
theorem normZero : norm (0 : Word) = 0 := by decide
theorem normOnes : norm (BitVec.allOnes 64) = 0 := by decide
theorem normBinary (d : Bool) (x y : Word) :
    ∃ s : Fin 4, norm (if d then x ||| y else x &&& y) = op s (norm x) (norm y) := by
  cases d <;> by_cases hx : x.getLsbD 0 = true <;> by_cases hy : y.getLsbD 0 = true
  · refine ⟨3,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨2,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨1,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨0,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨0,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨1,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨2,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
  · refine ⟨3,?_⟩
    simp [op,norm,hx,hy] <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;> simp [hi] <;> grind
@[local simp] theorem onesR (v : Word) : v &&& (18446744073709551615#64) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (v &&& BitVec.allOnes 64).getLsbD i = v.getLsbD i
  rw [BitVec.getLsbD_and,BitVec.getLsbD_allOnes]; simp [hi]
@[local simp] theorem onesL (v : Word) : (18446744073709551615#64) &&& v = v := by
  rw [BitVec.and_comm,onesR]
theorem opLeft (d : Fin 4) (x : Word) : op d 0 x = 0 ∨ op d 0 x = x := by
  fin_cases d <;> simp [op]
theorem opRight (d : Fin 4) (x : Word) : op d x 0 = 0 ∨ op d x 0 = x := by
  fin_cases d <;> simp [op]
theorem opSame (d : Fin 4) (x : Word) : op d x x = 0 ∨ op d x x = x := by
  fin_cases d <;> simp [op]
inductive Plan (goals : Finset Word) : Nat → Finset Word → Prop
  | stop : Plan goals 0 goals
  | step {k U a b d} (pa : a ≠ 0) (pb : b ≠ 0) (ab : a ≠ b)
      (fresh : op d a b ∉ insert a (insert b U))
      (tail : Plan goals k (insert (op d a b) U)) :
      Plan goals (k+1) (insert a (insert b U))
theorem planProper {k} {G S : Finset Word} (hg : ∀ v ∈ G, v ≠ 0)
    (p : Plan G k S) : ∀ v ∈ S, v ≠ 0 := by
  induction p with
  | stop => exact hg
  | step ha hb ab hf tail ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun v hv => ih v (Finset.mem_insert_of_mem hv)⟩
theorem planSize {k} {G S : Finset Word} (p : Plan G k S) : S.card ≤ k + G.card := by
  induction p with
  | stop => simp
  | @step k U a b d pa pb ab fresh tail ih =>
    have hn : op d a b ∉ U := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem hn] at ih
    have := Finset.card_insert_le (a := a) (s := insert b U)
    have := Finset.card_insert_le (a := b) (s := U)
    omega
theorem getMem (bank : List Word) (j : Nat) : bank.getD j 0 = 0 ∨ bank.getD j 0 ∈ bank := by
  simp only [List.getD_eq_getElem?_getD]; cases h : bank[j]? with
  | none => simp
  | some v => exact Or.inr (List.mem_of_getElem? h)
def charge (g : Gate) : Nat := match g.op with | .not => 0 | _ => 1
def binCount (gs : List Gate) := (gs.map charge).sum
theorem binInputs (bank : List Word) (g : Gate)
    (legal : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : norm (hcsGateVal bank g) ≠ 0) (new : norm (hcsGateVal bank g) ∉ bank.map norm) :
    charge g = 1 ∧ ∃ a ∈ bank.map norm, ∃ b ∈ bank.map norm, ∃ d,
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ norm (hcsGateVal bank g) = op d a b := by
  have mem (i : Nat) : norm (bank.getD i 0) = 0 ∨ norm (bank.getD i 0) ∈ bank.map norm := by
    rcases getMem bank i with h|h
    · left; rw [h,normZero]
    · exact Or.inr (List.mem_map_of_mem h)
  obtain ⟨go,ins⟩ := g
  obtain ⟨hop,hn⟩ := legal
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  cases ins with
  | nil => rcases hop with rfl|rfl|rfl <;> simp [hcsGateVal,norm] at hp
  | cons i rest =>
    rcases hop with hop|hop|rfl
    case inr.inr =>
      simp only [hcsGateVal,List.map_cons,List.headD_cons,normNot] at hp new
      exact False.elim ((mem i).elim hp new)
    all_goals
      cases rest with
      | nil =>
        subst go
        simpa [hcsGateVal] using False.elim ((mem i).elim (by simpa [hcsGateVal] using hp) (by simpa [hcsGateVal] using new))
      | cons j rest =>
        cases rest with
        | cons l ls => simp at hn
        | nil =>
          let a := norm (bank.getD i 0)
          let b := norm (bank.getD j 0)
          have eq : ∃ d, norm (hcsGateVal bank ⟨go,[i,j]⟩) = op d a b := by
            first
            | simpa [hop,hcsGateVal,a,b] using normBinary false (bank.getD i 0) (bank.getD j 0)
            | simpa [hop,hcsGateVal,a,b] using normBinary true (bank.getD i 0) (bank.getD j 0)
          obtain ⟨d,hd⟩ := eq
          rw [hd] at hp new
          have pa : a ≠ 0 := by
            intro ha
            rcases opLeft d b with z|e
            · exact hp (ha ▸ z)
            · rcases mem j with hb|hb
              · exact hp (by rw [ha,e]; exact hb)
              · exact new (by rwa [ha,e])
          have pb : b ≠ 0 := by
            intro hb
            rcases opRight d a with z|e
            · exact hp (hb ▸ z)
            · exact new (by rw [hb,e]; exact (mem i).resolve_left pa)
          have ab : a ≠ b := by
            intro h; rcases opSame d b with z|e
            · exact hp (by rwa [h])
            · exact new (by rw [h,e]; exact (mem j).resolve_left pb)
          exact ⟨by simp [charge,hop],a,(mem i).resolve_left pa,b,(mem j).resolve_left pb,d,pa,pb,ab,hd⟩
theorem extract (G : Finset Word) (good : ∀ v ∈ G, v ≠ 0)
    (bank : List Word) (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (goals : ∀ v ∈ G, v ∈ (gs.foldl hcsStep bank).map norm) :
    ∃ k S, k ≤ binCount gs ∧ Plan G k S ∧ ∀ v ∈ S, v ∈ bank.map norm := by
  induction gs generalizing bank with
  | nil => exact ⟨0,G,by simp [binCount],.stop,goals⟩
  | cons g gs ih =>
    let z := norm (hcsGateVal bank g)
    obtain ⟨k,S,hk,tail,hs⟩ := ih (hcsStep bank g) (fun t h => legal t (List.mem_cons_of_mem _ h)) goals
    have count : binCount (g::gs) = charge g + binCount gs := by simp [binCount]
    have members (v) (h : v ∈ S) : v ∈ bank.map norm ∨ v = z := by simpa [hcsStep,z] using hs v h
    by_cases needed : z ∈ S
    swap
    · exact ⟨k,S,by omega,tail,fun v h => (members v h).resolve_right (fun eq => needed (eq ▸ h))⟩
    by_cases old : z ∈ bank.map norm
    · exact ⟨k,S,by omega,tail,fun v h => (members v h).elim id (fun eq => eq ▸ old)⟩
    obtain ⟨charged,a,ha,b,hb,d,pa,pb,ab,eq⟩ := binInputs bank g (legal g List.mem_cons_self)
      (planProper good tail z needed) old
    let U := S.erase z
    have sub (v) (h : v ∈ U) : v ∈ bank.map norm :=
      (members _ (Finset.mem_erase.mp h).2).resolve_right (Finset.mem_erase.mp h).1
    have undo : insert (op d a b) U = S := by rw [← eq]; exact Finset.insert_erase needed
    have bank' : ∀ v ∈ insert a (insert b U), v ∈ bank.map norm := by simpa only [Finset.forall_mem_insert] using ⟨ha,hb,sub⟩
    exact ⟨k+1,_,by omega,Plan.step pa pb ab (fun h => old (by rw [show z = op d a b from eq]; exact bank' _ h)) (undo ▸ tail),bank'⟩
def changeAt (w : Word) (i j : Nat) := w.getLsbD i ≠ w.getLsbD j
theorem changeJoin {i j} {a b : Word} {d : Fin 4} (h : changeAt (op d a b) i j)
    (hi : i < 64) (hj : j < 64) : changeAt a i j ∨ changeAt b i j := by
  contrapose! h
  obtain ⟨ha,hb⟩ := h
  simp only [changeAt,not_ne_iff] at ha hb ⊢
  fin_cases d <;> simp only [op,Fin.reduceFinMk,BitVec.getLsbD_and,BitVec.getLsbD_or,
    BitVec.getLsbD_not,hi,hj,decide_true,Bool.true_and,ha,hb]
def validChange (w : Word) (i j : Fin 64) := changeAt w i.val j.val
theorem backwardRise {k} {i j : Fin 64} {G S : Finset Word} (p : Plan G k S)
    (hit : ∃ w ∈ G, validChange w i j) : ∃ w ∈ S, validChange w i j := by
  induction p with
  | stop => exact hit
  | @step k U a b d pa pb ab fresh tail ih =>
    obtain ⟨w,hw,h⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases changeJoin h i.isLt j.isLt with ha | hb
      · exact ⟨a,by simp,ha⟩
      · exact ⟨b,by simp,hb⟩
    · exact ⟨w,by simp [hw],h⟩
def uniqueAt (S : Finset Word) (x w : Word) : Prop :=
  ∃ i j : Fin 64, validChange w i j ∧ ∀ z ∈ S, validChange z i j → z = x
def routed (G S : Finset Word) (x y : Word) (i j : Fin 64) : Prop :=
  (∃ w ∈ G, validChange w i j) ∧ ∀ z ∈ S, validChange z i j → z = x ∨ z = y
def tripleAt (G S : Finset Word) (x y : Word) : Prop :=
  ∃ i j l : Fin 64, routed G S x y i j ∧ routed G S x y j l ∧ routed G S x y i l
theorem degree {g h : Word} (different : g ≠ h)
    {k : Nat} {S F : Finset (Word)} (p : Plan {g,h} k S)
    (single : ∀ x ∈ F, ∀ w ∈ ({g,h} : Finset _), uniqueAt S x w)
    (pairs : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → tripleAt {g,h} S x y) :
    F.card + S.card ≤ k + 2 := by
  induction p generalizing F with
  | stop =>
    have empty : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,_,hg,one⟩ := single x hx g (by simp)
      obtain ⟨_,_,hh,two⟩ := single x hx h (by simp)
      exact different ((one g (by simp) hg).trans (two h (by simp) hh).symm)
    simp [empty,different]
  | @step k U a b d pa pb ab fresh tail ih =>
    classical
    let P : Finset (Word) := {a,b}
    let kept := P ∩ U
    let E := F \ kept
    let z := op d a b
    let tag (x : Word) := if x ∈ P then z else x
    have fsub {x} (hx : x ∈ E) : x ∈ F := (Finset.mem_sdiff.mp hx).1
    have pass {w i j} (hw : w ∈ insert z U) (up : validChange w i j) :
        ∃ v ∈ insert a (insert b U), validChange v i j ∧ ∀ x ∈ E, v = x → w = tag x := by
      rcases Finset.mem_insert.mp hw with rfl | hu
      · rcases changeJoin up i.isLt j.isLt with ha | hb
        · exact ⟨a,by simp,ha,fun x _ eq => by subst x; simp [tag,P]⟩
        · exact ⟨b,by simp,hb,fun x _ eq => by subst x; simp [tag,P]⟩
      · refine ⟨w,by simp [hu],up,?_⟩
        intro x hx eq
        subst x
        have hP : w ∉ P := fun hp => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr ⟨hp,hu⟩)
        simp [tag,hP]
    have one {x goal} (hx : x ∈ E) (req : uniqueAt (insert a (insert b U)) x goal) :
        uniqueAt (insert z U) (tag x) goal := by
      obtain ⟨i,j,hg,only⟩ := req
      refine ⟨i,j,hg,?_⟩
      intro w hw hup
      obtain ⟨v,hv,up,route⟩ := pass hw hup
      exact route x hx (only v hv up)
    have two {x y} (hx : x ∈ E) (hy : y ∈ E) (ne : x ≠ y) :
        tripleAt {g,h} (insert z U) (tag x) (tag y) := by
      obtain ⟨i,j,l,hij,hjl,hil⟩ := pairs x (fsub hx) y (fsub hy) ne
      have lift {i j} (edge : routed {g,h} (insert a (insert b U)) x y i j) :
          routed {g,h} (insert z U) (tag x) (tag y) i j := by
        refine ⟨edge.1,?_⟩
        intro w hw up
        obtain ⟨v,hv,change,route⟩ := pass hw up
        exact (edge.2 v hv change).imp (route x hx) (route y hy)
      exact ⟨i,j,l,lift hij,lift hjl,lift hil⟩
    have inj : Set.InjOn tag E := by
      intro x hx y hy eq
      by_contra ne
      obtain ⟨i,j,l,hij,hjl,hil⟩ := two hx hy ne
      have force {i j} (edge : routed {g,h} (insert z U) (tag x) (tag y) i j) :
          validChange (tag x) i j := by
        obtain ⟨v,hv,change⟩ := backwardRise tail edge.1
        have vtag : v = tag x := (edge.2 v hv change).elim id (fun h => h.trans eq.symm)
        rwa [← vtag]
      have p := force hij
      have q := force hjl
      have r := force hil
      simp only [validChange,changeAt] at p q r
      exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a ≠ c → False) _ _ _ p q r
    have next := ih (F := E.image tag) (by
      intro v hv w hw
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      exact one hx (single x (fsub hx) w hw)) (by
      intro v hv w hw ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      exact two hx hy (fun e => ne (congrArg tag e)))
    have cardTag : (E.image tag).card = E.card := Finset.card_image_of_injOn inj
    have hzu : z ∉ U := fun hz => fresh (by simp [z] at hz; simp [hz])
    rw [cardTag,Finset.card_insert_of_notMem hzu] at next
    have split := Finset.card_sdiff_add_card_inter F kept
    have small : (F ∩ kept).card ≤ kept.card := Finset.card_le_card Finset.inter_subset_right
    have both := Finset.card_union_add_card_inter P U
    have pc : P.card = 2 := by simp [P,ab]
    have eq : P ∪ U = insert a (insert b U) := by ext; simp [P,or_assoc]
    change E.card + (F ∩ kept).card = F.card at split
    change (P ∪ U).card + kept.card = P.card + U.card at both
    rw [eq,pc] at both
    omega
def kept (a b : Word) (ka kb : Bool) (xs : List (Word)) :=
  xs.filter fun x => (ka || x != a) && (kb || x != b)
theorem keptSet {a b : Word} {U : Finset (Word)} {xs : List (Word)}
    (eq : xs.toFinset = insert a (insert b U)) (ab : a ≠ b) :
    (kept a b (decide (a ∈ U)) (decide (b ∈ U)) xs).toFinset = U := by
  ext x
  simp only [kept,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,bne_iff_ne]
  have hx : x ∈ xs ↔ x = a ∨ x = b ∨ x ∈ U := by rw [← List.mem_toFinset,eq]; simp
  grind
def branchChoices (xs : List (Word)) (visit : Word → Word → Fin 4 → Bool → Bool → List (Word) → Bool) :=
  xs.any fun a => xs.any fun b => a.toNat < b.toNat &&
    (List.finRange 4).any fun d =>
      let z := op d a b
      !(xs.contains z) && (z != 0) &&
      [false,true].any fun ka => [false,true].any fun kb =>
        visit a b d ka kb (z :: kept a b ka kb xs)
def swapOp (d : Fin 4) : Fin 4 := match d.val with | 1 => 2 | 2 => 1 | _ => d
theorem opComm (d : Fin 4) (a b : Word) : op (swapOp d) b a = op d a b := by
  fin_cases d <;> simp [op,swapOp,BitVec.and_comm,BitVec.or_comm]
theorem stepBranches {k} {G : Finset (Word)} {xs : List (Word)}
    (p : Plan G (k+1) xs.toFinset) (good : ∀ w ∈ G, w ≠ 0) (nd : xs.Nodup)
    (visit : Word → Word → Fin 4 → Bool → Bool → List (Word) → Bool)
    (ih : ∀ a b d ka kb ys, ys.Nodup → Plan G k ys.toFinset → visit a b d ka kb ys = true) :
    branchChoices xs visit = true := by
  generalize heq : xs.toFinset = S at p
  cases p with
  | @step _ U a b d pa pb ab fresh tail =>
    have advance (d : Fin 4) (a b : Word) (ab : a.toNat < b.toNat) (eq : xs.toFinset = insert a (insert b U))
        (fresh : op d a b ∉ insert a (insert b U))
        (tail : Plan G k (insert (op d a b) U)) : branchChoices xs visit = true := by
      let z := op d a b
      have hp := planProper good tail z (Finset.mem_insert_self ..)
      have xa : a ∈ xs := by rw [← List.mem_toFinset,eq]; simp
      have xb : b ∈ xs := by rw [← List.mem_toFinset,eq]; simp
      have hz : z ∉ xs := by simpa only [← List.mem_toFinset,eq] using fresh
      simp only [branchChoices,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true',bne_iff_ne]
      have hzf : xs.contains (op d a b) = false := by simpa [z] using hz
      have ne : a ≠ b := fun e => (ne_of_lt ab) (congrArg BitVec.toNat e)
      refine ⟨a,xa,b,xb,ab,d,by simp,⟨hzf,hp⟩,decide (a ∈ U),by cases h : decide (a ∈ U) <;> simp,
        decide (b ∈ U),by cases h : decide (b ∈ U) <;> simp,?_⟩
      apply ih
      · apply List.nodup_cons.mpr
        exact ⟨fun h => hz (List.mem_filter.mp h).1,nd.filter _⟩
      · simpa only [List.toFinset_cons,keptSet eq ne] using tail
    have abn : a.toNat ≠ b.toNat := fun e => ab (BitVec.eq_of_toNat_eq e)
    rcases lt_or_gt_of_ne abn with h | h
    · exact advance d a b h heq fresh tail
    · apply advance (swapOp d) b a h
      · simpa [Finset.insert_comm] using heq
      · simpa only [opComm d a b,Finset.insert_comm b a] using fresh
      · rwa [opComm d a b]
theorem stopWords {g h : Word} {xs : List (Word)} (p : Plan {g,h} 0 xs.toFinset) :
    (xs.contains g && xs.contains h) = true := by
  generalize eq : xs.toFinset = S at p
  cases p
  simp only [Bool.and_eq_true,List.contains_iff_mem,← List.mem_toFinset,eq]; simp
def field (w offset width : Nat) := (w >>> offset) % (2^width)
def rowAt (w start : Nat) : Fin 64 := ⟨field w start 6, Nat.mod_lt _ (by decide)⟩
def riseB (w : Word) (i j : Fin 64) := w.getLsbD i.val != w.getLsbD j.val
theorem riseSpec {w : Word} {i j : Fin 64} : riseB w i j = true ↔ validChange w i j := by
  simp [riseB,validChange,changeAt]
def singleOK (xs : List (Word)) (x g : Word) (code : Nat) :=
  let i := rowAt code 0
  let j := rowAt code 6
  riseB g i j && xs.all (fun w => !(riseB w i j) || w == x)
theorem singleSound {xs x g c} (ok : @singleOK xs x g c = true) :
    uniqueAt xs.toFinset x g := by
  simp only [singleOK,Bool.and_eq_true,riseSpec,List.all_eq_true] at ok
  refine ⟨_,_,ok.1,?_⟩
  intro w hw up
  have test := ok.2 w (List.mem_toFinset.mp hw)
  simpa [riseSpec.mpr up] using test
def tripleOK (xs : List (Word)) (x y g h : Word) (code : Nat) :=
  let i := rowAt code 0
  let j := rowAt code 6
  let l := rowAt code 12
  let edge (i j : Fin 64) :=
    (riseB g i j || riseB h i j) && xs.all (fun w => !(riseB w i j) || (w == x || w == y))
  edge i j && edge j l && edge i l
theorem tripleSound {xs x y g h c} (ok : tripleOK xs x y g h c = true) :
    tripleAt {g,h} xs.toFinset x y := by
  have convert (i j : Fin 64) (e : ((riseB g i j || riseB h i j) && xs.all
      (fun w => !(riseB w i j) || (w == x || w == y))) = true) :
      routed {g,h} xs.toFinset x y i j := by
    obtain ⟨hit,route⟩ := Bool.and_eq_true_iff.mp e
    constructor
    · rcases Bool.or_eq_true_iff.mp hit with f|s
      · exact ⟨g,by simp,riseSpec.mp f⟩
      · exact ⟨h,by simp,riseSpec.mp s⟩
    · intro w hw up
      simpa [riseSpec.mpr up] using List.all_eq_true.mp route w (List.mem_toFinset.mp hw)
  simp only [tripleOK,Bool.and_eq_true] at ok
  exact ⟨_,_,_,convert _ _ (Bool.and_eq_true_iff.mpr ⟨ok.1.1.1,ok.1.1.2⟩),
    convert _ _ (Bool.and_eq_true_iff.mpr ⟨ok.1.2.1,ok.1.2.2⟩),
    convert _ _ (Bool.and_eq_true_iff.mpr ⟨ok.2.1,ok.2.2⟩)⟩
def pairIndex (i j : Nat) := (max i j) * ((max i j)-1) / 2 + min i j
def rejected (g h : Word) (fuel : Nat) (xs : List (Word)) (c : Nat) :=
  if xs.length > fuel + 2 then true
  else if c % 4 == 1 then
    let i := rowAt c 2
    let j := rowAt c 8
    (riseB g i j || riseB h i j) && xs.all (fun w => !(riseB w i j))
  else if c % 4 == 2 then
    let fs := xs.filter (fun w => c.testBit (2 + xs.idxOf w))
    (fs.length + xs.length > fuel+2) &&
      (fs.all fun w =>
        let i := fs.idxOf w
        singleOK xs w g (c >>> (18 + i*24)) && singleOK xs w h (c >>> (30+i*24))) &&
      (fs.all fun x => fs.all fun y =>
        x == y || tripleOK xs x y g h (c >>> (18+24*fs.length+18*pairIndex (fs.idxOf x) (fs.idxOf y))))
  else false
theorem rejectSound {g h : Word} {xs : List (Word)} {k cap c : Nat}
    (ne : g ≠ h) (nd : xs.Nodup) (hk : k ≤ cap) (p : Plan {g,h} k xs.toFinset) :
    rejected g h cap xs c = false := by
  have size := planSize p
  have gc : ({g,h} : Finset _).card ≤ 2 := Finset.card_le_two
  rw [List.toFinset_card_of_nodup nd] at size
  unfold rejected
  split
  · omega
  split
  · apply Bool.eq_false_iff.mpr
    intro check
    simp only [Bool.and_eq_true,Bool.or_eq_true,riseSpec,List.all_eq_true,Bool.not_eq_true'] at check
    obtain ⟨hit,absent⟩ := check
    have reach := backwardRise p (hit.elim (fun hg => ⟨g,by simp,hg⟩) (fun hh => ⟨h,by simp,hh⟩))
    obtain ⟨w,hw,up⟩ := reach
    simpa [absent w (List.mem_toFinset.mp hw)] using riseSpec.mpr up
  split
  · apply Bool.eq_false_iff.mpr
    intro check
    let fs := xs.filter fun w => c.testBit (2 + xs.idxOf w)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at check
    obtain ⟨⟨excess,each⟩,two⟩ := check
    have proof := degree (F := fs.toFinset) ne p (by
      intro x hx w hw
      have checks := each x (List.mem_toFinset.mp hx)
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact singleSound checks.1
      · obtain rfl := Finset.mem_singleton.mp hw
        exact singleSound checks.2) (by
      intro x hx y hy hxy
      exact tripleSound ((two x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)).resolve_left hxy))
    rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup (nd.filter _)] at proof
    change fs.length + xs.length > cap+2 at excess
    change fs.length + xs.length ≤ k+2 at proof
    omega
  · rfl
def Excluded (g h : Word) (fuel : Nat) (xs : List (Word)) :=
  ∀ k, k ≤ fuel → Plan {g,h} k xs.toFinset → False
def branchKey (xs : List (Word)) (a b : Word) (d : Fin 4) (ka kb : Bool) :=
  (((xs.idxOf a * xs.length + xs.idxOf b)*4 + d.val)*2 + ka.toNat)*2 + kb.toNat
def scan (g h : Word) (cap : Nat) (xs : List (Word)) (data : Array Nat)
    (known : List (List (Word))) :=
  branchChoices xs (fun a b d ka kb ys =>
    !(rejected g h cap ys (data[branchKey xs a b d ka kb]?.getD 0)) && !(known.contains ys))
theorem nodeExcluded {g h : Word} {cap : Nat} {xs : List (Word)} {data known}
    (ne : g ≠ h) (good : ∀ v ∈ ({g,h} : Finset _), v ≠ 0) (nd : xs.Nodup)
    (stop : (xs.contains g && xs.contains h) = false)
    (next : ∀ ys ∈ known, Excluded g h cap ys)
    (checked : scan g h cap xs data known = false) : Excluded g h (cap+1) xs := by
  intro k hk run
  cases k with
  | zero => have := stopWords run; simp_all
  | succ k =>
    have search := stepBranches run good nd
      (fun a b d ka kb ys => !(rejected g h cap ys (data[branchKey xs a b d ka kb]?.getD 0)) && !(known.contains ys))
      (by
        intro a b d ka kb ys hnd hp
        have no := rejectSound (c := (data[branchKey xs a b d ka kb]?.getD 0)) ne hnd (by omega : k ≤ cap) hp
        have absent : ys ∉ known := fun mem => next _ mem k (by omega) hp
        simp [no,absent])
    change scan g h cap xs data known = true at search
    simp_all
def nondecreasing (w : Word) : Prop := w.getLsbD 0 = true → w.getLsbD 63 = true
theorem binaryOrder (bank : List Word) (g : Gate)
    (ok : ∀ v ∈ bank, nondecreasing v) (hop : g.op = .and ∨ g.op = .or) :
    nondecreasing (hcsGateVal bank g) := by
  have combine {a b : Word} (x : nondecreasing a) (y : nondecreasing b) :
      nondecreasing (a &&& b) ∧ nondecreasing (a ||| b) := by
    simp only [nondecreasing,BitVec.getLsbD_and,BitVec.getLsbD_or,Bool.and_eq_true,Bool.or_eq_true] at *
    exact ⟨fun h => ⟨x h.1,y h.2⟩,fun h => h.imp x y⟩
  have args : ∀ v ∈ g.inputs.map (fun j => bank.getD j 0), nondecreasing v := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    rcases getMem bank j with h|h
    · rw [h]; unfold nondecreasing; decide
    · exact ok _ h
  have folds (xs : List Word) (h : ∀ v ∈ xs, nondecreasing v) :
      nondecreasing (xs.foldr (· &&& ·) (BitVec.allOnes 64)) ∧ nondecreasing (xs.foldr (· ||| ·) 0) := by
    induction xs with
    | nil => unfold nondecreasing; decide
    | cons v xs ih =>
      have prev := ih (fun w hw => h w (by simp [hw]))
      have head := h v (by simp)
      exact ⟨(combine head prev.1).1,(combine head prev.2).2⟩
  rcases hop with h|h <;> simp only [hcsGateVal,h] <;> first | exact (folds _ args).1 | exact (folds _ args).2
theorem countLe (gs : List Gate) : binCount gs ≤ gs.length := by
  induction gs with
  | nil => simp [binCount]
  | cons g gs ih =>
    have hc : charge g ≤ 1 := by cases g with | mk o l => cases o <;> simp [charge]
    have eq : binCount (g::gs) = charge g + binCount gs := by simp [binCount]
    rw [eq,List.length_cons]; omega
theorem countStrictOrOrdered (gs : List Gate) (bank : List Word)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp))
    (start : ∀ v ∈ bank, nondecreasing v) :
    binCount gs < gs.length ∨ ∀ v ∈ gs.foldl hcsStep bank, nondecreasing v := by
  induction gs generalizing bank with
  | nil => exact Or.inr start
  | cons g gs ih =>
    have allowed := legal g (by simp)
    have eq : binCount (g::gs) = charge g + binCount gs := by simp [binCount]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at allowed
    by_cases hn : g.op = .not
    · left; have hz : charge g = 0 := by simp [charge,hn]
      have := countLe gs
      simp only [eq,List.length_cons,hz,zero_add]; omega
    · have hop : g.op = .and ∨ g.op = .or := by grind
      have hx : ∀ v ∈ hcsStep bank g, nondecreasing v := by
        simpa only [hcsStep,List.forall_mem_append,List.forall_mem_singleton] using
          And.intro start (binaryOrder bank g start hop)
      rcases ih (hcsStep bank g) (fun q h => legal q (by simp [h])) hx with lt|ord
      · left; rcases hop with e|e <;> simp only [eq,charge,e,List.length_cons] <;> omega
      · exact Or.inr ord
inductive Supply (G : Finset Word) : Nat → Finset Word → Prop
  | stop {S} (sub : G ⊆ S) : Supply G 0 S
  | step {k S a b d} (ha : a ∈ S) (hb : b ∈ S)
      (tail : Supply G k (insert (op d a b) S)) : Supply G (k+1) S
theorem supplyLarger {G S R : Finset Word} {k} (sub : S ⊆ R) (p : Supply G k S) : Supply G k R := by
  induction p generalizing R with
  | stop h => exact .stop (h.trans sub)
  | step ha hb rest ih =>
    exact .step (sub ha) (sub hb) (ih (Finset.insert_subset_insert _ sub))
theorem supplyPlan {G S : Finset Word} {k} (good : ∀ w ∈ G, w ≠ 0) (p : Supply G k S) :
    ∃ j U, j ≤ k ∧ Plan G j U ∧ U ⊆ S := by
  induction p with
  | stop sub => exact ⟨0,G,by omega,.stop,sub⟩
  | @step k S a b d ha hb tail ih =>
    obtain ⟨j,T,cap,plan,sub⟩ := ih
    let z := op d a b
    have member {w} (hw : w ∈ T) : w = z ∨ w ∈ S := Finset.mem_insert.mp (sub hw)
    by_cases need : z ∈ T
    swap
    · exact ⟨j,T,by omega,plan,fun _ h => (member h).resolve_left (fun eq => need (eq ▸ h))⟩
    by_cases old : z ∈ S
    · exact ⟨j,T,by omega,plan,fun _ h => (member h).elim (fun e => e ▸ old) id⟩
    have nz := planProper good plan z need
    have pa : a ≠ 0 := by
      rintro rfl
      exact (opLeft d b).elim nz (fun eq => old (by change op _ _ _ ∈ S; rw [eq]; exact hb))
    have pb : b ≠ 0 := by
      rintro rfl
      exact (opRight d a).elim nz (fun eq => old (by change op _ _ _ ∈ S; rw [eq]; exact ha))
    have ab : a ≠ b := by
      rintro rfl
      exact (opSame d a).elim nz (fun eq => old (by change op _ _ _ ∈ S; rw [eq]; exact ha))
    let U := T.erase z
    have small : U ⊆ S := by
      intro w hw
      exact (member (Finset.mem_erase.mp hw).2).resolve_left (Finset.mem_erase.mp hw).1
    have bank : insert a (insert b U) ⊆ S := Finset.insert_subset ha (Finset.insert_subset hb small)
    have eq : insert z U = T := Finset.insert_erase need
    exact ⟨j+1,_,by omega,.step pa pb ab (fun h => old (bank h)) (eq ▸ plan),bank⟩
def proj (m : Word) (r : Fin 64) (v : Word) :=
  (if v.getLsbD r.val then ~~~v else v) &&& m
theorem projOp (m : Word) (r : Fin 64) (d : Fin 4) (a b : Word) :
    ∃ t : Fin 4, proj m r (op d a b) = op t (proj m r a) (proj m r b) := by
  fin_cases d <;> cases ha : a.getLsbD r.val <;> cases hb : b.getLsbD r.val <;>
    first
    | refine ⟨0,?_⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [op,Fin.reduceFinMk,proj,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,ha,hb,
        hi,r.isLt,decide_true,Bool.true_and,Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_true,
        Bool.and_false,Bool.or_true,Bool.or_false,Bool.true_or,Bool.false_or,ite_true,ite_false,
        Bool.false_eq_true] <;> grind
    | refine ⟨1,?_⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [op,proj,hi,r.isLt,ha,hb] <;> grind
    | refine ⟨2,?_⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [op,proj,hi,r.isLt,ha,hb] <;> grind
    | refine ⟨3,?_⟩; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [op,proj,hi,r.isLt,ha,hb] <;> grind
def flats (P : Word → Word) (S : Finset Word) := S.filter fun w => P w = 0
def projected (P : Word → Word) (S : Finset Word) := insert 0 (S.image P)
theorem flatInsert {P : Word → Word} {a : Word} {U : Finset Word} (h : a ∉ U) :
    (flats P (insert a U)).card = (flats P U).card + (if P a = 0 then 1 else 0) := by
  unfold flats
  rw [Finset.filter_insert]
  split <;> rename_i ha
  · rw [Finset.card_insert_of_notMem (fun hmem => h (Finset.mem_filter.mp hmem).1)]
  · omega
theorem flatLe (P : Word → Word) (a : Word) (U : Finset Word) :
    (flats P (insert a U)).card ≤ (flats P U).card + (if P a = 0 then 1 else 0) := by
  by_cases h : a ∈ U
  · rw [Finset.insert_eq_of_mem h]; omega
  · rw [flatInsert h]
theorem projectPlan {G S : Finset Word} {k} (run : Plan G k S) (P : Word → Word)
    (hom : ∀ (d : Fin 4) a b, ∃ t, P (op d a b) = op t (P a) (P b)) :
    ∃ cost, cost + (flats P S).card ≤ k + (flats P G).card ∧
      Supply (G.image P) cost (projected P S) := by
  induction run with
  | stop => exact ⟨0,by omega,.stop (Finset.subset_insert ..)⟩
  | @step k U a b d pa pb ab fresh tail ih =>
    let z := op d a b
    obtain ⟨cost,cap,built⟩ := ih
    obtain ⟨t,eq⟩ := hom d a b
    have hn : z ∉ U := fun h => fresh (by simp [z] at h ⊢; tauto)
    change cost + (flats P (insert z U)).card ≤ _ at cap
    change Supply _ cost (projected P (insert z U)) at built
    rw [flatInsert hn] at cap
    have ca := flatLe P a (insert b U)
    have cb := flatLe P b U
    let src := projected P (insert a (insert b U))
    have za : P a ∈ src := by simp [src,projected]
    have zb : P b ∈ src := by simp [src,projected]
    have z0 : (0 : Word) ∈ src := by simp [src,projected]
    have base : projected P U ⊆ src := by
      apply Finset.insert_subset_insert
      apply Finset.image_subset_image
      exact (Finset.subset_insert b U).trans (Finset.subset_insert a _)
    have pass {R : Finset Word} (sub : src ⊆ R) (mem : P z ∈ R) :
        projected P (insert z U) ⊆ R := by
      intro w hw
      simp only [projected,Finset.image_insert,Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hw
      · exact sub z0
      · exact mem
      · exact sub (base (Finset.mem_insert_of_mem hw))
    by_cases simple : P a = 0 ∨ P b = 0
    · have usable : P z ∈ src := by
        change P (op d a b) ∈ src
        rw [eq]
        rcases simple with ha|hb
        · rw [ha]; exact (opLeft t (P b)).elim (fun e => by rw [e]; exact z0) (fun e => by rw [e]; exact zb)
        · rw [hb]; exact (opRight t (P a)).elim (fun e => by rw [e]; exact z0) (fun e => by rw [e]; exact za)
      refine ⟨cost,?_,supplyLarger (pass (fun _ h => h) usable) built⟩
      by_cases ha : P a = 0 <;> by_cases hb : P b = 0 <;>
        simp only [ha,hb,ite_true,ite_false] at ca cb simple
      all_goals first
        | have hz : P z = 0 := by simpa [z,eq,ha,hb] using opSame t (0 : Word)
          simp [hz] at cap; omega
        | omega
        | tauto
    · obtain ⟨ha,hb⟩ := not_or.mp simple
      simp only [ha,hb,ite_false] at ca cb
      refine ⟨cost+1,by omega,(Supply.step (d := t) za zb (supplyLarger (pass (Finset.subset_insert ..) ?_) built))⟩
      exact Finset.mem_insert.mpr (Or.inl eq)
def Lower (g h : Word) (lb : Nat) (base : List Word) :=
  ∀ t, t < lb → ¬ Supply {g,h} t (0::base).toFinset
theorem planSupply {G S : Finset Word} {k} (p : Plan G k S) : Supply G k S := by
  induction p with
  | stop => exact .stop (fun _ h => h)
  | @step k U a b d ha hb ab fresh tail ih =>
    refine .step (d := d) (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) (supplyLarger ?_ ih)
    apply Finset.insert_subset_insert
    exact (Finset.subset_insert b U).trans (Finset.subset_insert a _)
def lanePattern : Nat := (0x1 * ((2 ^ 4096 - 1) / (2 ^ 64 - 1)))
def laneHigh : Nat := (0x8000000000000000 * ((2 ^ 4096 - 1) / (2 ^ 64 - 1)))
def laneLow : Nat := (0x7fffffffffffffff * ((2 ^ 4096 - 1) / (2 ^ 64 - 1)))
def full64 : Nat := 0xffffffffffffffff
def spreadM32 : Nat := ((((((0xffffffff * 2 ^ 64 + 0x0) * 2 ^ 64 + 0x0) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * 2 ^ 256 + (0x0 * ((2 ^ 256 - 1) / (2 ^ 64 - 1)))) * 2 ^ 512 + (0x0 * ((2 ^ 512 - 1) / (2 ^ 64 - 1)))) * 2 ^ 1024 + ((0x0 * ((2 ^ 512 - 1) / (2 ^ 64 - 1))) * 2 ^ 512 + ((0x0 * ((2 ^ 256 - 1) / (2 ^ 64 - 1))) * 2 ^ 256 + ((0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1))) * 2 ^ 128 + (0x0 * 2 ^ 64 + 0xffffffff)))))
def spreadM16 : Nat := ((((((0xffff * 2 ^ 64 + 0x0) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * 2 ^ 192 + (0x0 * ((2 ^ 192 - 1) / (2 ^ 64 - 1)))) * 2 ^ 384 + (0x0 * ((2 ^ 384 - 1) / (2 ^ 64 - 1)))) * 2 ^ 768 + (((0x0 * ((2 ^ 192 - 1) / (2 ^ 64 - 1))) * 2 ^ 192 + ((0xffff * 2 ^ 64 + 0x0) * 2 ^ 64 + 0x0)) * 2 ^ 384 + (0x0 * ((2 ^ 384 - 1) / (2 ^ 64 - 1))))) * 2 ^ 1536 + (((0x0 * ((2 ^ 384 - 1) / (2 ^ 64 - 1))) * 2 ^ 384 + (((0x0 * 2 ^ 64 + 0xffff) * 2 ^ 64 + 0x0) * 2 ^ 192 + (0x0 * ((2 ^ 192 - 1) / (2 ^ 64 - 1))))) * 2 ^ 768 + ((0x0 * ((2 ^ 384 - 1) / (2 ^ 64 - 1))) * 2 ^ 384 + ((0x0 * ((2 ^ 192 - 1) / (2 ^ 64 - 1))) * 2 ^ 192 + ((0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1))) * 2 ^ 64 + 0xffff)))))
def spreadM8 : Nat := ((((((0xff * 2 ^ 64 + 0x0) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * 2 ^ 256 + (0x0 * ((2 ^ 256 - 1) / (2 ^ 64 - 1)))) * 2 ^ 448 + (((0xff * 2 ^ 64 + 0x0) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * 2 ^ 192 + (0x0 * ((2 ^ 192 - 1) / (2 ^ 64 - 1))))) * 2 ^ 896 + ((((0x0 * 2 ^ 64 + 0xff) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * 2 ^ 192 + (0x0 * ((2 ^ 192 - 1) / (2 ^ 64 - 1)))) * 2 ^ 448 + (((0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1))) * 2 ^ 128 + (0xff * 2 ^ 64 + 0x0)) * 2 ^ 192 + (0x0 * ((2 ^ 192 - 1) / (2 ^ 64 - 1)))))) * 2 ^ 1792 + (((((0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1))) * 2 ^ 128 + (0x0 * 2 ^ 64 + 0xff)) * 2 ^ 192 + (0x0 * ((2 ^ 192 - 1) / (2 ^ 64 - 1)))) * 2 ^ 448 + ((0x0 * ((2 ^ 256 - 1) / (2 ^ 64 - 1))) * 2 ^ 192 + ((0xff * 2 ^ 64 + 0x0) * 2 ^ 64 + 0x0))) * 2 ^ 896 + (((0x0 * ((2 ^ 256 - 1) / (2 ^ 64 - 1))) * 2 ^ 192 + ((0x0 * 2 ^ 64 + 0xff) * 2 ^ 64 + 0x0)) * 2 ^ 448 + ((0x0 * ((2 ^ 256 - 1) / (2 ^ 64 - 1))) * 2 ^ 192 + ((0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1))) * 2 ^ 64 + 0xff)))))
def spreadM4 : Nat := (((((0xf * 2 ^ 64 + 0x0) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * ((2 ^ 1024 - 1) / (2 ^ 256 - 1))) * 2 ^ 960 + ((((0xf * 2 ^ 64 + 0x0) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * ((2 ^ 512 - 1) / (2 ^ 256 - 1))) * 2 ^ 448 + (((0xf * 2 ^ 64 + 0x0) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * 2 ^ 192 + ((0xf * 2 ^ 64 + 0x0) * 2 ^ 64 + 0x0)))) * 2 ^ 1920 + (((((0x0 * 2 ^ 64 + 0xf) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * ((2 ^ 512 - 1) / (2 ^ 256 - 1))) * 2 ^ 448 + (((0x0 * 2 ^ 64 + 0xf) * 2 ^ 128 + (0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1)))) * 2 ^ 192 + ((0x0 * 2 ^ 64 + 0xf) * 2 ^ 64 + 0x0))) * 2 ^ 960 + ((((0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1))) * 2 ^ 128 + (0xf * 2 ^ 64 + 0x0)) * ((2 ^ 512 - 1) / (2 ^ 256 - 1))) * 2 ^ 448 + (((0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1))) * 2 ^ 128 + (0xf * 2 ^ 64 + 0x0)) * 2 ^ 192 + ((0x0 * ((2 ^ 128 - 1) / (2 ^ 64 - 1))) * 2 ^ 64 + 0xf)))))
def spreadM2 : Nat := (((0x3 * 2 ^ 64 + 0x0) * ((2 ^ 2048 - 1) / (2 ^ 128 - 1))) * 2 ^ 1984 + (((0x3 * 2 ^ 64 + 0x0) * ((2 ^ 1024 - 1) / (2 ^ 128 - 1))) * 2 ^ 960 + (((0x3 * 2 ^ 64 + 0x0) * ((2 ^ 512 - 1) / (2 ^ 128 - 1))) * 2 ^ 448 + (((0x3 * 2 ^ 64 + 0x0) * ((2 ^ 256 - 1) / (2 ^ 128 - 1))) * 2 ^ 192 + ((0x3 * 2 ^ 64 + 0x0) * 2 ^ 64 + 0x3)))))
def spreadM1 : Nat := lanePattern
def rowSpread (x : Nat) : Nat :=
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 2016)) spreadM32
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 1008)) spreadM16
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 504)) spreadM8
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 252)) spreadM4
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 126)) spreadM2
  Nat.land (Nat.lor x (Nat.shiftLeft x 63)) spreadM1
def diffPairs (w : Nat) : Nat :=
  let rs := rowSpread w
  Nat.xor (Nat.sub (Nat.shiftLeft rs 64) rs) (Nat.mul lanePattern w)
inductive BTree (α : Type) where
  | empty
  | node (v : α) (l r : BTree α)
def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .empty, _ => none
  | .node v l r, idx =>
    match Nat.beq idx 0 with
    | true => some v
    | false =>
      let idx' := Nat.sub idx 1
      match Nat.beq (Nat.land idx' 1) 0 with
      | true => l.get? (Nat.shiftRight idx' 1)
      | false => r.get? (Nat.shiftRight idx' 1)
def BTree.set {α : Type} (val : α) : BTree α → Nat → BTree α
  | .empty, _ => .node val .empty .empty
  | .node v l r, idx =>
    match Nat.beq idx 0 with
    | true => .node val l r
    | false =>
      let idx' := Nat.sub idx 1
      match Nat.beq (Nat.land idx' 1) 0 with
      | true => .node v (l.set val (Nat.shiftRight idx' 1)) r
      | false => .node v l (r.set val (Nat.shiftRight idx' 1))
def BTree.ofListGo {α : Type} (t : BTree α) (idx : Nat) : List α → BTree α
  | [] => t
  | x :: xs => BTree.ofListGo (t.set x idx) (Nat.add idx 1) xs
def BTree.ofList {α : Type} (xs : List α) : BTree α :=
  BTree.ofListGo .empty 0 xs
structure RestN where
  mask : Nat
  anchorBit : Nat
  g : Nat
  h : Nat
  base : List Nat
  lb : Nat
structure Ctx where
  cuts : BTree RestN
  mm : Nat
  want : Nat
  needA : Nat
  needB : Nat
  mc0 : Nat
  mc1 : Nat
  mc2 : Nat
  mc3 : Nat
  g : Nat
  h : Nat
def matrixTriple (ctx : Ctx) (eq : Nat) : Bool :=
  let h0 := Nat.land (Nat.add laneLow (Nat.land eq ctx.mc0)) laneHigh
  let h1 := Nat.land (Nat.add laneLow (Nat.land eq ctx.mc1)) laneHigh
  let o01 := Nat.lor h0 h1
  match Nat.beq o01 0 with
  | true => false
  | false =>
    let h2 := Nat.land (Nat.add laneLow (Nat.land eq ctx.mc2)) laneHigh
    let t01 := Nat.land h0 h1
    match Nat.beq (Nat.land t01 h2) 0 with
    | false => true
    | true =>
      let two012 := Nat.lor t01 (Nat.land o01 h2)
      match Nat.beq two012 0 with
      | true => false
      | false =>
        let b3 := Nat.land eq ctx.mc3
        let h3 := Nat.land (Nat.lor (Nat.add laneLow (Nat.land b3 laneLow)) b3) laneHigh
        match Nat.beq (Nat.land two012 h3) 0 with
        | true => false
        | false => true
def projN (m anchorBit v : Nat) : Nat :=
  let vm := Nat.land v m
  match Nat.beq (Nat.land v anchorBit) 0 with
  | true => vm
  | false => Nat.sub m vm
def opN (d a b : Nat) : Nat :=
  match d with
  | 0 => Nat.land a b
  | 1 => Nat.sub a (Nat.land a b)
  | 2 => Nat.sub b (Nat.land a b)
  | _ => Nat.lor a b
def getDNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, i => match Nat.beq i 0 with | true => x | false => getDNat xs (Nat.sub i 1)
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | w :: ws => match Nat.beq x w with | true => true | false => memNat x ws
def packWs (pack ones low high : Nat) : List (Nat × Nat) → Nat × Nat × Nat × Nat
  | [] => (pack, ones, low, high)
  | (w, _) :: ws =>
    packWs
      (Nat.lor (Nat.shiftLeft pack 65) w)
      (Nat.lor (Nat.shiftLeft ones 65) 1)
      (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000)
      ws
def memWSwar (pack ones low high z : Nat) : Bool :=
  let diff := Nat.xor pack (Nat.mul ones z)
  match Nat.beq (Nat.land (Nat.add low diff) high) high with
  | true => false
  | false => true
def memW (x : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (w, _) :: ws => match Nat.beq x w with | true => true | false => memW x ws
def runOps (bank : List Nat) : Nat → Nat → List Nat
  | 0, _ => bank
  | r + 1, bits =>
    let x := getDNat bank (Nat.land bits 15)
    let y := getDNat bank (Nat.land (Nat.shiftRight bits 4) 15)
    let d := Nat.land (Nat.shiftRight bits 8) 3
    runOps (opN d x y :: bank) r (Nat.shiftRight bits 10)
def checkProjCovers (m anchorBit : Nat) (bank : List Nat) (flat : Nat) : List (Nat × Nat) → Option Nat
  | [] => some flat
  | (w, _) :: ws =>
    let pw := projN m anchorBit w
    match Nat.beq pw 0 with
    | true => checkProjCovers m anchorBit bank (Nat.add flat 1) ws
    | false =>
      match memNat pw bank with
      | true => checkProjCovers m anchorBit bank flat ws
      | false => none
def cutOKN (ctx : Ctx) (fuel : Nat) (ws : List (Nat × Nat)) (hint : Nat) : Bool :=
  match ctx.cuts.get? (Nat.land (Nat.shiftRight hint 1) 1023) with
  | none => false
  | some c =>
    match Nat.beq (projN c.mask c.anchorBit ctx.g) c.g with
    | false => false
    | true =>
      match Nat.beq (projN c.mask c.anchorBit ctx.h) c.h with
      | false => false
      | true =>
        let rlen := Nat.land (Nat.shiftRight hint 11) 3
        let bank := runOps (0 :: c.base) rlen (Nat.shiftRight hint 13)
        match checkProjCovers c.mask c.anchorBit bank 0 ws with
        | none => false
        | some flat => Nat.ble (Nat.add (Nat.add rlen fuel) 1) (Nat.add c.lb flat)
def insertSortNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => match Nat.ble x y with | true => x :: y :: ys | false => y :: insertSortNat x ys
def sortW : List (Nat × Nat) → List Nat
  | [] => []
  | (w, _) :: ws => insertSortNat w (sortW ws)
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => match Nat.beq x y with | true => eqListNat xs ys | false => false
  | _, _ => false
def onceMore3All (o m t : Nat) : List (Nat × Nat) → Nat × Nat × Nat
  | [] => (o, m, t)
  | (_, dw) :: ws =>
    let o' := Nat.lor o dw
    let m' := Nat.lor m (Nat.land o dw)
    let t' := Nat.lor t (Nat.land m dw)
    onceMore3All o' m' t' ws
def dropOneW (x : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | p :: ws => match Nat.beq x p.1 with | true => ws | false => p :: dropOneW x ws
def anySingle (uA uB : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dw) :: ws =>
    match Nat.beq (Nat.land uA dw) 0 with
    | true => anySingle uA uB ws
    | false =>
      match Nat.beq (Nat.land uB dw) 0 with
      | true => anySingle uA uB ws
      | false => true
def collectSings (uA uB : Nat) : List (Nat × Nat) → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | [], acc, cnt => (acc, cnt)
  | p :: ws, acc, cnt =>
    let dw := p.2
    match Nat.beq (Nat.land uA dw) 0 with
    | true => collectSings uA uB ws acc cnt
    | false =>
      match Nat.beq (Nat.land uB dw) 0 with
      | true => collectSings uA uB ws acc cnt
      | false => collectSings uA uB ws (p :: acc) (Nat.add cnt 1)
def anyPairWithC (ctx : Ctx) (eqX maskX : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dy) :: ys =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | true => true
    | false => anyPairWithC ctx eqX maskX ys
def anyPairEdgeC (ctx : Ctx) (baseEq u1 u2 : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dx) :: rest =>
    let eqX := Nat.lor baseEq (Nat.land u1 dx)
    let maskX := Nat.lor u1 (Nat.land u2 dx)
    match anyPairWithC ctx eqX maskX rest with
    | true => true
    | false => anyPairEdgeC ctx baseEq u1 u2 rest
def sp2ThirdC (ctx : Ctx) (eqX maskX eqY maskY : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dz) :: zs =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX dz)) with
    | false => sp2ThirdC ctx eqX maskX eqY maskY zs
    | true =>
      match matrixTriple ctx (Nat.lor eqY (Nat.land maskY dz)) with
      | true => true
      | false => sp2ThirdC ctx eqX maskX eqY maskY zs
def sp2SecondC (ctx : Ctx) (baseEq u1 u2 eqX maskX : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dy) :: ys =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | false => sp2SecondC ctx baseEq u1 u2 eqX maskX ys
    | true =>
      let eqY := Nat.lor baseEq (Nat.land u1 dy)
      let maskY := Nat.lor u1 (Nat.land u2 dy)
      match sp2ThirdC ctx eqX maskX eqY maskY ys with
      | true => true
      | false => sp2SecondC ctx baseEq u1 u2 eqX maskX ys
def sp2FirstC (ctx : Ctx) (baseEq u1 u2 : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (_, dx) :: rest =>
    let eqX := Nat.lor baseEq (Nat.land u1 dx)
    let maskX := Nat.lor u1 (Nat.land u2 dx)
    match sp2SecondC ctx baseEq u1 u2 eqX maskX rest with
    | true => true
    | false => sp2FirstC ctx baseEq u1 u2 rest
def filterFFC (ctx : Ctx) (eqX maskX : Nat) :
    Nat → List (Nat × Nat) → List (Nat × Nat) → Nat → Option (List (Nat × Nat) × Nat)
  | _, [], acc, acnt => some (acc, acnt)
  | miss, p :: ys, acc, acnt =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX p.2)) with
    | true => filterFFC ctx eqX maskX miss ys (p :: acc) (Nat.add acnt 1)
    | false =>
      match miss with
      | 0 => none
      | m' + 1 => filterFFC ctx eqX maskX m' ys acc acnt
def allPairsWithC (ctx : Ctx) (eqX maskX : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (_, dy) :: ys =>
    match matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | false => false
    | true => allPairsWithC ctx eqX maskX ys
def isFullCliqueC (ctx : Ctx) (baseEq u1 u2 : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (_, dx) :: rest =>
    let eqX := Nat.lor baseEq (Nat.land u1 dx)
    let maskX := Nat.lor u1 (Nat.land u2 dx)
    match allPairsWithC ctx eqX maskX rest with
    | false => false
    | true => isFullCliqueC ctx baseEq u1 u2 rest
def cliqueLoopFFC (ctx : Ctx) (baseEq u1 u2 k : Nat)
    (sub : Nat → List (Nat × Nat) → Bool) : Nat → List (Nat × Nat) → Bool
  | _, [] => false
  | miss, p :: rest =>
    match miss with
    | 0 => isFullCliqueC ctx baseEq u1 u2 (p :: rest)
    | m' + 1 =>
      let eqX := Nat.lor baseEq (Nat.land u1 p.2)
      let maskX := Nat.lor u1 (Nat.land u2 p.2)
      match filterFFC ctx eqX maskX miss rest [] 0 with
      | some (nbrs, ncnt) =>
        match sub ncnt nbrs with
        | true => true
        | false => cliqueLoopFFC ctx baseEq u1 u2 k sub m' rest
      | none => cliqueLoopFFC ctx baseEq u1 u2 k sub m' rest
def hasCliqueFFC (ctx : Ctx) (baseEq u1 u2 : Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _ => true
  | 1, cnt, _ => match Nat.beq cnt 0 with | true => false | false => true
  | 2, _, cands => anyPairEdgeC ctx baseEq u1 u2 cands
  | 3, _, cands => sp2FirstC ctx baseEq u1 u2 cands
  | k + 1, cnt, cands =>
    match Nat.ble (Nat.add k 1) cnt with
    | false => false
    | true => cliqueLoopFFC ctx baseEq u1 u2 k (hasCliqueFFC ctx baseEq u1 u2 k) (Nat.sub cnt (Nat.add k 1)) cands
def pruneDegC (ctx : Ctx) (fuel len c1 c2 c3 : Nat) (ws : List (Nat × Nat)) : Bool :=
  let u1 := Nat.sub c1 c2
  let uA := Nat.land u1 ctx.needA
  match Nat.beq uA 0 with
  | true => false
  | false =>
    let uB := Nat.land u1 ctx.needB
    match Nat.beq uB 0 with
    | true => false
    | false =>
      let sp := Nat.sub (Nat.add fuel 2) len
      match Nat.beq sp 0 with
      | true => anySingle uA uB ws
      | false =>
        match collectSings uA uB ws [] 0 with
        | (sings, scnt) =>
          match Nat.ble scnt sp with
          | true => false
          | false =>
            let baseEq := Nat.sub ctx.mm c1
            let u2 := Nat.sub c2 c3
            match Nat.beq sp 1 with
            | true => anyPairEdgeC ctx baseEq u1 u2 sings
            | false =>
              match Nat.beq sp 2 with
              | true => sp2FirstC ctx baseEq u1 u2 sings
              | false => hasCliqueFFC ctx baseEq u1 u2 (Nat.add sp 1) scnt sings
abbrev DState := BTree (Nat × List Nat) × Nat × List Nat
def checkSurvC (ctx : Ctx) (n len c1Base c2Base c3Base z dz : Nat) (base : List (Nat × Nat))
    (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) (st : DState) : Option DState :=
  let c1 := Nat.lor c1Base dz
  let c2 := Nat.lor c2Base (Nat.land c1Base dz)
  let c3 := Nat.lor c3Base (Nat.land c2Base dz)
  let ys := (z, dz) :: base
  match pruneDegC ctx n len c1 c2 c3 ys with
  | true => some st
  | false => cont len c1 c2 c3 ys st
def checkSurv00 (ctx : Ctx) (n len y z dz : Nat) (wsNoX : List (Nat × Nat))
    (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) (st : DState) : Option DState :=
  let wsNoXY := dropOneW y wsNoX
  let p := onceMore3All 0 0 0 wsNoXY
  checkSurvC ctx n len p.1 p.2.1 p.2.2 z dz wsNoXY cont st
structure PairCtx where
  wpack : Nat
  wones : Nat
  wlow : Nat
  whigh : Nat
  n : Nat
  len : Nat
  fit01 : Bool
  fit11 : Bool
  c1W : Nat
  c2W : Nat
  c3W : Nat
  ox : Nat
  mx : Nat
  tx : Nat
  missX : Nat
  oy : Nat
  my : Nat
  ty : Nat
  missY : Nat
  y : Nat
  missXY : Nat
  ws : List (Nat × Nat)
  wsNoX : List (Nat × Nat)
  wsNoY : List (Nat × Nat)
  kill00 : Bool
def checkZ (ctx : Ctx) (pc : PairCtx) (z : Nat)
    (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) (st : DState) : Option DState :=
  match Nat.beq z 0 with
  | true => some st
  | false =>
    match memWSwar pc.wpack pc.wones pc.wlow pc.whigh z with
    | true => some st
    | false =>
      let dz := Nat.land (diffPairs z) ctx.mm
      let s1 :=
        match pc.kill00 with
        | true => some st
        | false =>
          match Nat.beq (Nat.land dz pc.missXY) pc.missXY with
          | false => some st
          | true => checkSurv00 ctx pc.n (Nat.sub pc.len 1) pc.y z dz pc.wsNoX cont st
      match s1 with
      | none => none
      | some st1 =>
        match pc.fit01 with
        | false => some st1
        | true =>
          let s2 :=
            match Nat.beq (Nat.land dz pc.missY) pc.missY with
            | false => some st1
            | true => checkSurvC ctx pc.n pc.len pc.oy pc.my pc.ty z dz pc.wsNoY cont st1
          match s2 with
          | none => none
          | some st2 =>
            let s3 :=
              match Nat.beq (Nat.land dz pc.missX) pc.missX with
              | false => some st2
              | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2
            match s3 with
            | none => none
            | some st3 =>
              match pc.fit11 with
              | false => some st3
              | true => checkSurvC ctx pc.n (Nat.add pc.len 1) pc.c1W pc.c2W pc.c3W z dz pc.ws cont st3
def branchJD (ctx : Ctx) (wpack wones wlow whigh n len : Nat) (fit00 fit01 fit11 : Bool)
    (c1W c2W c3W x eqX maskX ox mx tx missX : Nat)
    (ws wsNoX : List (Nat × Nat)) (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)) → DState → Option DState
  | [], st => some st
  | (y, dy, oy, my, ty, missY, wsNoY) :: restJ, st =>
    let eqXY := match fit00 with | false => 0 | true => Nat.lor eqX (Nat.land maskX dy)
    let kill00 :=
      match fit00 with
      | false => true
      | true => matrixTriple ctx eqXY
    let anyFit := match kill00 with | false => true | true => fit01
    match anyFit with
    | false => branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x eqX maskX ox mx tx missX ws wsNoX cont restJ st
    | true =>
      let missXY := match kill00 with | true => 0 | false => Nat.land eqXY ctx.want
      let pc : PairCtx := ⟨wpack, wones, wlow, whigh, n, len, fit01, fit11, c1W, c2W, c3W, ox, mx, tx, missX, oy, my, ty, missY, y, missXY, ws, wsNoX, wsNoY, kill00⟩
      let ab := Nat.land x y
      match checkZ ctx pc ab cont st with
      | none => none
      | some st1 =>
        match checkZ ctx pc (Nat.sub x ab) cont st1 with
        | none => none
        | some st2 =>
          match checkZ ctx pc (Nat.sub y ab) cont st2 with
          | none => none
          | some st3 =>
            match checkZ ctx pc (Nat.lor x y) cont st3 with
            | none => none
            | some st4 => branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x eqX maskX ox mx tx missX ws wsNoX cont restJ st4
def branchID (ctx : Ctx) (wpack wones wlow whigh n len : Nat) (fit00 fit01 fit11 : Bool)
    (baseEq u1 u2 c1W c2W c3W : Nat) (ws : List (Nat × Nat))
    (cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)) → DState → Option DState
  | [], st => some st
  | (x, dx, ox, mx, tx, missX, wsNoX) :: restI, st =>
    let eqX := Nat.lor baseEq (Nat.land u1 dx)
    let maskX := Nat.lor u1 (Nat.land u2 dx)
    match branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x eqX maskX ox mx tx missX ws wsNoX cont restI st with
    | none => none
    | some st1 => branchID ctx wpack wones wlow whigh n len fit00 fit01 fit11 baseEq u1 u2 c1W c2W c3W ws cont restI st1
def prepLeaveOne (uWant : Nat) (needOM : Bool) (ws : List (Nat × Nat)) :
    List (Nat × Nat) → List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat))
  | [] => []
  | (x, dx) :: rest =>
    let noX := dropOneW x ws
    let pm := match needOM with | true => onceMore3All 0 0 0 noX | false => (0, 0, 0)
    (x, dx, pm.1, pm.2.1, pm.2.2, Nat.land uWant dx, noX) :: prepLeaveOne uWant needOM ws rest
def checkNode (ctx : Ctx) : Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState
  | fuel, len, c1W, c2W, c3W, ws, (tree, nextId, stream) =>
    match stream with
    | [] => none
    | hint :: rest =>
      match Nat.beq hint 0 with
      | true =>
        let reached := match memW ctx.g ws with | true => memW ctx.h ws | false => false
        match reached with
        | true => none
        | false =>
          match fuel with
          | 0 => some (tree.set (0, sortW ws) nextId, Nat.add nextId 1, rest)
          | n + 1 =>
            let u1 := Nat.sub c1W c2W
            let u2 := Nat.sub c2W c3W
            let baseEq := Nat.sub ctx.mm c1W
            let uWant := Nat.land u1 ctx.want
            let fit00 := Nat.ble (Nat.sub len 1) (Nat.add n 2)
            let fit01 := Nat.ble len (Nat.add n 2)
            let fit11 := Nat.ble (Nat.add len 1) (Nat.add n 2)
            let pk := packWs 0 0 0 0 ws
            let lo := prepLeaveOne uWant fit01 ws ws
            match branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n len fit00 fit01 fit11 baseEq u1 u2 c1W c2W c3W ws (checkNode ctx n) lo (tree, nextId, rest) with
            | none => none
            | some (t', nid', rest') =>
              some (t'.set (Nat.add n 1, sortW ws) nid', Nat.add nid' 1, rest')
      | false =>
        match Nat.beq (Nat.land hint 1) 1 with
        | true =>
          match cutOKN ctx fuel ws hint with
          | true => some (tree, nextId, rest)
          | false => none
        | false =>
          let idx := Nat.sub (Nat.shiftRight hint 1) 1
          match tree.get? idx with
          | none => none
          | some (f', ws') =>
            match Nat.ble fuel f' with
            | false => none
            | true =>
              match eqListNat (sortW ws) ws' with
              | true => some (tree, nextId, rest)
              | false => none
def checkSubsetsD (ctx : Ctx) (fuel : Nat)
    (acc : List (Nat × Nat)) (len c1 c2 c3 : Nat) : List (Nat × Nat) → DState → Option DState
  | [], st =>
    match Nat.ble len (Nat.add fuel 2) with
    | false => some st
    | true =>
      match Nat.beq (Nat.land c1 ctx.want) ctx.want with
      | false => some st
      | true =>
        match pruneDegC ctx fuel len c1 c2 c3 acc with
        | true => some st
        | false => checkNode ctx fuel len c1 c2 c3 acc st
  | (w, dw) :: rest, st =>
    match checkSubsetsD ctx fuel acc len c1 c2 c3 rest st with
    | none => none
    | some st1 =>
      checkSubsetsD ctx fuel ((w, dw) :: acc)
        (Nat.add len 1) (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) rest st1
def makeCtx (r : RestN) (ds : List RestN) : Ctx :=
  let mm := Nat.land (Nat.mul full64 (rowSpread r.mask)) (Nat.mul lanePattern r.mask)
  let needA := Nat.land (diffPairs r.g) mm
  let needB := Nat.land (diffPairs r.h) mm
  let want := Nat.lor needA needB
  let c0 := Nat.land r.g r.h
  let c1 := Nat.sub r.g c0
  let c2 := Nat.sub r.h c0
  let c3 := Nat.sub r.mask (Nat.lor r.g r.h)
  let b63 := Nat.shiftLeft 1 63
  let cols :=
    match Nat.beq (Nat.land c0 b63) 0 with
    | false => (c1, c2, c3, c0)
    | true =>
      match Nat.beq (Nat.land c1 b63) 0 with
      | false => (c0, c2, c3, c1)
      | true =>
        match Nat.beq (Nat.land c2 b63) 0 with
        | false => (c0, c1, c3, c2)
        | true => (c0, c1, c2, c3)
  let mc0 := Nat.mul lanePattern cols.1
  let mc1 := Nat.mul lanePattern cols.2.1
  let mc2 := Nat.mul lanePattern cols.2.2.1
  let mc3 := Nat.mul lanePattern cols.2.2.2
  ⟨BTree.ofList ds, mm, want, needA, needB, mc0, mc1, mc2, mc3, r.g, r.h⟩
def checkMaskD (r : RestN) (ds : List RestN) (stream : List Nat) : Bool :=
  let ctx := makeCtx r ds
  let baseP := r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
  match checkSubsetsD ctx (Nat.sub r.lb 1) [] 0 0 0 0 baseP (.empty, 0, stream) with
  | some _ => true
  | none => false
def isStrictSorted64 : List Nat → Bool
  | [] => true
  | [x] => Nat.ble x full64
  | x :: y :: rest => match Nat.blt x y with | true => isStrictSorted64 (y :: rest) | false => false
def checkLeafHint (ctx : Ctx) (fuel : Nat) (ws : List (Nat × Nat)) (st : DState) : Option DState :=
  match st with
  | (_, _, []) => none
  | (tree, nid, hint :: rest) =>
    match Nat.beq (Nat.land hint 1) 1 with
    | true =>
      match cutOKN ctx fuel ws hint with
      | true => some (tree, nid, rest)
      | false => none
    | false =>
      let idx := Nat.sub (Nat.shiftRight hint 1) 1
      match tree.get? idx with
      | none => none
      | some (f', ws') =>
        match Nat.ble fuel f' with
        | false => none
        | true =>
          match eqListNat (sortW ws) ws' with
          | true => some (tree, nid, rest)
          | false => none
def checkOneTopoNode (ctx : Ctx) (tree : BTree (Nat × List Nat)) (fuel : Nat) (wsRaw hints : List Nat) : Bool :=
  match isStrictSorted64 wsRaw with
  | false => false
  | true =>
    let ws := wsRaw.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
    let reached := match memW ctx.g ws with | true => memW ctx.h ws | false => false
    match reached with
    | true => false
    | false =>
      match fuel with
      | 0 => true
      | n + 1 =>
        let pm := onceMore3All 0 0 0 ws
        let c1W := pm.1
        let c2W := pm.2.1
        let c3W := pm.2.2
        let u1 := Nat.sub c1W c2W
        let u2 := Nat.sub c2W c3W
        let baseEq := Nat.sub ctx.mm c1W
        let len := ws.length
        let uWant := Nat.land u1 ctx.want
        let fit00 := Nat.ble (Nat.sub len 1) (Nat.add n 2)
        let fit01 := Nat.ble len (Nat.add n 2)
        let fit11 := Nat.ble (Nat.add len 1) (Nat.add n 2)
        let pk := packWs 0 0 0 0 ws
        let lo := prepLeaveOne uWant fit01 ws ws
        match branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n len fit00 fit01 fit11 baseEq u1 u2 c1W c2W c3W ws (fun _ _ _ _ ys s => checkLeafHint ctx n ys s) lo (tree, 0, hints) with
        | some _ => true
        | none => false
def insertBatch (idx : Nat) (t : BTree (Nat × List Nat)) : List (Nat × List Nat × List Nat) → BTree (Nat × List Nat)
  | [] => t
  | (f, ws, _) :: rest => insertBatch (Nat.add idx 1) (t.set (f, ws) idx) rest
def checkBatch (ctx : Ctx) (idx : Nat) (t : BTree (Nat × List Nat)) : List (Nat × List Nat × List Nat) → Bool
  | [] => true
  | (fuel, wsRaw, hints) :: rest =>
    match checkOneTopoNode ctx t fuel wsRaw hints with
    | false => false
    | true => checkBatch ctx (Nat.add idx 1) (t.set (fuel, wsRaw) idx) rest
def checkSubsetsTopo (ctx : Ctx) (fuel : Nat) (acc : List (Nat × Nat)) (len c1 c2 c3 : Nat) :
    List (Nat × Nat) → DState → Option DState
  | [], st =>
    match Nat.ble len (Nat.add fuel 2) with
    | false => some st
    | true =>
      match Nat.beq (Nat.land c1 ctx.want) ctx.want with
      | false => some st
      | true =>
        match pruneDegC ctx fuel len c1 c2 c3 acc with
        | true => some st
        | false => checkLeafHint ctx fuel acc st
  | (w, dw) :: rest, st =>
    match checkSubsetsTopo ctx fuel acc len c1 c2 c3 rest st with
    | none => none
    | some st1 =>
      checkSubsetsTopo ctx fuel ((w, dw) :: acc) (Nat.add len 1) (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) rest st1
def checkTopoRoot (r : RestN) (ctx : Ctx) (t : BTree (Nat × List Nat)) (rootHints : List Nat) : Bool :=
  let baseP := r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
  match checkSubsetsTopo ctx (Nat.sub r.lb 1) [] 0 0 0 0 baseP (t, 0, rootHints) with
  | some _ => true
  | none => false
def toW (x : Nat) : Word := BitVec.ofNat 64 x
theorem nland_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem nlor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem nxor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem nshl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem nshr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem nbeq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]
theorem toW_toNat {x : Nat} (hx : x < 2 ^ 64) : (toW x).toNat = x := by
  rw [toW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
theorem toW_getLsbD {x i : Nat} (hi : i < 64) : (toW x).getLsbD i = x.testBit i := by
  rw [toW, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
theorem toW_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : toW x = toW y) : x = y := by
  have := congrArg BitVec.toNat h
  rwa [toW_toNat hx, toW_toNat hy] at this
theorem nat_add_eq_xor_of_and_zero : ∀ a b : Nat, Nat.land a b = 0 → a + b = Nat.xor a b := by
  intro a b
  induction hsum : a + b using Nat.strongRecOn generalizing a b with
  | _ n ih =>
    intro h
    by_cases ha : a = 0
    · subst ha; rw [← hsum]; simp
    · by_cases hb : b = 0
      · subst hb; rw [← hsum]; simp
      · have h0 : (a &&& b).testBit 0 = false := by
          have : a &&& b = 0 := h
          rw [this]; rfl
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
        have hmod : a % 2 + b % 2 < 2 := by
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;> simp_all
        have hdiv_and : Nat.land (a / 2) (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [nland_eq, Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two,
            ← Nat.testBit_and, show a &&& b = 0 from h, Nat.zero_testBit, Nat.zero_testBit]
        have hlt : a / 2 + b / 2 < n := by omega
        have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl hdiv_and
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hmod_sum : (a + b) % 2 = a % 2 + b % 2 := by omega
        rw [← hsum]
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero =>
          rw [nxor_eq, Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hmod_sum]
          have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
          have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
          by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1 <;> simp_all
        | succ j =>
          rw [← Nat.testBit_div_two, hdiv, hrec, nxor_eq, Nat.testBit_xor,
            Nat.testBit_div_two, Nat.testBit_div_two, nxor_eq, Nat.testBit_xor]
theorem nat_sub_eq_xor_of_sub {a b : Nat} (h : ∀ k, b.testBit k = true → a.testBit k = true) :
    Nat.sub a b = Nat.xor a b := by
  have hdisj : Nat.land (Nat.xor a b) b = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [nland_eq, nxor_eq, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases hb : b.testBit k with
    | false => simp
    | true => simp [h k hb]
  have hadd : Nat.xor a b + b = a := by
    rw [nat_add_eq_xor_of_and_zero _ _ hdisj]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [nxor_eq, Nat.testBit_xor]
    cases a.testBit k <;> cases b.testBit k <;> rfl
  have : a - b = Nat.xor a b := Nat.sub_eq_of_eq_add hadd.symm
  exact this
theorem testBit_sub_of_sub {a b k : Nat} (h : ∀ j, b.testBit j = true → a.testBit j = true) :
    (Nat.sub a b).testBit k = (a.testBit k && !b.testBit k) := by
  rw [nat_sub_eq_xor_of_sub h]
  simp only [nxor_eq, Nat.testBit_xor]
  cases hb : b.testBit k with
  | false => simp
  | true => simp [h k hb]
theorem land_lt_pow {a b n : Nat} (ha : a < 2 ^ n) : Nat.land a b < 2 ^ n := by
  have : Nat.land a b ≤ a := by simpa [nland_eq] using Nat.and_le_left
  omega
theorem lor_lt_pow {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : Nat.lor a b < 2 ^ n := by
  simpa [nlor_eq] using Nat.or_lt_two_pow ha hb
theorem sub_lt_pow {a b n : Nat} (ha : a < 2 ^ n) : Nat.sub a b < 2 ^ n := by
  have : Nat.sub a b ≤ a := Nat.sub_le a b
  omega
theorem opN_lt {d a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : opN d a b < 2 ^ 64 := by
  unfold opN
  split
  · exact land_lt_pow ha
  · exact sub_lt_pow ha
  · exact sub_lt_pow hb
  · exact lor_lt_pow ha hb
theorem opN_toW (d : Fin 4) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    toW (opN d.val a b) = op d (toW a) (toW b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [toW_getLsbD hi]
  fin_cases d
  · simp only [opN, op, BitVec.getLsbD_and, toW_getLsbD hi, nland_eq, Nat.testBit_and]
  · have hsub : ∀ k, (Nat.land a b).testBit k = true → a.testBit k = true := by
      intro k hk; simp only [nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.1
    simp only [opN, op, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      toW_getLsbD hi]
    rw [testBit_sub_of_sub hsub, nland_eq, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  · have hsub : ∀ k, (Nat.land a b).testBit k = true → b.testBit k = true := by
      intro k hk; simp only [nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
    simp only [opN, op, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and,
      toW_getLsbD hi]
    rw [testBit_sub_of_sub hsub, nland_eq, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  · simp only [opN, op, BitVec.getLsbD_or, toW_getLsbD hi, nlor_eq, Nat.testBit_or]
theorem projN_lt {m anc v : Nat} (hm : m < 2 ^ 64) : projN m anc v < 2 ^ 64 := by
  unfold projN
  dsimp only
  split
  · have : Nat.land v m ≤ m := by simpa [nland_eq] using Nat.and_le_right
    omega
  · exact sub_lt_pow hm
theorem testBit_eq_land_shiftLeft (v a : Nat) :
    v.testBit a = !(Nat.beq (Nat.land v (Nat.shiftLeft 1 a)) 0) := by
  have h1 : ∀ k, (Nat.land v (Nat.shiftLeft 1 a)).testBit k = (decide (k = a) && v.testBit a) := by
    intro k
    rw [nland_eq, nshl_eq, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases hka : a = k
    · subst hka; simp
    · have hne : k ≠ a := fun e => hka e.symm
      simp [hka, hne]
  cases hv : v.testBit a with
  | false =>
    have hz : Nat.land v (Nat.shiftLeft 1 a) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k; rw [h1 k, hv]; simp
    rw [hz]; rfl
  | true =>
    have hnz : Nat.land v (Nat.shiftLeft 1 a) ≠ 0 := by
      intro hz
      have := congrArg (fun n => n.testBit a) hz
      rw [h1 a, hv] at this
      simp at this
    have hbf : Nat.beq (Nat.land v (Nat.shiftLeft 1 a)) 0 = false := nbeq_false.mpr hnz
    rw [hbf]; rfl
theorem projN_toW {m v : Nat} {anc : Fin 64} (hm : m < 2 ^ 64) (hv : v < 2 ^ 64) :
    toW (projN m (Nat.shiftLeft 1 anc.val) v) = proj (toW m) anc (toW v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [toW_getLsbD hi]
  unfold projN proj
  dsimp only
  have hanc : (toW v).getLsbD anc.val = !(Nat.beq (Nat.land v (Nat.shiftLeft 1 anc.val)) 0) := by
    rw [toW_getLsbD anc.isLt, testBit_eq_land_shiftLeft]
  rw [hanc]
  have hsub : ∀ k, (Nat.land v m).testBit k = true → m.testBit k = true := by
    intro k hk; simp only [nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  cases Nat.beq (Nat.land v (Nat.shiftLeft 1 anc.val)) 0 with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, BitVec.getLsbD_and, toW_getLsbD hi, nland_eq, Nat.testBit_and]
  | false =>
    simp only [Bool.not_false, ite_true, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and, toW_getLsbD hi]
    rw [testBit_sub_of_sub hsub, nland_eq, Nat.testBit_and]
    cases v.testBit i <;> cases m.testBit i <;> rfl
def blockSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => blockSum f n + f n * 2 ^ (64 * n)
theorem blockSum_lt (f : Nat → Nat) (hf : ∀ i, f i < 2 ^ 64) : ∀ n, blockSum f n < 2 ^ (64 * n)
  | 0 => by simp [blockSum]
  | n + 1 => by
    have ih := blockSum_lt f hf n
    have hfn := hf n
    have hpow : 2 ^ (64 * (n + 1)) = 2 ^ 64 * 2 ^ (64 * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    unfold blockSum
    rw [hpow]
    have hmul : (f n + 1) * 2 ^ (64 * n) ≤ 2 ^ 64 * 2 ^ (64 * n) := Nat.mul_le_mul_right _ hfn
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
theorem testBit_add_mul_two_pow {a b s k : Nat} (ha : a < 2 ^ s) :
    (a + b * 2 ^ s).testBit k = if k < s then a.testBit k else b.testBit (k - s) := by
  have h1 : (a + b * 2 ^ s) / 2 ^ s = b := by
    rw [Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity)), Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : (a + b * 2 ^ s) % 2 ^ s = a := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  by_cases hk : k < s
  · rw [if_pos hk]
    have := Nat.testBit_mod_two_pow (a + b * 2 ^ s) s k
    rw [h2, decide_eq_true hk, Bool.true_and] at this
    exact this.symm
  · rw [if_neg hk]
    have hge : s ≤ k := Nat.le_of_not_lt hk
    have hdiv : (a + b * 2 ^ s).testBit k = ((a + b * 2 ^ s) / 2 ^ s).testBit (k - s) := by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hge]
    rw [hdiv, h1]
theorem blockSum_testBit (f : Nat → Nat) (hf : ∀ i, f i < 2 ^ 64) :
    ∀ n r c, c < 64 → (blockSum f n).testBit (64 * r + c) = if r < n then (f r).testBit c else false
  | 0, r, c, _ => by simp [blockSum]
  | n + 1, r, c, hc => by
    unfold blockSum
    rw [testBit_add_mul_two_pow (blockSum_lt f hf n)]
    by_cases hr : r < n
    · have hlt : 64 * r + c < 64 * n := by omega
      rw [if_pos hlt, blockSum_testBit f hf n r c hc, if_pos hr, if_pos (by omega)]
    · have hge : ¬ (64 * r + c < 64 * n) := by omega
      rw [if_neg hge]
      by_cases heq : r = n
      · subst heq
        have hsub : 64 * r + c - 64 * r = c := by omega
        rw [hsub, if_pos (by omega)]
      · have hgt : n < r := by omega
        have hsub : 64 * r + c - 64 * n ≥ 64 := by omega
        rw [if_neg (by omega)]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hf n) (Nat.pow_le_pow_right (by omega) hsub))
theorem blockSum_mul (a : Nat) (f : Nat → Nat) : ∀ n, blockSum (fun i => a * f i) n = a * blockSum f n
  | 0 => by simp [blockSum]
  | n + 1 => by simp [blockSum, blockSum_mul a f n, Nat.mul_add, Nat.mul_assoc]
theorem blockSum_add (f g : Nat → Nat) : ∀ n, blockSum (fun i => f i + g i) n = blockSum f n + blockSum g n
  | 0 => by simp [blockSum]
  | n + 1 => by
    simp only [blockSum, blockSum_add f g n, Nat.add_mul]
    omega
theorem eq_blockSum_of_lt {x : Nat} (hx : x < 2 ^ 4096) :
    x = blockSum (fun r => (x / 2 ^ (64 * r)) % 2 ^ 64) 64 := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hf : ∀ r, (x / 2 ^ (64 * r)) % 2 ^ 64 < 2 ^ 64 := fun r => Nat.mod_lt _ (by decide)
  by_cases hk : k < 4096
  · have hrc : k = 64 * (k / 64) + k % 64 := by omega
    have hr : k / 64 < 64 := by omega
    have hc : k % 64 < 64 := Nat.mod_lt k (by decide)
    conv_rhs => rw [hrc]
    rw [blockSum_testBit _ hf 64 (k / 64) (k % 64) hc, if_pos hr]
    rw [Nat.testBit_mod_two_pow, decide_eq_true hc, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm, ← hrc]
  · have h1 : x.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : (blockSum (fun r => (x / 2 ^ (64 * r)) % 2 ^ 64) 64).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (blockSum_lt _ hf 64) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]
theorem lanePattern_eq : lanePattern = blockSum (fun _ => 1) 64 := by decide +kernel
theorem laneLow_eq : laneLow = blockSum (fun _ => 2 ^ 63 - 1) 64 := by decide +kernel
theorem laneHigh_eq : laneHigh = blockSum (fun _ => 2 ^ 63) 64 := by decide +kernel
theorem mul_lanePattern_lt {w : Nat} (hw : w < 2 ^ 64) : Nat.mul lanePattern w < 2 ^ 4096 := by
  change lanePattern * w < 2 ^ 4096
  rw [Nat.mul_comm, lanePattern_eq, ← blockSum_mul]
  have hf : ∀ _ : Nat, w * 1 < 2 ^ 64 := fun _ => by omega
  simpa using blockSum_lt (fun _ => w * 1) hf 64
theorem mul_lanePattern_testBit {w r c : Nat} (hw : w < 2 ^ 64) (hr : r < 64) (hc : c < 64) :
    (Nat.mul lanePattern w).testBit (64 * r + c) = w.testBit c := by
  change (lanePattern * w).testBit (64 * r + c) = w.testBit c
  rw [Nat.mul_comm, lanePattern_eq, ← blockSum_mul]
  have hf : ∀ _ : Nat, w * 1 < 2 ^ 64 := fun _ => by omega
  rw [blockSum_testBit _ hf 64 r c hc, if_pos hr, Nat.mul_one]
theorem spreadStep_testBit {x mask w k : Nat} (hk : k > 0) (hdvd : 2 * k ∣ 64)
    (hx : ∀ r c, r < 64 → c < 64 → x.testBit (64 * r + c) = (decide (r % (2 * k) = 0 ∧ c < 2 * k) && w.testBit (r + c)))
    (hm : ∀ r c, r < 64 → c < 64 → mask.testBit (64 * r + c) = decide (r % k = 0 ∧ c < k))
    (r c : Nat) (hr : r < 64) (hc : c < 64) :
    (Nat.land (Nat.lor x (Nat.shiftLeft x (63 * k))) mask).testBit (64 * r + c) =
      (decide (r % k = 0 ∧ c < k) && w.testBit (r + c)) := by
  simp only [nland_eq, nlor_eq, nshl_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, hm r c hr hc]
  have h2k64 : 2 * k ≤ 64 := Nat.le_of_dvd (by decide) hdvd
  by_cases hcond : r % k = 0 ∧ c < k
  · rw [decide_eq_true hcond, Bool.and_true, Bool.true_and]
    obtain ⟨q, hq⟩ : ∃ q, r = q * k := ⟨r / k, by have := Nat.div_add_mod r k; rw [hcond.1, Nat.add_zero, Nat.mul_comm] at this; exact this.symm⟩
    have hlt2 : c + k < 64 := by omega
    by_cases h2 : r % (2 * k) = 0
    · have h1 := hx r c hr hc
      rw [decide_eq_true ⟨h2, by omega⟩, Bool.true_and] at h1
      by_cases hge : 63 * k ≤ 64 * r + c
      · have hqpos : q ≥ 1 := by
          by_contra hq0; have : q = 0 := by omega
          subst this; rw [Nat.zero_mul] at hq; omega
        have hpos : r ≥ k := by rw [hq]; exact Nat.le_mul_of_pos_left k hqpos
        have hsub : 64 * r + c - 63 * k = 64 * (r - k) + (c + k) := by omega
        rw [decide_eq_true hge, Bool.true_and, hsub, hx (r - k) (c + k) (by omega) hlt2]
        have hmod : (r - k) % (2 * k) ≠ 0 := by
          obtain ⟨m, hm2⟩ : ∃ m, r = m * (2 * k) := ⟨r / (2 * k), by have := Nat.div_add_mod r (2 * k); rw [h2, Nat.add_zero, Nat.mul_comm] at this; exact this.symm⟩
          have hmpos : m ≥ 1 := by
            by_contra hm0; have : m = 0 := by omega
            subst this; rw [Nat.zero_mul] at hm2; omega
          have heq : r - k = (m - 1) * (2 * k) + k := by
            rw [hm2]; have : m * (2 * k) = (m - 1) * (2 * k) + 2 * k := by
              conv_lhs => rw [show m = m - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        simp [h1, hmod]
      · simp [h1, hge]
    · have h1 := hx r c hr hc
      rw [decide_eq_false (by omega), Bool.false_and] at h1
      have hqodd : q % 2 = 1 := by
        by_contra hev
        have hq2 : q % 2 = 0 := by omega
        have hr2 : r = (q / 2) * (2 * k) := by
          have hqeq : q = (q / 2) * 2 := by omega
          calc r = q * k := hq
            _ = (q / 2) * 2 * k := congrArg (· * k) hqeq
            _ = (q / 2) * (2 * k) := Nat.mul_assoc ..
        exact h2 (by rw [hr2, Nat.mul_mod_left])
      have hqpos : q ≥ 1 := by omega
      have hrk : r ≥ k := by rw [hq]; exact Nat.le_mul_of_pos_left k hqpos
      have hge : 63 * k ≤ 64 * r + c := by omega
      have hsub : 64 * r + c - 63 * k = 64 * (r - k) + (c + k) := by omega
      have hmod : (r - k) % (2 * k) = 0 := by
        have hrk2 : r - k = (q / 2) * (2 * k) := by
          have hqeq : q = (q / 2) * 2 + 1 := by omega
          have hr1 : r = (q / 2) * (2 * k) + k := by
            calc r = q * k := hq
              _ = ((q / 2) * 2 + 1) * k := congrArg (· * k) hqeq
              _ = (q / 2) * 2 * k + 1 * k := Nat.add_mul ..
              _ = (q / 2) * (2 * k) + k := by rw [Nat.mul_assoc, Nat.one_mul]
          omega
        rw [hrk2, Nat.mul_mod_left]
      have hck : c + k < 2 * k := by omega
      have hsum : r - k + (c + k) = r + c := by omega
      rw [h1, Bool.false_or, decide_eq_true hge, Bool.true_and, hsub, hx (r - k) (c + k) (by omega) hlt2,
        decide_eq_true ⟨hmod, hck⟩, Bool.true_and, hsum]
  · simp [hcond]
theorem spreadM_of_blockSum {mask k : Nat} (hk : k ≤ 64)
    (heq : mask = blockSum (fun r => if r % k = 0 then 2 ^ k - 1 else 0) 64) :
    ∀ r c : Fin 64, mask.testBit (64 * r.val + c.val) = decide (r.val % k = 0 ∧ c.val < k) := by
  intro r c
  have hf : ∀ i, (if i % k = 0 then 2 ^ k - 1 else 0) < 2 ^ 64 := fun i => by
    split
    · exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (by omega)) (Nat.pow_le_pow_right (by omega) hk)
    · decide
  rw [heq, blockSum_testBit _ hf 64 r.val c.val c.isLt, if_pos r.isLt]
  by_cases hmod : r.val % k = 0
  · rw [if_pos hmod, Nat.testBit_two_pow_sub_one]; simp [hmod]
  · rw [if_neg hmod, Nat.zero_testBit]; simp [hmod]
theorem spreadM32_eq : spreadM32 = blockSum (fun r => if r % 32 = 0 then 2 ^ 32 - 1 else 0) 64 := by decide +kernel
theorem spreadM16_eq : spreadM16 = blockSum (fun r => if r % 16 = 0 then 2 ^ 16 - 1 else 0) 64 := by decide +kernel
theorem spreadM8_eq  : spreadM8  = blockSum (fun r => if r % 8 = 0  then 2 ^ 8 - 1  else 0) 64 := by decide +kernel
theorem spreadM4_eq  : spreadM4  = blockSum (fun r => if r % 4 = 0  then 2 ^ 4 - 1  else 0) 64 := by decide +kernel
theorem spreadM2_eq  : spreadM2  = blockSum (fun r => if r % 2 = 0  then 2 ^ 2 - 1  else 0) 64 := by decide +kernel
theorem spreadM1_eq  : spreadM1  = blockSum (fun r => if r % 1 = 0  then 2 ^ 1 - 1  else 0) 64 := by decide +kernel
theorem spreadM32_spec : ∀ r c : Fin 64, spreadM32.testBit (64 * r.val + c.val) = decide (r.val % 32 = 0 ∧ c.val < 32) :=
  spreadM_of_blockSum (k := 32) (by omega) spreadM32_eq
theorem spreadM16_spec : ∀ r c : Fin 64, spreadM16.testBit (64 * r.val + c.val) = decide (r.val % 16 = 0 ∧ c.val < 16) :=
  spreadM_of_blockSum (k := 16) (by omega) spreadM16_eq
theorem spreadM8_spec  : ∀ r c : Fin 64, spreadM8.testBit  (64 * r.val + c.val) = decide (r.val % 8  = 0 ∧ c.val < 8)  :=
  spreadM_of_blockSum (k := 8)  (by omega) spreadM8_eq
theorem spreadM4_spec  : ∀ r c : Fin 64, spreadM4.testBit  (64 * r.val + c.val) = decide (r.val % 4  = 0 ∧ c.val < 4)  :=
  spreadM_of_blockSum (k := 4)  (by omega) spreadM4_eq
theorem spreadM2_spec  : ∀ r c : Fin 64, spreadM2.testBit  (64 * r.val + c.val) = decide (r.val % 2  = 0 ∧ c.val < 2)  :=
  spreadM_of_blockSum (k := 2)  (by omega) spreadM2_eq
theorem spreadM1_spec  : ∀ r c : Fin 64, spreadM1.testBit  (64 * r.val + c.val) = decide (r.val % 1  = 0 ∧ c.val < 1)  :=
  spreadM_of_blockSum (k := 1)  (by omega) spreadM1_eq
theorem spreadM1_lt : spreadM1 < 2 ^ 4096 := by decide +kernel
theorem rowSpread_lt (w : Nat) : rowSpread w < 2 ^ 4096 := by
  unfold rowSpread
  dsimp only
  exact Nat.lt_of_le_of_lt Nat.and_le_right spreadM1_lt
theorem rowSpread_testBit {w : Nat} (hw : w < 2 ^ 64) (r c : Nat) (hr : r < 64) (hc : c < 64) :
    (rowSpread w).testBit (64 * r + c) = (decide (c = 0) && w.testBit r) := by
  have h0 : ∀ r c, r < 64 → c < 64 → w.testBit (64 * r + c) = (decide (r % 64 = 0 ∧ c < 64) && w.testBit (r + c)) := by
    intro r c hr hc
    by_cases hr0 : r = 0
    · subst hr0; simp [hc]
    · have hmod : r % 64 ≠ 0 := by omega
      have hge : 64 * r + c ≥ 64 := by omega
      rw [decide_eq_false (by omega), Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hge))
  unfold rowSpread
  dsimp only
  generalize hx32 : Nat.land (Nat.lor w (Nat.shiftLeft w 2016)) spreadM32 = x32
  generalize hx16 : Nat.land (Nat.lor x32 (Nat.shiftLeft x32 1008)) spreadM16 = x16
  generalize hx8  : Nat.land (Nat.lor x16 (Nat.shiftLeft x16 504)) spreadM8 = x8
  generalize hx4  : Nat.land (Nat.lor x8 (Nat.shiftLeft x8 252)) spreadM4 = x4
  generalize hx2  : Nat.land (Nat.lor x4 (Nat.shiftLeft x4 126)) spreadM2 = x2
  have h32 : ∀ r c, r < 64 → c < 64 → x32.testBit (64 * r + c) = (decide (r % 32 = 0 ∧ c < 32) && w.testBit (r + c)) := by
    rw [← hx32]; exact spreadStep_testBit (k := 32) (by omega) (by decide) h0 (fun r c hr hc => spreadM32_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h16 : ∀ r c, r < 64 → c < 64 → x16.testBit (64 * r + c) = (decide (r % 16 = 0 ∧ c < 16) && w.testBit (r + c)) := by
    rw [← hx16]; exact spreadStep_testBit (k := 16) (by omega) (by decide) h32 (fun r c hr hc => spreadM16_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h8 : ∀ r c, r < 64 → c < 64 → x8.testBit (64 * r + c) = (decide (r % 8 = 0 ∧ c < 8) && w.testBit (r + c)) := by
    rw [← hx8]; exact spreadStep_testBit (k := 8) (by omega) (by decide) h16 (fun r c hr hc => spreadM8_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h4 : ∀ r c, r < 64 → c < 64 → x4.testBit (64 * r + c) = (decide (r % 4 = 0 ∧ c < 4) && w.testBit (r + c)) := by
    rw [← hx4]; exact spreadStep_testBit (k := 4) (by omega) (by decide) h8 (fun r c hr hc => spreadM4_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h2 : ∀ r c, r < 64 → c < 64 → x2.testBit (64 * r + c) = (decide (r % 2 = 0 ∧ c < 2) && w.testBit (r + c)) := by
    rw [← hx2]; exact spreadStep_testBit (k := 2) (by omega) (by decide) h4 (fun r c hr hc => spreadM2_spec ⟨r,hr⟩ ⟨c,hc⟩)
  have h1 := spreadStep_testBit (k := 1) (by omega) (by decide) h2 (fun r c hr hc => spreadM1_spec ⟨r,hr⟩ ⟨c,hc⟩) r c hr hc
  exact h1.trans (by by_cases hc0 : c = 0 <;> simp [hc0, Nat.mod_one])
theorem rowSpread_eq_blockSum {w : Nat} (hw : w < 2 ^ 64) :
    rowSpread w = blockSum (fun r => if w.testBit r then 1 else 0) 64 := by
  have hf : ∀ r, (if w.testBit r then 1 else 0) < 2 ^ 64 := fun r => by split <;> decide
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4096
  · have hrc : k = 64 * (k / 64) + k % 64 := by omega
    have hr : k / 64 < 64 := by omega
    have hc : k % 64 < 64 := Nat.mod_lt k (by decide)
    rw [hrc, rowSpread_testBit hw _ _ hr hc, blockSum_testBit _ hf 64 _ _ hc, if_pos hr]
    cases w.testBit (k / 64) <;> by_cases hc0 : k % 64 = 0 <;> simp [hc0]
    have hpow : 2 ^ 1 ≤ 2 ^ (k % 64) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.testBit_lt_two_pow (by omega : 1 < 2 ^ (k % 64))
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (rowSpread_lt w) (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (blockSum_lt _ hf 64) (Nat.pow_le_pow_right (by omega) (by omega)))]
theorem mul_full64_lt {w : Nat} (hw : w < 2 ^ 64) : Nat.mul full64 (rowSpread w) < 2 ^ 4096 := by
  change full64 * rowSpread w < 2 ^ 4096
  rw [rowSpread_eq_blockSum hw, ← blockSum_mul]
  have hf : ∀ r, full64 * (if w.testBit r then 1 else 0) < 2 ^ 64 := fun r => by split <;> decide
  simpa using blockSum_lt _ hf 64
theorem mul_full64_testBit {w r c : Nat} (hw : w < 2 ^ 64) (hr : r < 64) (hc : c < 64) :
    (Nat.mul full64 (rowSpread w)).testBit (64 * r + c) = w.testBit r := by
  change (full64 * rowSpread w).testBit (64 * r + c) = w.testBit r
  rw [rowSpread_eq_blockSum hw, ← blockSum_mul]
  have hf : ∀ i, full64 * (if w.testBit i then 1 else 0) < 2 ^ 64 := fun i => by split <;> decide
  rw [blockSum_testBit _ hf 64 r c hc, if_pos hr]
  cases w.testBit r with
  | false => simp
  | true =>
    simp only [ite_true, Nat.mul_one]
    have hfull : full64 = 2 ^ 64 - 1 := by decide
    rw [hfull, Nat.testBit_two_pow_sub_one, decide_eq_true hc]
theorem sub_shift64_eq_mul_full64 (rs : Nat) :
    Nat.sub (Nat.shiftLeft rs 64) rs = Nat.mul full64 rs := by
  have hfull : full64 + 1 = 2 ^ 64 := by decide
  change (rs <<< 64) - rs = full64 * rs
  rw [Nat.shiftLeft_eq]
  have hadd : full64 * rs + rs = rs * 2 ^ 64 := by
    calc full64 * rs + rs = (full64 + 1) * rs := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 ^ 64 * rs := by rw [hfull]
      _ = rs * 2 ^ 64 := Nat.mul_comm _ _
  rw [← hadd, Nat.add_sub_cancel]
theorem diffPairs_lt {w : Nat} (hw : w < 2 ^ 64) : diffPairs w < 2 ^ 4096 := by
  unfold diffPairs
  dsimp only
  rw [sub_shift64_eq_mul_full64]
  simpa [nxor_eq] using Nat.xor_lt_two_pow (mul_full64_lt hw) (mul_lanePattern_lt hw)
theorem diffPairs_testBit {w r c : Nat} (hw : w < 2 ^ 64) (hr : r < 64) (hc : c < 64) :
    (diffPairs w).testBit (64 * r + c) = (w.testBit r != w.testBit c) := by
  unfold diffPairs
  dsimp only
  rw [sub_shift64_eq_mul_full64, nxor_eq, Nat.testBit_xor, mul_full64_testBit hw hr hc, mul_lanePattern_testBit hw hr hc]
theorem mm_lt {m : Nat} (hm : m < 2 ^ 64) :
    Nat.land (Nat.mul full64 (rowSpread m)) (Nat.mul lanePattern m) < 2 ^ 4096 :=
  land_lt_pow (mul_full64_lt hm)
theorem mm_testBit {m r c : Nat} (hm : m < 2 ^ 64) (hr : r < 64) (hc : c < 64) :
    (Nat.land (Nat.mul full64 (rowSpread m)) (Nat.mul lanePattern m)).testBit (64 * r + c) =
      (m.testBit r && m.testBit c) := by
  rw [nland_eq, Nat.testBit_and, mul_full64_testBit hm hr hc, mul_lanePattern_testBit hm hr hc]
theorem lane_hasHit_fast_bit63 {x : Nat} (hx : x < 2 ^ 63) :
    (x + (2 ^ 63 - 1)).testBit 63 = decide (x ≠ 0) := by
  by_cases h0 : x = 0
  · subst h0; decide
  · rw [decide_eq_true h0]
    have hge : 2 ^ 63 ≤ x + (2 ^ 63 - 1) := by omega
    have hlt : x + (2 ^ 63 - 1) < 2 * 2 ^ 63 := by omega
    have hdiv : (x + (2 ^ 63 - 1)) / 2 ^ 63 = 1 := by omega
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
theorem hasHitFast_spec {eq mc : Nat} (heq : eq < 2 ^ 4096)
    (hno63 : ∀ r, r < 64 → (Nat.land eq mc).testBit (64 * r + 63) = false) :
    let h := Nat.land (Nat.add laneLow (Nat.land eq mc)) laneHigh
    h < 2 ^ 4096 ∧
    (∀ r c, r < 64 → c < 63 → h.testBit (64 * r + c) = false) ∧
    (∀ r, r < 64 → (h.testBit (64 * r + 63) = true ↔ ∃ c, c < 64 ∧ (Nat.land eq mc).testBit (64 * r + c) = true)) := by
  intro h
  have hbits_lt : Nat.land eq mc < 2 ^ 4096 := land_lt_pow heq
  let lane := fun r => (Nat.land eq mc / 2 ^ (64 * r)) % 2 ^ 64
  have hlane_lt63 : ∀ r, r < 64 → lane r < 2 ^ 63 := by
    intro r hr
    have hlt64 : lane r < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hb63 : (lane r).testBit 63 = false := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
      exact hno63 r hr
    by_contra hge
    have hge' : 2 ^ 63 ≤ lane r := Nat.le_of_not_lt hge
    have hdiv : lane r / 2 ^ 63 = 1 := by omega
    have ht : (lane r).testBit 63 = true := by rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
    rw [ht] at hb63; exact Bool.noConfusion hb63
  have hsum_eq : Nat.add laneLow (Nat.land eq mc) = blockSum (fun r => lane r + (2 ^ 63 - 1)) 64 := by
    change laneLow + Nat.land eq mc = _
    rw [Nat.add_comm, eq_blockSum_of_lt hbits_lt, laneLow_eq, ← blockSum_add]
  have hfb : ∀ r, (if r < 64 then lane r + (2 ^ 63 - 1) else 0) < 2 ^ 64 := by
    intro r; split
    · rename_i hr; have := hlane_lt63 r hr; omega
    · decide
  have hsum_eq' : blockSum (fun r => lane r + (2 ^ 63 - 1)) 64 = blockSum (fun r => if r < 64 then lane r + (2 ^ 63 - 1) else 0) 64 := by
    have gen : ∀ n, n ≤ 64 → blockSum (fun r => lane r + (2 ^ 63 - 1)) n = blockSum (fun r => if r < 64 then lane r + (2 ^ 63 - 1) else 0) n := by
      intro n hn; induction n with
      | zero => rfl
      | succ n ih =>
        unfold blockSum
        rw [ih (by omega), if_pos (by omega)]
    exact gen 64 (Nat.le_refl _)
  have hhigh_lt : laneHigh < 2 ^ 4096 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · have : h ≤ laneHigh := by simpa [h, nland_eq] using Nat.and_le_right
    exact Nat.lt_of_le_of_lt this hhigh_lt
  · intro r c hr hc
    simp only [h, nland_eq, Nat.testBit_and]
    have hlh : laneHigh.testBit (64 * r + c) = false := by
      rw [laneHigh_eq, blockSum_testBit (fun _ => 2 ^ 63) (fun _ => by decide) 64 r c (by omega), if_pos hr,
        Nat.testBit_two_pow, decide_eq_false (by omega)]
    simp [hlh]
  · intro r hr
    have hlh : laneHigh.testBit (64 * r + 63) = true := by
      rw [laneHigh_eq, blockSum_testBit (fun _ => 2 ^ 63) (fun _ => by decide) 64 r 63 (by omega), if_pos hr,
        Nat.testBit_two_pow, decide_eq_true rfl]
    have hbit : h.testBit (64 * r + 63) = (Nat.add laneLow (Nat.land eq mc)).testBit (64 * r + 63) := by
      change (Nat.add laneLow (Nat.land eq mc) &&& laneHigh).testBit (64 * r + 63) = _
      rw [Nat.testBit_and, hlh, Bool.and_true]
    rw [hbit, hsum_eq, hsum_eq', blockSum_testBit _ hfb 64 r 63 (by omega), if_pos hr, if_pos hr,
      lane_hasHit_fast_bit63 (hlane_lt63 r hr), decide_eq_true_eq]
    constructor
    · intro hne
      have htb : ∃ c, (lane r).testBit c = true := by
        by_contra hall
        push_neg at hall
        apply hne
        apply Nat.eq_of_testBit_eq
        intro c
        simpa [Nat.zero_testBit] using hall c
      obtain ⟨c, hc⟩ := htb
      have hclt : c < 64 := by
        by_contra hge
        have hlt : lane r < 2 ^ c := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge))
        rw [Nat.testBit_lt_two_pow hlt] at hc; exact Bool.noConfusion hc
      rw [Nat.testBit_mod_two_pow, decide_eq_true hclt, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm] at hc
      exact ⟨c, hclt, hc⟩
    · rintro ⟨c, hclt, hc⟩ h0
      have hcf : (lane r).testBit c = false := by rw [h0]; exact Nat.zero_testBit c
      rw [Nat.testBit_mod_two_pow, decide_eq_true hclt, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm] at hcf
      rw [hc] at hcf; exact Bool.noConfusion hcf
theorem hasHitGen_spec {eq mc : Nat} (heq : eq < 2 ^ 4096) :
    let b := Nat.land eq mc
    let h := Nat.land (Nat.lor (Nat.add laneLow (Nat.land b laneLow)) b) laneHigh
    h < 2 ^ 4096 ∧
    (∀ r, r < 64 → (h.testBit (64 * r + 63) = true ↔ ∃ c, c < 64 ∧ b.testBit (64 * r + c) = true)) := by
  intro b h
  have hb_lt : b < 2 ^ 4096 := land_lt_pow heq
  have hno63 : ∀ r, r < 64 → (Nat.land b laneLow).testBit (64 * r + 63) = false := by
    intro r hr
    rw [nland_eq, Nat.testBit_and, laneLow_eq,
      blockSum_testBit (fun _ => 2 ^ 63 - 1) (fun _ => by decide) 64 r 63 (by omega), if_pos hr]
    have ht : (2 ^ 63 - 1 : Nat).testBit 63 = false := by decide
    rw [ht, Bool.and_false]
  have hfast := hasHitFast_spec hb_lt hno63
  have hhigh_lt : laneHigh < 2 ^ 4096 := by decide +kernel
  refine ⟨?_, ?_⟩
  · have : h ≤ laneHigh := by simpa [h, nland_eq] using Nat.and_le_right
    exact Nat.lt_of_le_of_lt this hhigh_lt
  · intro r hr
    have hlh : laneHigh.testBit (64 * r + 63) = true := by
      rw [laneHigh_eq, blockSum_testBit (fun _ => 2 ^ 63) (fun _ => by decide) 64 r 63 (by omega), if_pos hr,
        Nat.testBit_two_pow, decide_eq_true rfl]
    have h1 : h.testBit (64 * r + 63) =
        ((Nat.land (Nat.add laneLow (Nat.land b laneLow)) laneHigh).testBit (64 * r + 63) || b.testBit (64 * r + 63)) := by
      simp [h, nland_eq, nlor_eq, Nat.testBit_and, Nat.testBit_or, hlh]
    rw [h1, Bool.or_eq_true, hfast.2.2 r hr]
    constructor
    · rintro (⟨c, hc, hcb⟩ | hb63)
      · rw [nland_eq, Nat.testBit_and, Bool.and_eq_true] at hcb
        exact ⟨c, hc, hcb.1⟩
      · exact ⟨63, by omega, hb63⟩
    · rintro ⟨c, hc, hcb⟩
      by_cases hc63 : c = 63
      · subst hc63; exact Or.inr hcb
      · left
        refine ⟨c, hc, ?_⟩
        rw [nland_eq, Nat.testBit_and, hcb, Bool.true_and, laneLow_eq,
          blockSum_testBit (fun _ => 2 ^ 63 - 1) (fun _ => by decide) 64 r c hc, if_pos hr,
          Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
structure CtxSpec (r : RestN) (ctx : Ctx) : Prop where
  hm : r.mask < 2 ^ 64
  hg : r.g < 2 ^ 64
  hh : r.h < 2 ^ 64
  hg_sub : ∀ i, r.g.testBit i = true → r.mask.testBit i = true
  hh_sub : ∀ i, r.h.testBit i = true → r.mask.testBit i = true
  g_eq : ctx.g = r.g
  h_eq : ctx.h = r.h
  mm_eq : ctx.mm = Nat.land (Nat.mul full64 (rowSpread r.mask)) (Nat.mul lanePattern r.mask)
  needA_eq : ctx.needA = Nat.land (diffPairs r.g) ctx.mm
  needB_eq : ctx.needB = Nat.land (diffPairs r.h) ctx.mm
  want_eq : ctx.want = Nat.lor ctx.needA ctx.needB
  cols_ok : ∃ c0 c1 c2 c3 : Nat,
    c0 < 2 ^ 64 ∧ c1 < 2 ^ 64 ∧ c2 < 2 ^ 64 ∧ c3 < 2 ^ 64 ∧
    c0.testBit 63 = false ∧ c1.testBit 63 = false ∧ c2.testBit 63 = false ∧
    ctx.mc0 = Nat.mul lanePattern c0 ∧ ctx.mc1 = Nat.mul lanePattern c1 ∧
    ctx.mc2 = Nat.mul lanePattern c2 ∧ ctx.mc3 = Nat.mul lanePattern c3 ∧
    (∀ i, c0.testBit i = true → c1.testBit i = false ∧ c2.testBit i = false ∧ c3.testBit i = false) ∧
    (∀ i, c1.testBit i = true → c2.testBit i = false ∧ c3.testBit i = false) ∧
    (∀ i, c2.testBit i = true → c3.testBit i = false) ∧
    (∀ p q : Nat, ∀ a b : Nat, a ∈ [c0, c1, c2, c3] → b ∈ [c0, c1, c2, c3] →
      a ≠ b → a.testBit p = true → b.testBit q = true →
      (r.g.testBit p ≠ r.g.testBit q ∨ r.h.testBit p ≠ r.h.testBit q))
theorem makeCtx_spec (r : RestN) (ds : List RestN)
    (hm : r.mask < 2 ^ 64)
    (hg_sub : ∀ i, r.g.testBit i = true → r.mask.testBit i = true)
    (hh_sub : ∀ i, r.h.testBit i = true → r.mask.testBit i = true) :
    CtxSpec r (makeCtx r ds) := by
  have hg : r.g < 2 ^ 64 := by
    have hle : r.g ≤ r.mask := by
      have : Nat.land r.g r.mask = r.g := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [nland_eq, Nat.testBit_and]
        cases h : r.g.testBit k with | false => simp | true => simp [hg_sub k h]
      rw [← this]; simpa [nland_eq] using Nat.and_le_right
    omega
  have hh : r.h < 2 ^ 64 := by
    have hle : r.h ≤ r.mask := by
      have : Nat.land r.h r.mask = r.h := by
        apply Nat.eq_of_testBit_eq; intro k
        simp only [nland_eq, Nat.testBit_and]
        cases h : r.h.testBit k with | false => simp | true => simp [hh_sub k h]
      rw [← this]; simpa [nland_eq] using Nat.and_le_right
    omega
  let d0 := Nat.land r.g r.h
  let d1 := Nat.sub r.g d0
  let d2 := Nat.sub r.h d0
  let d3 := Nat.sub r.mask (Nat.lor r.g r.h)
  have hd0 : ∀ i, d0.testBit i = (r.g.testBit i && r.h.testBit i) := fun i => by
    simp [d0, nland_eq, Nat.testBit_and]
  have hd1 : ∀ i, d1.testBit i = (r.g.testBit i && !r.h.testBit i) := fun i => by
    have hsub : ∀ k, d0.testBit k = true → r.g.testBit k = true := by
      intro k hk; rw [hd0] at hk; exact (Bool.and_eq_true_iff.mp hk).1
    rw [show d1 = Nat.sub r.g d0 from rfl, testBit_sub_of_sub hsub, hd0]
    cases r.g.testBit i <;> cases r.h.testBit i <;> rfl
  have hd2 : ∀ i, d2.testBit i = (!r.g.testBit i && r.h.testBit i) := fun i => by
    have hsub : ∀ k, d0.testBit k = true → r.h.testBit k = true := by
      intro k hk; rw [hd0] at hk; exact (Bool.and_eq_true_iff.mp hk).2
    rw [show d2 = Nat.sub r.h d0 from rfl, testBit_sub_of_sub hsub, hd0]
    cases r.g.testBit i <;> cases r.h.testBit i <;> rfl
  have hd3 : ∀ i, d3.testBit i = (r.mask.testBit i && !r.g.testBit i && !r.h.testBit i) := fun i => by
    have hsub : ∀ k, (Nat.lor r.g r.h).testBit k = true → r.mask.testBit k = true := by
      intro k hk; rw [nlor_eq, Nat.testBit_or, Bool.or_eq_true] at hk
      exact hk.elim (hg_sub k) (hh_sub k)
    rw [show d3 = Nat.sub r.mask (Nat.lor r.g r.h) from rfl, testBit_sub_of_sub hsub, nlor_eq, Nat.testBit_or]
    cases r.mask.testBit i <;> cases r.g.testBit i <;> cases r.h.testBit i <;> rfl
  have hlt0 : d0 < 2 ^ 64 := land_lt_pow hg
  have hlt1 : d1 < 2 ^ 64 := sub_lt_pow hg
  have hlt2 : d2 < 2 ^ 64 := sub_lt_pow hh
  have hlt3 : d3 < 2 ^ 64 := sub_lt_pow hm
  have hg0 : ∀ p, d0.testBit p = true → r.g.testBit p = true ∧ r.h.testBit p = true := fun p h => by
    rw [hd0, Bool.and_eq_true] at h; exact h
  have hg1 : ∀ p, d1.testBit p = true → r.g.testBit p = true ∧ r.h.testBit p = false := fun p h => by
    rw [hd1, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h
  have hg2 : ∀ p, d2.testBit p = true → r.g.testBit p = false ∧ r.h.testBit p = true := fun p h => by
    rw [hd2, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h
  have hg3 : ∀ p, d3.testBit p = true → r.g.testBit p = false ∧ r.h.testBit p = false := fun p h => by
    rw [hd3, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h; exact ⟨h.1.2, h.2⟩
  have hdisj : ∀ a b : Nat, a ∈ [d0, d1, d2, d3] → b ∈ [d0, d1, d2, d3] → a ≠ b →
      ∀ p q, a.testBit p = true → b.testBit q = true →
        (r.g.testBit p ≠ r.g.testBit q ∨ r.h.testBit p ≠ r.h.testBit q) := by
    intro a b ha hb hne p q hap hbq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (try have hp := hg0 p hap); (try have hp := hg1 p hap); (try have hp := hg2 p hap); (try have hp := hg3 p hap);
        (try have hq := hg0 q hbq); (try have hq := hg1 q hbq); (try have hq := hg2 q hbq); (try have hq := hg3 q hbq);
        rw [hp.1, hp.2, hq.1, hq.2]; decide
  have hsep_pair : ∀ a b : Nat, a ∈ [d0, d1, d2, d3] → b ∈ [d0, d1, d2, d3] → a ≠ b →
      ∀ i, a.testBit i = true → b.testBit i = false := by
    intro a b ha hb hne i hai
    cases hbi : b.testBit i with
    | false => rfl
    | true => exact False.elim ((hdisj a b ha hb hne i i hai hbi).elim (fun h => h rfl) (fun h => h rfl))
  have h01 : ∀ i, d0.testBit i = true → d1.testBit i = false := fun i h => by
    rw [hd0] at h; rw [hd1]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h02 : ∀ i, d0.testBit i = true → d2.testBit i = false := fun i h => by
    rw [hd0] at h; rw [hd2]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h03 : ∀ i, d0.testBit i = true → d3.testBit i = false := fun i h => by
    rw [hd0] at h; rw [hd3]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h10 : ∀ i, d1.testBit i = true → d0.testBit i = false := fun i h => by
    rw [hd1] at h; rw [hd0]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h12 : ∀ i, d1.testBit i = true → d2.testBit i = false := fun i h => by
    rw [hd1] at h; rw [hd2]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h13 : ∀ i, d1.testBit i = true → d3.testBit i = false := fun i h => by
    rw [hd1] at h; rw [hd3]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h20 : ∀ i, d2.testBit i = true → d0.testBit i = false := fun i h => by
    rw [hd2] at h; rw [hd0]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h21 : ∀ i, d2.testBit i = true → d1.testBit i = false := fun i h => by
    rw [hd2] at h; rw [hd1]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> decide
  have h23 : ∀ i, d2.testBit i = true → d3.testBit i = false := fun i h => by
    rw [hd2] at h; rw [hd3]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h30 : ∀ i, d3.testBit i = true → d0.testBit i = false := fun i h => by
    rw [hd3] at h; rw [hd0]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h31 : ∀ i, d3.testBit i = true → d1.testBit i = false := fun i h => by
    rw [hd3] at h; rw [hd1]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  have h32 : ∀ i, d3.testBit i = true → d2.testBit i = false := fun i h => by
    rw [hd3] at h; rw [hd2]; revert h; cases r.g.testBit i <;> cases r.h.testBit i <;> cases r.mask.testBit i <;> decide
  refine ⟨hm, hg, hh, hg_sub, hh_sub, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have h63 (x : Nat) : (Nat.beq (Nat.land x (Nat.shiftLeft 1 63)) 0 = true ↔ x.testBit 63 = false) := by
    rw [testBit_eq_land_shiftLeft]
    cases Nat.beq (Nat.land x (Nat.shiftLeft 1 63)) 0 <;> simp
  unfold makeCtx
  dsimp only
  change ∃ c0 c1 c2 c3, _
  cases hb0 : Nat.beq (Nat.land d0 (Nat.shiftLeft 1 63)) 0 with
  | false =>
    have hd0_63 : d0.testBit 63 = true := by
      have hne := (h63 d0).not.mp (by rw [hb0]; decide)
      cases h : d0.testBit 63 with | true => rfl | false => exact False.elim (hne h)
    refine ⟨d1, d2, d3, d0, hlt1, hlt2, hlt3, hlt0, h01 63 hd0_63, h02 63 hd0_63, h03 63 hd0_63, rfl, rfl, rfl, rfl,
      fun i hi => ⟨h12 i hi, h13 i hi, h10 i hi⟩,
      fun i hi => ⟨h23 i hi, h20 i hi⟩,
      fun i hi => h30 i hi, ?_⟩
    intro p q a b ha hb hne hap hbq
    have ha' : a ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto
    have hb' : b ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto
    exact hdisj a b ha' hb' hne p q hap hbq
  | true =>
    have hd0_63 : d0.testBit 63 = false := (h63 d0).mp hb0
    cases hb1 : Nat.beq (Nat.land d1 (Nat.shiftLeft 1 63)) 0 with
    | false =>
      have hd1_63 : d1.testBit 63 = true := by
        have hne := (h63 d1).not.mp (by rw [hb1]; decide)
        cases h : d1.testBit 63 with | true => rfl | false => exact False.elim (hne h)
      refine ⟨d0, d2, d3, d1, hlt0, hlt2, hlt3, hlt1, hd0_63, h12 63 hd1_63, h13 63 hd1_63, rfl, rfl, rfl, rfl,
        fun i hi => ⟨h02 i hi, h03 i hi, h01 i hi⟩,
        fun i hi => ⟨h23 i hi, h21 i hi⟩,
        fun i hi => h31 i hi, ?_⟩
      intro p q a b ha hb hne hap hbq
      have ha' : a ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto
      have hb' : b ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto
      exact hdisj a b ha' hb' hne p q hap hbq
    | true =>
      have hd1_63 : d1.testBit 63 = false := (h63 d1).mp hb1
      cases hb2 : Nat.beq (Nat.land d2 (Nat.shiftLeft 1 63)) 0 with
      | false =>
        have hd2_63 : d2.testBit 63 = true := by
          have hne := (h63 d2).not.mp (by rw [hb2]; decide)
          cases h : d2.testBit 63 with | true => rfl | false => exact False.elim (hne h)
        refine ⟨d0, d1, d3, d2, hlt0, hlt1, hlt3, hlt2, hd0_63, hd1_63, h23 63 hd2_63, rfl, rfl, rfl, rfl,
          fun i hi => ⟨h01 i hi, h03 i hi, h02 i hi⟩,
          fun i hi => ⟨h13 i hi, h12 i hi⟩,
          fun i hi => h32 i hi, ?_⟩
        intro p q a b ha hb hne hap hbq
        have ha' : a ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto
        have hb' : b ∈ [d0, d1, d2, d3] := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto
        exact hdisj a b ha' hb' hne p q hap hbq
      | true =>
        have hd2_63 : d2.testBit 63 = false := (h63 d2).mp hb2
        refine ⟨d0, d1, d2, d3, hlt0, hlt1, hlt2, hlt3, hd0_63, hd1_63, hd2_63, rfl, rfl, rfl, rfl,
          fun i hi => ⟨h01 i hi, h02 i hi, h03 i hi⟩,
          fun i hi => ⟨h12 i hi, h13 i hi⟩,
          fun i hi => h23 i hi, ?_⟩
        intro p q a b ha hb hne hap hbq
        exact hdisj a b ha hb hne p q hap hbq
theorem exists_bit_of_ne_zero {x n : Nat} (hx : x < 2 ^ n) (hne : x ≠ 0) :
    ∃ k, k < n ∧ x.testBit k = true := by
  by_contra hall
  push_neg at hall
  apply hne
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simpa [Nat.zero_testBit] using hall k hk
  · rw [Nat.zero_testBit, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))]
def matrixTripleAux (h0 h1 h2 h3 : Nat) : Bool :=
  let o01 := Nat.lor h0 h1
  match Nat.beq o01 0 with
  | true => false
  | false =>
    let t01 := Nat.land h0 h1
    match Nat.beq (Nat.land t01 h2) 0 with
    | false => true
    | true =>
      let two012 := Nat.lor t01 (Nat.land o01 h2)
      match Nat.beq two012 0 with
      | true => false
      | false =>
        match Nat.beq (Nat.land two012 h3) 0 with
        | true => false
        | false => true
theorem matrixTriple_eq_aux (ctx : Ctx) (eq : Nat) :
    matrixTriple ctx eq =
      matrixTripleAux
        (Nat.land (Nat.add laneLow (Nat.land eq ctx.mc0)) laneHigh)
        (Nat.land (Nat.add laneLow (Nat.land eq ctx.mc1)) laneHigh)
        (Nat.land (Nat.add laneLow (Nat.land eq ctx.mc2)) laneHigh)
        (let b3 := Nat.land eq ctx.mc3; Nat.land (Nat.lor (Nat.add laneLow (Nat.land b3 laneLow)) b3) laneHigh) := by
  rfl
theorem matrixTriple_bits {h0 h1 h2 h3 : Nat}
    (hh0 : h0 < 2 ^ 4096) (hh1 : h1 < 2 ^ 4096)
    (h0c : ∀ r c, r < 64 → c < 63 → h0.testBit (64 * r + c) = false)
    (h1c : ∀ r c, r < 64 → c < 63 → h1.testBit (64 * r + c) = false)
    (hok : matrixTripleAux h0 h1 h2 h3 = true) :
    ∃ row : Fin 64,
      (h0.testBit (64 * row.val + 63) = true ∧ h1.testBit (64 * row.val + 63) = true ∧ h2.testBit (64 * row.val + 63) = true) ∨
      (h0.testBit (64 * row.val + 63) = true ∧ h1.testBit (64 * row.val + 63) = true ∧ h3.testBit (64 * row.val + 63) = true) ∨
      (h0.testBit (64 * row.val + 63) = true ∧ h2.testBit (64 * row.val + 63) = true ∧ h3.testBit (64 * row.val + 63) = true) ∨
      (h1.testBit (64 * row.val + 63) = true ∧ h2.testBit (64 * row.val + 63) = true ∧ h3.testBit (64 * row.val + 63) = true) := by
  unfold matrixTripleAux at hok
  dsimp only at hok
  cases hq1 : Nat.beq (Nat.lor h0 h1) 0 with
  | true => rw [hq1] at hok; exact Bool.noConfusion hok
  | false =>
    rw [hq1] at hok
    cases hq2 : Nat.beq (Nat.land (Nat.land h0 h1) h2) 0 with
    | false =>
      have hne : Nat.land (Nat.land h0 h1) h2 ≠ 0 := nbeq_false.mp hq2
      have hlt : Nat.land (Nat.land h0 h1) h2 < 2 ^ 4096 := land_lt_pow (land_lt_pow hh0)
      obtain ⟨k, hk, hkb⟩ := exists_bit_of_ne_zero hlt hne
      have hr : k / 64 < 64 := by omega
      have hc : k % 64 < 64 := Nat.mod_lt k (by decide)
      have hrc : k = 64 * (k / 64) + k % 64 := by omega
      rw [hrc, nland_eq, nland_eq, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hkb
      have hc63 : k % 64 = 63 := by
        by_contra hne63
        have := h0c (k / 64) (k % 64) hr (by omega)
        rw [this] at hkb; exact Bool.noConfusion hkb.1.1
      rw [hc63] at hkb
      exact ⟨⟨k / 64, hr⟩, Or.inl ⟨hkb.1.1, hkb.1.2, hkb.2⟩⟩
    | true =>
      rw [hq2] at hok
      cases hq3 : Nat.beq (Nat.lor (Nat.land h0 h1) (Nat.land (Nat.lor h0 h1) h2)) 0 with
      | true => rw [hq3] at hok; exact Bool.noConfusion hok
      | false =>
        rw [hq3] at hok
        cases hq4 : Nat.beq (Nat.land (Nat.lor (Nat.land h0 h1) (Nat.land (Nat.lor h0 h1) h2)) h3) 0 with
        | true => rw [hq4] at hok; exact Bool.noConfusion hok
        | false =>
          have hne : Nat.land (Nat.lor (Nat.land h0 h1) (Nat.land (Nat.lor h0 h1) h2)) h3 ≠ 0 := nbeq_false.mp hq4
          have hlt : Nat.land (Nat.lor (Nat.land h0 h1) (Nat.land (Nat.lor h0 h1) h2)) h3 < 2 ^ 4096 :=
            land_lt_pow (lor_lt_pow (land_lt_pow hh0) (land_lt_pow (lor_lt_pow hh0 hh1)))
          obtain ⟨k, hk, hkb⟩ := exists_bit_of_ne_zero hlt hne
          have hr : k / 64 < 64 := by omega
          have hc : k % 64 < 64 := Nat.mod_lt k (by decide)
          have hrc : k = 64 * (k / 64) + k % 64 := by omega
          rw [hrc, nland_eq, nlor_eq, nland_eq, nland_eq, nlor_eq,
            Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or,
            Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hkb
          have hc63 : k % 64 = 63 := by
            by_contra hne63
            rcases hkb.1 with ⟨hb0, _⟩ | ⟨hb0 | hb1, _⟩
            · rw [h0c (k / 64) (k % 64) hr (by omega)] at hb0; exact Bool.noConfusion hb0
            · rw [h0c (k / 64) (k % 64) hr (by omega)] at hb0; exact Bool.noConfusion hb0
            · rw [h1c (k / 64) (k % 64) hr (by omega)] at hb1; exact Bool.noConfusion hb1
          rw [hc63] at hkb
          refine ⟨⟨k / 64, hr⟩, ?_⟩
          rcases hkb.1 with ⟨hb0, hb1⟩ | ⟨hb0 | hb1, hb2⟩
          · exact Or.inr (Or.inl ⟨hb0, hb1, hkb.2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨hb0, hb2, hkb.2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hb1, hb2, hkb.2⟩))
theorem matrixTriple_witness {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx) {eq : Nat}
    (heq : eq < 2 ^ 4096) (hok : matrixTriple ctx eq = true) :
    ∃ row i j l : Fin 64,
      eq.testBit (64 * row.val + i.val) = true ∧
      eq.testBit (64 * row.val + j.val) = true ∧
      eq.testBit (64 * row.val + l.val) = true ∧
      (r.g.testBit i.val ≠ r.g.testBit j.val ∨ r.h.testBit i.val ≠ r.h.testBit j.val) ∧
      (r.g.testBit j.val ≠ r.g.testBit l.val ∨ r.h.testBit j.val ≠ r.h.testBit l.val) ∧
      (r.g.testBit i.val ≠ r.g.testBit l.val ∨ r.h.testBit i.val ≠ r.h.testBit l.val) := by
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, h63_0, h63_1, h63_2, hmc0, hmc1, hmc2, hmc3, h0123, h123, h23, hcol⟩ := hs.cols_ok
  have hno63 (c : Nat) (hlt : c < 2 ^ 64) (hb63 : c.testBit 63 = false) :
      ∀ row, row < 64 → (Nat.land eq (Nat.mul lanePattern c)).testBit (64 * row + 63) = false := by
    intro row hr
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit hlt hr (by omega), hb63, Bool.and_false]
  have hf0 := hasHitFast_spec heq (hmc0 ▸ hno63 c0 hc0 h63_0)
  have hf1 := hasHitFast_spec heq (hmc1 ▸ hno63 c1 hc1 h63_1)
  have hf2 := hasHitFast_spec heq (hmc2 ▸ hno63 c2 hc2 h63_2)
  have hf3 := hasHitGen_spec (mc := ctx.mc3) heq
  have extract (row : Fin 64) (a b d : Nat)
      (ha : a ∈ [c0, c1, c2, c3]) (hb : b ∈ [c0, c1, c2, c3]) (hd : d ∈ [c0, c1, c2, c3])
      (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
      (pa : ∃ i, i < 64 ∧ (Nat.land eq (Nat.mul lanePattern a)).testBit (64 * row.val + i) = true)
      (pb : ∃ j, j < 64 ∧ (Nat.land eq (Nat.mul lanePattern b)).testBit (64 * row.val + j) = true)
      (pd : ∃ l, l < 64 ∧ (Nat.land eq (Nat.mul lanePattern d)).testBit (64 * row.val + l) = true)
      (alt : a < 2 ^ 64) (blt : b < 2 ^ 64) (dlt : d < 2 ^ 64) :
      ∃ row i j l : Fin 64,
        eq.testBit (64 * row.val + i.val) = true ∧
        eq.testBit (64 * row.val + j.val) = true ∧
        eq.testBit (64 * row.val + l.val) = true ∧
        (r.g.testBit i.val ≠ r.g.testBit j.val ∨ r.h.testBit i.val ≠ r.h.testBit j.val) ∧
        (r.g.testBit j.val ≠ r.g.testBit l.val ∨ r.h.testBit j.val ≠ r.h.testBit l.val) ∧
        (r.g.testBit i.val ≠ r.g.testBit l.val ∨ r.h.testBit i.val ≠ r.h.testBit l.val) := by
    obtain ⟨i, hi, hai⟩ := pa
    obtain ⟨j, hj, hbj⟩ := pb
    obtain ⟨l, hl, hdl⟩ := pd
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit alt row.isLt hi, Bool.and_eq_true] at hai
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit blt row.isLt hj, Bool.and_eq_true] at hbj
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit dlt row.isLt hl, Bool.and_eq_true] at hdl
    exact ⟨row, ⟨i, hi⟩, ⟨j, hj⟩, ⟨l, hl⟩, hai.1, hbj.1, hdl.1,
      hcol i j a b ha hb hab hai.2 hbj.2,
      hcol j l b d hb hd hbd hbj.2 hdl.2,
      hcol i l a d ha hd had hai.2 hdl.2⟩
  rw [matrixTriple_eq_aux] at hok
  have htriple := matrixTriple_bits hf0.1 hf1.1 hf0.2.1 hf1.2.1 hok
  obtain ⟨row, hcases⟩ := htriple
  have ne_of_bit {a b : Nat} (h1 : ∃ i, a.testBit i = true) (h2 : ∀ i, a.testBit i = true → b.testBit i = false) : a ≠ b := by
    rintro rfl; obtain ⟨i, hi⟩ := h1; rw [h2 i hi] at hi; exact Bool.noConfusion hi
  have ex_bit {a : Nat} (alt : a < 2 ^ 64) (p : ∃ i, i < 64 ∧ (Nat.land eq (Nat.mul lanePattern a)).testBit (64 * row.val + i) = true) :
      ∃ i, a.testBit i = true := by
    obtain ⟨i, hi, hbi⟩ := p
    rw [nland_eq, Nat.testBit_and, mul_lanePattern_testBit alt row.isLt hi, Bool.and_eq_true] at hbi
    exact ⟨i, hbi.2⟩
  rcases hcases with ⟨p0, p1, p2⟩ | ⟨p0, p1, p3⟩ | ⟨p0, p2, p3⟩ | ⟨p1, p2, p3⟩
  · have q0 := hmc0 ▸ (hf0.2.2 row.val row.isLt).mp p0
    have q1 := hmc1 ▸ (hf1.2.2 row.val row.isLt).mp p1
    have q2 := hmc2 ▸ (hf2.2.2 row.val row.isLt).mp p2
    exact extract row c0 c1 c2 (by simp) (by simp) (by simp)
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).1))
      (ne_of_bit (ex_bit hc1 q1) (fun i hi => (h123 i hi).1))
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).2.1))
      q0 q1 q2 hc0 hc1 hc2
  · have q0 := hmc0 ▸ (hf0.2.2 row.val row.isLt).mp p0
    have q1 := hmc1 ▸ (hf1.2.2 row.val row.isLt).mp p1
    have q3 := hmc3 ▸ (hf3.2 row.val row.isLt).mp p3
    exact extract row c0 c1 c3 (by simp) (by simp) (by simp)
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).1))
      (ne_of_bit (ex_bit hc1 q1) (fun i hi => (h123 i hi).2))
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).2.2))
      q0 q1 q3 hc0 hc1 hc3
  · have q0 := hmc0 ▸ (hf0.2.2 row.val row.isLt).mp p0
    have q2 := hmc2 ▸ (hf2.2.2 row.val row.isLt).mp p2
    have q3 := hmc3 ▸ (hf3.2 row.val row.isLt).mp p3
    exact extract row c0 c2 c3 (by simp) (by simp) (by simp)
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).2.1))
      (ne_of_bit (ex_bit hc2 q2) (fun i hi => h23 i hi))
      (ne_of_bit (ex_bit hc0 q0) (fun i hi => (h0123 i hi).2.2))
      q0 q2 q3 hc0 hc2 hc3
  · have q1 := hmc1 ▸ (hf1.2.2 row.val row.isLt).mp p1
    have q2 := hmc2 ▸ (hf2.2.2 row.val row.isLt).mp p2
    have q3 := hmc3 ▸ (hf3.2 row.val row.isLt).mp p3
    exact extract row c1 c2 c3 (by simp) (by simp) (by simp)
      (ne_of_bit (ex_bit hc1 q1) (fun i hi => (h123 i hi).1))
      (ne_of_bit (ex_bit hc2 q2) (fun i hi => h23 i hi))
      (ne_of_bit (ex_bit hc1 q1) (fun i hi => (h123 i hi).2))
      q1 q2 q3 hc1 hc2 hc3
def WsInv (ctx : Ctx) (ws : List (Nat × Nat)) : Prop :=
  (∀ p ∈ ws, p.1 < 2 ^ 64 ∧ p.2 = Nat.land (diffPairs p.1) ctx.mm) ∧
  (ws.map Prod.fst).Nodup
def toWSet (ws : List (Nat × Nat)) : Finset Word :=
  (ws.map (fun p => toW p.1)).toFinset
def toWList (ws : List Nat) : List Word :=
  ws.map toW
theorem toWList_nodup {ws : List Nat} (hlt : ∀ w ∈ ws, w < 2 ^ 64) (hnd : ws.Nodup) :
    (toWList ws).Nodup := by
  induction ws with
  | nil => simp [toWList]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [toWList, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) hnd.2⟩
    rintro ⟨y, hy, heq⟩
    have hxy := toW_inj (hlt y (List.mem_cons_of_mem _ hy)) (hlt x List.mem_cons_self) heq
    exact hnd.1 (hxy ▸ hy)
theorem toWSet_eq_toFinset (ws : List (Nat × Nat)) :
    toWSet ws = (toWList (ws.map Prod.fst)).toFinset := by
  simp [toWSet, toWList, List.map_map, Function.comp_def]
theorem mem_toWSet_iff {ctx : Ctx} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {w : Word} :
    w ∈ toWSet ws ↔ ∃ p ∈ ws, toW p.1 = w := by
  simp [toWSet]
theorem toWSet_card {ctx : Ctx} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) :
    (toWSet ws).card = ws.length := by
  rw [toWSet_eq_toFinset, List.toFinset_card_of_nodup]
  · simp [toWList]
  · exact toWList_nodup (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hinv.1 p hp).1) hinv.2
theorem memW_iff {x : Nat} : ∀ ws : List (Nat × Nat), memW x ws = true ↔ ∃ p ∈ ws, p.1 = x
  | [] => by simp [memW]
  | (w, dw) :: ws => by
    unfold memW
    cases h : Nat.beq x w with
    | true =>
      have hxw : x = w := Nat.eq_of_beq_eq_true h
      subst hxw; simp
    | false =>
      have hxw : x ≠ w := nbeq_false.mp h
      simp [memW_iff ws, Ne.symm hxw]
theorem memNat_iff {x : Nat} : ∀ ws : List Nat, memNat x ws = true ↔ x ∈ ws
  | [] => by simp [memNat]
  | w :: ws => by
    unfold memNat
    cases h : Nat.beq x w with
    | true =>
      have hxw : x = w := Nat.eq_of_beq_eq_true h
      subst hxw; simp
    | false =>
      have hxw : x ≠ w := nbeq_false.mp h
      simp [memNat_iff ws, hxw]
theorem dropOneW_sub {x : Nat} : ∀ ws : List (Nat × Nat), ∀ p ∈ dropOneW x ws, p ∈ ws
  | [], _, hp => by simp [dropOneW] at hp
  | q :: ws, p, hp => by
    unfold dropOneW at hp
    cases h : Nat.beq x q.1 with
    | true => simp [h] at hp; exact List.mem_cons_of_mem _ hp
    | false =>
      simp only [h, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dropOneW_sub ws p hp)
theorem dropOneW_nodup {x : Nat} : ∀ ws : List (Nat × Nat), (ws.map Prod.fst).Nodup →
    ((dropOneW x ws).map Prod.fst).Nodup ∧
    (∀ p, p ∈ dropOneW x ws ↔ p ∈ ws ∧ p.1 ≠ x)
  | [], _ => by simp [dropOneW]
  | q :: ws, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := dropOneW_nodup (x := x) ws hnd.2
    unfold dropOneW
    cases h : Nat.beq x q.1 with
    | true =>
      have hxq : x = q.1 := Nat.eq_of_beq_eq_true h
      subst hxq
      refine ⟨hnd.2, fun p => ?_⟩
      constructor
      · intro hp
        refine ⟨List.mem_cons_of_mem _ hp, fun heq => hnd.1 ?_⟩
        exact List.mem_map.mpr ⟨p, hp, heq⟩
      · rintro ⟨hp, hne⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd rfl hne
        · exact hp
    | false =>
      have hxq : x ≠ q.1 := nbeq_false.mp h
      refine ⟨?_, fun p => ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => hnd.1 ?_, ih.1⟩
        obtain ⟨p, hp, hpq⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨p, dropOneW_sub ws p hp, hpq⟩
      · simp only [List.mem_cons, ih.2]
        constructor
        · rintro (rfl | ⟨hp, hne⟩)
          · exact ⟨Or.inl rfl, Ne.symm hxq⟩
          · exact ⟨Or.inr hp, hne⟩
        · rintro ⟨rfl | hp, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hp, hne⟩
theorem dropOneW_inv {ctx : Ctx} {x : Nat} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) :
    WsInv ctx (dropOneW x ws) := by
  have hd := dropOneW_nodup (x := x) ws hinv.2
  exact ⟨fun p hp => hinv.1 p ((hd.2 p).mp hp).1, hd.1⟩
theorem dropOneW_length {x : Nat} {ws : List (Nat × Nat)} (hnd : (ws.map Prod.fst).Nodup)
    (hx : ∃ p ∈ ws, p.1 = x) : (dropOneW x ws).length + 1 = ws.length := by
  induction ws with
  | nil => obtain ⟨_, hp, _⟩ := hx; cases hp
  | cons q ws ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold dropOneW
    cases h : Nat.beq x q.1 with
    | true => simp
    | false =>
      have hne : x ≠ q.1 := nbeq_false.mp h
      have hx' : ∃ p ∈ ws, p.1 = x := by
        obtain ⟨p, hp, hpx⟩ := hx
        rcases List.mem_cons.mp hp with rfl | hp
        · exact absurd hpx.symm hne
        · exact ⟨p, hp, hpx⟩
      simp only [List.length_cons]
      have := ih hnd.2 hx'
      omega
def OnceMoreInv (o m : Nat) (ws : List (Nat × Nat)) (mm : Nat) : Prop :=
  (∀ k, m.testBit k = true → o.testBit k = true) ∧
  (∀ k, o.testBit k = true → mm.testBit k = true) ∧
  (∀ k, o.testBit k = true ↔ ∃ p ∈ ws, p.2.testBit k = true) ∧
  (∀ k, (o.testBit k = true ∧ m.testBit k = false) ↔
    ∃ p ∈ ws, p.2.testBit k = true ∧ ∀ q ∈ ws, q.2.testBit k = true → q.1 = p.1)
def OnceMore3Inv (c1 c2 c3 : Nat) (ws : List (Nat × Nat)) (mm : Nat) : Prop :=
  (∀ k, c3.testBit k = true → c2.testBit k = true) ∧
  (∀ k, c2.testBit k = true → c1.testBit k = true) ∧
  (∀ k, c1.testBit k = true → mm.testBit k = true) ∧
  (∀ k, c1.testBit k = true ↔ ∃ p ∈ ws, p.2.testBit k = true) ∧
  (∀ k, c2.testBit k = true ↔ ∃ p ∈ ws, ∃ q ∈ ws, p.1 ≠ q.1 ∧ p.2.testBit k = true ∧ q.2.testBit k = true) ∧
  (∀ k, c3.testBit k = true ↔ ∃ p ∈ ws, ∃ q ∈ ws, ∃ u ∈ ws,
    p.1 ≠ q.1 ∧ p.1 ≠ u.1 ∧ q.1 ≠ u.1 ∧ p.2.testBit k = true ∧ q.2.testBit k = true ∧ u.2.testBit k = true)
theorem OnceMore3Inv.toOnceMore {c1 c2 c3 : Nat} {ws : List (Nat × Nat)} {mm : Nat}
    (h : OnceMore3Inv c1 c2 c3 ws mm) : OnceMoreInv c1 c2 ws mm := by
  obtain ⟨_, h21, h1m, h1, h2, _⟩ := h
  refine ⟨h21, h1m, h1, fun k => ?_⟩
  constructor
  · rintro ⟨hc1, hc2⟩
    obtain ⟨p, hp, hpk⟩ := (h1 k).mp hc1
    refine ⟨p, hp, hpk, fun q hq hqk => ?_⟩
    by_contra hne
    have := (h2 k).mpr ⟨p, hp, q, hq, Ne.symm hne, hpk, hqk⟩
    rw [hc2] at this; exact Bool.noConfusion this
  · rintro ⟨p, hp, hpk, huniq⟩
    refine ⟨(h1 k).mpr ⟨p, hp, hpk⟩, ?_⟩
    cases hc2 : c2.testBit k with
    | false => rfl
    | true =>
      obtain ⟨a, ha, b, hb, hab, hak, hbk⟩ := (h2 k).mp hc2
      exact False.elim (hab ((huniq a ha hak).trans (huniq b hb hbk).symm))
theorem onceMore3_nil (mm : Nat) : OnceMore3Inv 0 0 0 [] mm := by
  refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
theorem onceMore3_step {c1 c2 c3 w dw mm : Nat} {ws : List (Nat × Nat)}
    (hinv : OnceMore3Inv c1 c2 c3 ws mm)
    (hdw : ∀ k, dw.testBit k = true → mm.testBit k = true)
    (hfresh : ∀ q ∈ ws, q.1 ≠ w) :
    OnceMore3Inv (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) ((w, dw) :: ws) mm := by
  obtain ⟨h32, h21, h1m, h1, h2, h3⟩ := hinv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hk ⊢
    rcases hk with h3k | ⟨h2k, hdwk⟩
    · exact Or.inl (h32 k h3k)
    · exact Or.inr ⟨h21 k h2k, hdwk⟩
  · intro k hk
    simp only [nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hk ⊢
    rcases hk with h2k | ⟨h1k, _⟩
    · exact Or.inl (h21 k h2k)
    · exact Or.inl h1k
  · intro k hk
    simp only [nlor_eq, Nat.testBit_or, Bool.or_eq_true] at hk
    exact hk.elim (h1m k) (hdw k)
  · intro k
    simp only [nlor_eq, Nat.testBit_or, Bool.or_eq_true, h1 k, List.mem_cons, exists_eq_or_imp]
    exact or_comm
  · intro k
    simp only [nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (h2k | ⟨h1k, hdwk⟩)
      · obtain ⟨p, hp, q, hq, hne, hpk, hqk⟩ := (h2 k).mp h2k
        exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, hne, hpk, hqk⟩
      · obtain ⟨p, hp, hpk⟩ := (h1 k).mp h1k
        exact ⟨(w, dw), List.mem_cons_self, p, List.mem_cons_of_mem _ hp, Ne.symm (hfresh p hp), hdwk, hpk⟩
    · rintro ⟨p, hp, q, hq, hne, hpk, hqk⟩
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd rfl hne
      · exact Or.inr ⟨(h1 k).mpr ⟨q, hq, hqk⟩, hpk⟩
      · exact Or.inr ⟨(h1 k).mpr ⟨p, hp, hpk⟩, hqk⟩
      · exact Or.inl ((h2 k).mpr ⟨p, hp, q, hq, hne, hpk, hqk⟩)
  · intro k
    simp only [nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · rintro (h3k | ⟨h2k, hdwk⟩)
      · obtain ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩ := (h3 k).mp h3k
        exact ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, u, List.mem_cons_of_mem _ hu, h12, h13, h23, hpk, hqk, huk⟩
      · obtain ⟨p, hp, q, hq, hne, hpk, hqk⟩ := (h2 k).mp h2k
        exact ⟨(w, dw), List.mem_cons_self, p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq,
          Ne.symm (hfresh p hp), Ne.symm (hfresh q hq), hne, hdwk, hpk, hqk⟩
    · rintro ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq <;> rcases List.mem_cons.mp hu with rfl | hu
      · exact absurd rfl h12
      · exact absurd rfl h12
      · exact absurd rfl h13
      · exact Or.inr ⟨(h2 k).mpr ⟨q, hq, u, hu, h23, hqk, huk⟩, hpk⟩
      · exact absurd rfl h23
      · exact Or.inr ⟨(h2 k).mpr ⟨p, hp, u, hu, h13, hpk, huk⟩, hqk⟩
      · exact Or.inr ⟨(h2 k).mpr ⟨p, hp, q, hq, h12, hpk, hqk⟩, huk⟩
      · exact Or.inl ((h3 k).mpr ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩)
theorem onceMore3All_go {ctx : Ctx} (c1 c2 c3 : Nat) (acc : List (Nat × Nat))
    (hacc : OnceMore3Inv c1 c2 c3 acc ctx.mm) :
    ∀ ws : List (Nat × Nat),
      (∀ p ∈ ws, p.2 = Nat.land (diffPairs p.1) ctx.mm) →
      (ws.map Prod.fst).Nodup →
      (∀ p ∈ ws, ∀ q ∈ acc, q.1 ≠ p.1) →
      let res := onceMore3All c1 c2 c3 ws
      OnceMore3Inv res.1 res.2.1 res.2.2 (ws ++ acc) ctx.mm
  | [], _, _, _ => by simpa [onceMore3All] using hacc
  | (w, dw) :: ws, hdw, hnd, hdisj => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hdw_sub : ∀ k, dw.testBit k = true → ctx.mm.testBit k = true := by
      intro k hk
      have heq : dw = Nat.land (diffPairs w) ctx.mm := hdw (w, dw) List.mem_cons_self
      rw [heq, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk
      exact hk.2
    have hstep := onceMore3_step hacc hdw_sub (fun q hq => hdisj (w, dw) List.mem_cons_self q hq)
    have hdisj' : ∀ p ∈ ws, ∀ q ∈ ((w, dw) :: acc), q.1 ≠ p.1 := by
      intro p hp q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · intro heq; exact hnd.1 (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
      · exact hdisj p (List.mem_cons_of_mem _ hp) q hq
    have ih := onceMore3All_go (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw))
      ((w, dw) :: acc) hstep ws (fun p hp => hdw p (List.mem_cons_of_mem _ hp)) hnd.2 hdisj'
    dsimp only at ih ⊢
    unfold onceMore3All; dsimp only
    obtain ⟨h32, h21, h1m, h1, h2, h3⟩ := ih
    have hmem (q : Nat × Nat) : q ∈ ws ++ (w, dw) :: acc ↔ q ∈ (w, dw) :: ws ++ acc := by
      simp only [List.mem_append, List.mem_cons]; tauto
    refine ⟨h32, h21, h1m, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rw [h1 k]; exact ⟨fun ⟨p, hp, h⟩ => ⟨p, (hmem p).mp hp, h⟩, fun ⟨p, hp, h⟩ => ⟨p, (hmem p).mpr hp, h⟩⟩
    · rw [h2 k]
      exact ⟨fun ⟨p, hp, q, hq, hne, hpk, hqk⟩ => ⟨p, (hmem p).mp hp, q, (hmem q).mp hq, hne, hpk, hqk⟩,
             fun ⟨p, hp, q, hq, hne, hpk, hqk⟩ => ⟨p, (hmem p).mpr hp, q, (hmem q).mpr hq, hne, hpk, hqk⟩⟩
    · rw [h3 k]
      exact ⟨fun ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩ =>
               ⟨p, (hmem p).mp hp, q, (hmem q).mp hq, u, (hmem u).mp hu, h12, h13, h23, hpk, hqk, huk⟩,
             fun ⟨p, hp, q, hq, u, hu, h12, h13, h23, hpk, hqk, huk⟩ =>
               ⟨p, (hmem p).mpr hp, q, (hmem q).mpr hq, u, (hmem u).mpr hu, h12, h13, h23, hpk, hqk, huk⟩⟩
theorem onceMore3All_spec {ctx : Ctx} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) :
    let res := onceMore3All 0 0 0 ws
    OnceMore3Inv res.1 res.2.1 res.2.2 ws ctx.mm := by
  simpa using onceMore3All_go 0 0 0 [] (onceMore3_nil ctx.mm) ws (fun p hp => (hinv.1 p hp).2) hinv.2 (by simp)
theorem r1_excluded {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {o m : Nat} (hom : OnceMoreInv o m ws ctx.mm)
    (hfail : Nat.beq (Nat.land o ctx.want) ctx.want = false) :
    ∀ k, Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  intro k plan
  have hne : Nat.land o ctx.want ≠ ctx.want := nbeq_false.mp hfail
  have hwant_lt : ctx.want < 2 ^ 4096 := by
    rw [hs.want_eq, hs.needA_eq, hs.needB_eq]
    exact lor_lt_pow (land_lt_pow (diffPairs_lt hs.hg)) (land_lt_pow (diffPairs_lt hs.hh))
  have hex : ∃ b, b < 4096 ∧ ctx.want.testBit b = true ∧ o.testBit b = false := by
    by_contra hall; push_neg at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro b
    rw [nland_eq, Nat.testBit_and]
    cases hw : ctx.want.testBit b with
    | false => simp
    | true =>
      have hblt : b < 4096 := by
        by_contra hge
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hwant_lt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))] at hw
        exact Bool.noConfusion hw
      have := hall b hblt hw
      cases ho : o.testBit b <;> simp_all
  obtain ⟨b, hb, hwb, hob⟩ := hex
  have hr : b / 64 < 64 := by omega
  have hc : b % 64 < 64 := Nat.mod_lt b (by decide)
  have hrc : b = 64 * (b / 64) + b % 64 := by omega
  have hhit : ∃ w ∈ ({toW r.g, toW r.h} : Finset Word), validChange w ⟨b / 64, hr⟩ ⟨b % 64, hc⟩ := by
    rw [hs.want_eq, hs.needA_eq, hs.needB_eq, hrc, nlor_eq, nland_eq, nland_eq,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, diffPairs_testBit hs.hg hr hc, diffPairs_testBit hs.hh hr hc,
      Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hwb
    rcases hwb with ⟨hgdiff, _⟩ | ⟨hhdiff, _⟩
    · refine ⟨toW r.g, by simp, ?_⟩
      simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc]
      exact bne_iff_ne.mp hgdiff
    · refine ⟨toW r.h, by simp, ?_⟩
      simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc]
      exact bne_iff_ne.mp hhdiff
  obtain ⟨w, hw, hchg⟩ := backwardRise plan hhit
  obtain ⟨p, hp, rfl⟩ := (mem_toWSet_iff hinv).mp hw
  have hmb : ctx.mm.testBit b = true := by
    rw [hs.want_eq, hs.needA_eq, hs.needB_eq, nlor_eq, nland_eq, nland_eq,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hwb
    exact hwb.elim And.right And.right
  have hp2 : p.2.testBit b = true := by
    rw [(hinv.1 p hp).2, hrc, nland_eq, Nat.testBit_and, diffPairs_testBit (hinv.1 p hp).1 hr hc,
      ← hrc, hmb, Bool.and_true]
    simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc] at hchg
    exact bne_iff_ne.mpr hchg
  have ho1 := (hom.2.2.1 b).mpr ⟨p, hp, hp2⟩
  rw [hob] at ho1; exact Bool.noConfusion ho1
theorem single_uniqueAt {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {o m : Nat} (hom : OnceMoreInv o m ws ctx.mm)
    {p : Nat × Nat} (hp : p ∈ ws)
    (hA : Nat.beq (Nat.land (Nat.land (Nat.sub o m) ctx.needA) p.2) 0 = false)
    (hB : Nat.beq (Nat.land (Nat.land (Nat.sub o m) ctx.needB) p.2) 0 = false) :
    uniqueAt (toWSet ws) (toW p.1) (toW r.g) ∧ uniqueAt (toWSet ws) (toW p.1) (toW r.h) := by
  have hsub : ∀ k, m.testBit k = true → o.testBit k = true := hom.1
  have mk (tgt need : Nat) (htgt : tgt < 2 ^ 64) (hneed : need = Nat.land (diffPairs tgt) ctx.mm)
      (hnz : Nat.beq (Nat.land (Nat.land (Nat.sub o m) need) p.2) 0 = false) :
      uniqueAt (toWSet ws) (toW p.1) (toW tgt) := by
    have hne : Nat.land (Nat.land (Nat.sub o m) need) p.2 ≠ 0 := nbeq_false.mp hnz
    have hlt : Nat.land (Nat.land (Nat.sub o m) need) p.2 < 2 ^ 4096 := by
      have hp2lt : p.2 < 2 ^ 4096 := by rw [(hinv.1 p hp).2]; exact land_lt_pow (diffPairs_lt (hinv.1 p hp).1)
      have hle : Nat.land (Nat.land (Nat.sub o m) need) p.2 ≤ p.2 := by simpa [nland_eq] using Nat.and_le_right
      omega
    obtain ⟨b, hb, hbit⟩ := exists_bit_of_ne_zero hlt hne
    have hr : b / 64 < 64 := by omega
    have hc : b % 64 < 64 := Nat.mod_lt b (by decide)
    have hrc : b = 64 * (b / 64) + b % 64 := by omega
    rw [nland_eq, nland_eq, Nat.testBit_and, Nat.testBit_and, testBit_sub_of_sub hsub,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hbit
    obtain ⟨⟨⟨hob, hmb⟩, hnb⟩, hp2b⟩ := hbit
    obtain ⟨q, hq, hqb, huniq⟩ := (hom.2.2.2 b).mp ⟨hob, hmb⟩
    have hqp : p.1 = q.1 := huniq p hp hp2b
    rw [hneed, hrc, nland_eq, Nat.testBit_and, diffPairs_testBit htgt hr hc, Bool.and_eq_true] at hnb
    refine ⟨⟨b / 64, hr⟩, ⟨b % 64, hc⟩, ?_, ?_⟩
    · simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc]
      exact bne_iff_ne.mp hnb.1
    · intro z hz hchg
      obtain ⟨s, hs_mem, rfl⟩ := (mem_toWSet_iff hinv).mp hz
      have hs2 : s.2.testBit b = true := by
        rw [(hinv.1 s hs_mem).2, hrc, nland_eq, Nat.testBit_and,
          diffPairs_testBit (hinv.1 s hs_mem).1 hr hc, hnb.2, Bool.and_true]
        simp only [validChange, changeAt, toW_getLsbD hr, toW_getLsbD hc] at hchg
        exact bne_iff_ne.mpr hchg
      have hsq : s.1 = q.1 := huniq s hs_mem hs2
      rw [hsq, ← hqp]
  exact ⟨mk r.g ctx.needA hs.hg hs.needA_eq hA, mk r.h ctx.needB hs.hh hs.needB_eq hB⟩
theorem anySingle_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {o m : Nat} (hom : OnceMoreInv o m ws ctx.mm) :
    ∀ sub : List (Nat × Nat), (∀ p ∈ sub, p ∈ ws) →
      anySingle (Nat.land (Nat.sub o m) ctx.needA) (Nat.land (Nat.sub o m) ctx.needB) sub = true →
      ∃ p ∈ ws, uniqueAt (toWSet ws) (toW p.1) (toW r.g) ∧ uniqueAt (toWSet ws) (toW p.1) (toW r.h)
  | [], _, h => by simp [anySingle] at h
  | (w, dw) :: rest, hsub, h => by
    unfold anySingle at h
    cases hA : Nat.beq (Nat.land (Nat.land (Nat.sub o m) ctx.needA) dw) 0 with
    | true =>
      simp only [hA] at h
      exact anySingle_sound hs hinv hom rest (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) h
    | false =>
      simp only [hA] at h
      cases hB : Nat.beq (Nat.land (Nat.land (Nat.sub o m) ctx.needB) dw) 0 with
      | true =>
        simp only [hB] at h
        exact anySingle_sound hs hinv hom rest (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) h
      | false =>
        have hmem := hsub (w, dw) List.mem_cons_self
        exact ⟨(w, dw), hmem, single_uniqueAt hs hinv hom hmem hA hB⟩
def eqPairVal (baseEq u1 u2 dx dy : Nat) : Nat :=
  Nat.lor (Nat.lor baseEq (Nat.land u1 dx)) (Nat.land (Nat.lor u1 (Nat.land u2 dx)) dy)
theorem eqPairVal_symm (baseEq u1 u2 dx dy : Nat) :
    eqPairVal baseEq u1 u2 dx dy = eqPairVal baseEq u1 u2 dy dx := by
  apply Nat.eq_of_testBit_eq; intro k
  simp only [eqPairVal, nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and]
  cases baseEq.testBit k <;> cases u1.testBit k <;> cases u2.testBit k <;> cases dx.testBit k <;> cases dy.testBit k <;> rfl
theorem nodup_fst_eq {ws : List (Nat × Nat)} (hnd : (ws.map Prod.fst).Nodup)
    {p q : Nat × Nat} (hp : p ∈ ws) (hq : q ∈ ws) (heq : p.1 = q.1) : p = q := by
  induction ws with
  | nil => cases hp
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hpr
    · rcases List.mem_cons.mp hq with rfl | hqr
      · rfl
      · exact absurd (List.mem_map.mpr ⟨q, hqr, heq.symm⟩) hnd.1
    · rcases List.mem_cons.mp hq with rfl | hqr
      · exact absurd (List.mem_map.mpr ⟨p, hpr, heq⟩) hnd.1
      · exact ih hnd.2 hpr hqr
theorem eqPairVal_bit {c1 c2 c3 : Nat} {ws : List (Nat × Nat)} {mm : Nat}
    (hnd : (ws.map Prod.fst).Nodup) (h3 : OnceMore3Inv c1 c2 c3 ws mm)
    {px py : Nat × Nat} (hpx : px ∈ ws) (hpy : py ∈ ws) (hne : px.1 ≠ py.1) (k : Nat) :
    (eqPairVal (Nat.sub mm c1) (Nat.sub c1 c2) (Nat.sub c2 c3) px.2 py.2).testBit k = true ↔
      mm.testBit k = true ∧ ∀ u ∈ ws, u.1 ≠ px.1 → u.1 ≠ py.1 → u.2.testBit k = false := by
  obtain ⟨h32, h21, h1m, h1, h2, h3c⟩ := h3
  simp only [eqPairVal, nlor_eq, nland_eq, Nat.testBit_or, Nat.testBit_and,
    testBit_sub_of_sub h1m, testBit_sub_of_sub h21, testBit_sub_of_sub h32,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ((⟨hmk, hc1⟩ | ⟨⟨hc1, hc2⟩, hdx⟩) | ⟨⟨hc1, hc2⟩ | ⟨⟨hc2, hc3⟩, hdx⟩, hdy⟩)
    · refine ⟨hmk, fun u hu _ _ => ?_⟩
      cases huk : u.2.testBit k with
      | false => rfl
      | true => have := (h1 k).mpr ⟨u, hu, huk⟩; rw [hc1] at this; exact Bool.noConfusion this
    · refine ⟨h1m k hc1, fun u hu hux _ => ?_⟩
      cases huk : u.2.testBit k with
      | false => rfl
      | true => have := (h2 k).mpr ⟨px, hpx, u, hu, Ne.symm hux, hdx, huk⟩; rw [hc2] at this; exact Bool.noConfusion this
    · refine ⟨h1m k hc1, fun u hu _ huy => ?_⟩
      cases huk : u.2.testBit k with
      | false => rfl
      | true => have := (h2 k).mpr ⟨py, hpy, u, hu, Ne.symm huy, hdy, huk⟩; rw [hc2] at this; exact Bool.noConfusion this
    · refine ⟨h1m k (h21 k hc2), fun u hu hux huy => ?_⟩
      cases huk : u.2.testBit k with
      | false => rfl
      | true =>
        have := (h3c k).mpr ⟨px, hpx, py, hpy, u, hu, hne, Ne.symm hux, Ne.symm huy, hdx, hdy, huk⟩
        rw [hc3] at this; exact Bool.noConfusion this
  · rintro ⟨hmk, hzero⟩
    cases hc1 : c1.testBit k with
    | false => exact Or.inl (Or.inl ⟨hmk, rfl⟩)
    | true =>
      cases hc2 : c2.testBit k with
      | false =>
        obtain ⟨p, hp, hpk⟩ := (h1 k).mp hc1
        by_cases hpx1 : p.1 = px.1
        · have heq := nodup_fst_eq hnd hp hpx hpx1; subst heq
          exact Or.inl (Or.inr ⟨⟨rfl, rfl⟩, hpk⟩)
        · by_cases hpy1 : p.1 = py.1
          · have heq := nodup_fst_eq hnd hp hpy hpy1; subst heq
            exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hpk⟩
          · rw [hzero p hp hpx1 hpy1] at hpk; exact Bool.noConfusion hpk
      | true =>
        obtain ⟨p, hp, q, hq, hpq, hpk, hqk⟩ := (h2 k).mp hc2
        have hpx_or_py (u : Nat × Nat) (hu : u ∈ ws) (huk : u.2.testBit k = true) : u = px ∨ u = py := by
          by_cases h1x : u.1 = px.1
          · exact Or.inl (nodup_fst_eq hnd hu hpx h1x)
          · by_cases h1y : u.1 = py.1
            · exact Or.inr (nodup_fst_eq hnd hu hpy h1y)
            · rw [hzero u hu h1x h1y] at huk; exact Bool.noConfusion huk
        have hdx : px.2.testBit k = true := by
          rcases hpx_or_py p hp hpk with rfl | rfl
          · exact hpk
          · rcases hpx_or_py q hq hqk with rfl | rfl
            · exact hqk
            · exact absurd rfl hpq
        have hdy : py.2.testBit k = true := by
          rcases hpx_or_py p hp hpk with rfl | rfl
          · rcases hpx_or_py q hq hqk with rfl | rfl
            · exact absurd rfl hpq
            · exact hqk
          · exact hpk
        have hc3 : c3.testBit k = false := by
          cases hc3' : c3.testBit k with
          | false => rfl
          | true =>
            obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hak, hbk, hck⟩ := (h3c k).mp hc3'
            rcases hpx_or_py a ha hak with rfl | rfl <;>
            rcases hpx_or_py b hb hbk with rfl | rfl <;>
            rcases hpx_or_py c hc hck with rfl | rfl <;>
            first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
        exact Or.inr ⟨Or.inr ⟨⟨rfl, hc3⟩, hdx⟩, hdy⟩
theorem lt_pow_of_testBit_sub {a m n : Nat} (hm : m < 2 ^ n) (hsub : ∀ k, a.testBit k = true → m.testBit k = true) :
    a < 2 ^ n := by
  have heq : Nat.land a m = a := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [nland_eq, Nat.testBit_and]
    cases ha : a.testBit k with
    | false => simp
    | true => rw [hsub k ha]; simp
  have hle : a ≤ m := by rw [← heq]; simpa [nland_eq] using Nat.and_le_right
  omega
theorem eqPair_tripleAt {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws)
    {c1 c2 c3 : Nat} (h3 : OnceMore3Inv c1 c2 c3 ws ctx.mm)
    {px py : Nat × Nat} (hpx : px ∈ ws) (hpy : py ∈ ws) (hne : px.1 ≠ py.1)
    (hok : matrixTriple ctx (eqPairVal (Nat.sub ctx.mm c1) (Nat.sub c1 c2) (Nat.sub c2 c3) px.2 py.2) = true) :
    tripleAt {toW r.g, toW r.h} (toWSet ws) (toW px.1) (toW py.1) := by
  let eq := eqPairVal (Nat.sub ctx.mm c1) (Nat.sub c1 c2) (Nat.sub c2 c3) px.2 py.2
  have hmm_lt : ctx.mm < 2 ^ 4096 := hs.mm_eq ▸ mm_lt hs.hm
  have heq_lt : eq < 2 ^ 4096 := lt_pow_of_testBit_sub hmm_lt (fun k hk => ((eqPairVal_bit hinv.2 h3 hpx hpy hne k).mp hk).1)
  obtain ⟨row, i, j, l, hi, hj, hl, hij, hjl, hil⟩ := matrixTriple_witness hs heq_lt hok
  have hconst (u : Fin 64) (hu : eq.testBit (64 * row.val + u.val) = true) :
      ∀ p ∈ ws, p.1 ≠ px.1 → p.1 ≠ py.1 → p.1.testBit row.val = p.1.testBit u.val := by
    obtain ⟨hmk, hzero⟩ := (eqPairVal_bit hinv.2 h3 hpx hpy hne (64 * row.val + u.val)).mp hu
    intro p hp hpx' hpy'
    have hfalse := hzero p hp hpx' hpy'
    rw [(hinv.1 p hp).2, nland_eq, Nat.testBit_and, diffPairs_testBit (hinv.1 p hp).1 row.isLt u.isLt,
      hmk, Bool.and_true] at hfalse
    simpa using hfalse
  have mkRoute (u v : Fin 64)
      (hu : eq.testBit (64 * row.val + u.val) = true)
      (hv : eq.testBit (64 * row.val + v.val) = true)
      (hdiff : r.g.testBit u.val ≠ r.g.testBit v.val ∨ r.h.testBit u.val ≠ r.h.testBit v.val) :
      routed {toW r.g, toW r.h} (toWSet ws) (toW px.1) (toW py.1) u v := by
    constructor
    · rcases hdiff with hdg | hdh
      · refine ⟨toW r.g, by simp, ?_⟩
        simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt]; exact hdg
      · refine ⟨toW r.h, by simp, ?_⟩
        simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt]; exact hdh
    · intro z hz hchg
      obtain ⟨p, hp, rfl⟩ := (mem_toWSet_iff hinv).mp hz
      by_cases hpx' : p.1 = px.1
      · left; rw [hpx']
      · by_cases hpy' : p.1 = py.1
        · right; rw [hpy']
        · exfalso
          simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt] at hchg
          exact hchg ((hconst u hu p hp hpx' hpy').symm.trans (hconst v hv p hp hpx' hpy'))
  exact ⟨i, j, l, mkRoute i j hi hj hij, mkRoute j l hj hl hjl, mkRoute i l hi hl hil⟩
theorem collectSings_spec {uA uB : Nat} :
    ∀ (ws acc : List (Nat × Nat)) (cnt : Nat),
      (∀ p ∈ acc, Nat.beq (Nat.land uA p.2) 0 = false ∧ Nat.beq (Nat.land uB p.2) 0 = false) →
      acc.length = cnt →
      let res := collectSings uA uB ws acc cnt
      res.1.length = res.2 ∧
      (∀ p ∈ res.1, p ∈ ws ∨ p ∈ acc) ∧
      (∀ p ∈ res.1, Nat.beq (Nat.land uA p.2) 0 = false ∧ Nat.beq (Nat.land uB p.2) 0 = false) ∧
      (((ws ++ acc).map Prod.fst).Nodup → (res.1.map Prod.fst).Nodup)
  | [], acc, cnt, hok, hlen => by
    unfold collectSings
    exact ⟨hlen, fun _ h => Or.inr h, hok, fun h => by simpa using h⟩
  | p :: ws, acc, cnt, hok, hlen => by
    unfold collectSings; dsimp only
    cases hA : Nat.beq (Nat.land uA p.2) 0 with
    | true =>
      obtain ⟨h1, h2, h3, h4⟩ := collectSings_spec ws acc cnt hok hlen
      refine ⟨h1, fun q hq => (h2 q hq).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr, h3, fun hnd => h4 ?_⟩
      simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd; exact hnd.2
    | false =>
      cases hB : Nat.beq (Nat.land uB p.2) 0 with
      | true =>
        obtain ⟨h1, h2, h3, h4⟩ := collectSings_spec ws acc cnt hok hlen
        refine ⟨h1, fun q hq => (h2 q hq).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr, h3, fun hnd => h4 ?_⟩
        simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd; exact hnd.2
      | false =>
        have hok' : ∀ q ∈ p :: acc, Nat.beq (Nat.land uA q.2) 0 = false ∧ Nat.beq (Nat.land uB q.2) 0 = false := by
          intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact ⟨hA, hB⟩; exact hok q hq
        obtain ⟨h1, h2, h3, h4⟩ := collectSings_spec ws (p :: acc) (Nat.add cnt 1) hok' (by simp [hlen])
        refine ⟨h1, fun q hq => ?_, h3, fun hnd => h4 ?_⟩
        · rcases h2 q hq with hq | hq
          · exact Or.inl (List.mem_cons_of_mem _ hq)
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact Or.inl List.mem_cons_self
            · exact Or.inr hq
        · have hp : ((ws ++ p :: acc).map Prod.fst).Perm ((p :: ws ++ acc).map Prod.fst) := by
            simp only [List.map_append, List.map_cons]; exact List.perm_middle
          exact hp.nodup_iff.mpr hnd
theorem anyPairWithC_sound {ctx : Ctx} {eqX maskX : Nat} :
    ∀ ys : List (Nat × Nat), anyPairWithC ctx eqX maskX ys = true →
      ∃ py ∈ ys, matrixTriple ctx (Nat.lor eqX (Nat.land maskX py.2)) = true
  | [], h => by simp [anyPairWithC] at h
  | (y, dy) :: ys, h => by
    unfold anyPairWithC at h
    cases hm : matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | true => exact ⟨(y, dy), List.mem_cons_self, hm⟩
    | false =>
      simp only [hm] at h
      obtain ⟨q, hq, hok⟩ := anyPairWithC_sound ys h
      exact ⟨q, List.mem_cons_of_mem _ hq, hok⟩
theorem anyPairEdgeC_sound {ctx : Ctx} {baseEq u1 u2 : Nat} :
    ∀ cands : List (Nat × Nat), (cands.map Prod.fst).Nodup →
      anyPairEdgeC ctx baseEq u1 u2 cands = true →
      ∃ px ∈ cands, ∃ py ∈ cands, px.1 ≠ py.1 ∧ matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true
  | [], _, h => by simp [anyPairEdgeC] at h
  | (x, dx) :: rest, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold anyPairEdgeC at h; dsimp only at h
    cases hm : anyPairWithC ctx (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) rest with
    | true =>
      obtain ⟨py, hy, hok⟩ := anyPairWithC_sound rest hm
      have hne : x ≠ py.1 := fun eq => hnd.1 (List.mem_map.mpr ⟨py, hy, eq.symm⟩)
      exact ⟨(x, dx), List.mem_cons_self, py, List.mem_cons_of_mem _ hy, hne, hok⟩
    | false =>
      rw [hm] at h; dsimp only at h
      obtain ⟨a, ha, b, hb, hne, hok⟩ := anyPairEdgeC_sound rest hnd.2 h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hne, hok⟩
theorem sp2ThirdC_sound {ctx : Ctx} {eqX maskX eqY maskY : Nat} :
    ∀ zs : List (Nat × Nat), sp2ThirdC ctx eqX maskX eqY maskY zs = true →
      ∃ pz ∈ zs, matrixTriple ctx (Nat.lor eqX (Nat.land maskX pz.2)) = true ∧
        matrixTriple ctx (Nat.lor eqY (Nat.land maskY pz.2)) = true
  | [], h => by simp [sp2ThirdC] at h
  | (z, dz) :: zs, h => by
    unfold sp2ThirdC at h
    cases hxz : matrixTriple ctx (Nat.lor eqX (Nat.land maskX dz)) with
    | false =>
      rw [hxz] at h; dsimp only at h
      obtain ⟨q, hq, h1, h2⟩ := sp2ThirdC_sound zs h
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
    | true =>
      rw [hxz] at h; dsimp only at h
      cases hyz : matrixTriple ctx (Nat.lor eqY (Nat.land maskY dz)) with
      | true => exact ⟨(z, dz), List.mem_cons_self, hxz, hyz⟩
      | false =>
        rw [hyz] at h; dsimp only at h
        obtain ⟨q, hq, h1, h2⟩ := sp2ThirdC_sound zs h
        exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
theorem sp2SecondC_sound {ctx : Ctx} {baseEq u1 u2 dx : Nat} :
    ∀ ys : List (Nat × Nat), (ys.map Prod.fst).Nodup →
      sp2SecondC ctx baseEq u1 u2 (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) ys = true →
      ∃ py ∈ ys, ∃ pz ∈ ys, py.1 ≠ pz.1 ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 dx py.2) = true ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 dx pz.2) = true ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 py.2 pz.2) = true
  | [], _, h => by simp [sp2SecondC] at h
  | (y, dy) :: ys, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold sp2SecondC at h; dsimp only at h
    cases hxy : matrixTriple ctx (Nat.lor (Nat.lor baseEq (Nat.land u1 dx)) (Nat.land (Nat.lor u1 (Nat.land u2 dx)) dy)) with
    | false =>
      rw [hxy] at h; dsimp only at h
      obtain ⟨b, hb, c, hc, hbc, h1, h2, h3⟩ := sp2SecondC_sound ys hnd.2 h
      exact ⟨b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, hbc, h1, h2, h3⟩
    | true =>
      rw [hxy] at h; dsimp only at h
      cases h3rd : sp2ThirdC ctx (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx))
          (Nat.lor baseEq (Nat.land u1 dy)) (Nat.lor u1 (Nat.land u2 dy)) ys with
      | true =>
        obtain ⟨pz, hzs, hxz, hyz⟩ := sp2ThirdC_sound ys h3rd
        have hne : y ≠ pz.1 := fun eq => hnd.1 (List.mem_map.mpr ⟨pz, hzs, eq.symm⟩)
        exact ⟨(y, dy), List.mem_cons_self, pz, List.mem_cons_of_mem _ hzs, hne, hxy, hxz, hyz⟩
      | false =>
        rw [h3rd] at h; dsimp only at h
        obtain ⟨b, hb, c, hc, hbc, h1, h2, h3⟩ := sp2SecondC_sound ys hnd.2 h
        exact ⟨b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, hbc, h1, h2, h3⟩
theorem sp2FirstC_sound {ctx : Ctx} {baseEq u1 u2 : Nat} :
    ∀ cands : List (Nat × Nat), (cands.map Prod.fst).Nodup →
      sp2FirstC ctx baseEq u1 u2 cands = true →
      ∃ px ∈ cands, ∃ py ∈ cands, ∃ pz ∈ cands,
        px.1 ≠ py.1 ∧ px.1 ≠ pz.1 ∧ py.1 ≠ pz.1 ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 pz.2) = true ∧
        matrixTriple ctx (eqPairVal baseEq u1 u2 py.2 pz.2) = true
  | [], _, h => by simp [sp2FirstC] at h
  | (x, dx) :: rest, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold sp2FirstC at h; dsimp only at h
    cases hsec : sp2SecondC ctx baseEq u1 u2 (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) rest with
    | true =>
      obtain ⟨py, hpy, pz, hpz, hyz, hxy, hxz, hyz_mt⟩ := sp2SecondC_sound rest hnd.2 hsec
      have hxy_ne : x ≠ py.1 := fun eq => hnd.1 (List.mem_map.mpr ⟨py, hpy, eq.symm⟩)
      have hxz_ne : x ≠ pz.1 := fun eq => hnd.1 (List.mem_map.mpr ⟨pz, hpz, eq.symm⟩)
      exact ⟨(x, dx), List.mem_cons_self, py, List.mem_cons_of_mem _ hpy, pz, List.mem_cons_of_mem _ hpz,
        hxy_ne, hxz_ne, hyz, hxy, hxz, hyz_mt⟩
    | false =>
      rw [hsec] at h; dsimp only at h
      obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3, m1, m2, m3⟩ := sp2FirstC_sound rest hnd.2 h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, c, List.mem_cons_of_mem _ hc, h1, h2, h3, m1, m2, m3⟩
theorem allPairsWithC_sound {ctx : Ctx} {eqX maskX : Nat} :
    ∀ ys : List (Nat × Nat), allPairsWithC ctx eqX maskX ys = true →
      ∀ py ∈ ys, matrixTriple ctx (Nat.lor eqX (Nat.land maskX py.2)) = true
  | [], _, _, h => by cases h
  | (y, dy) :: ys, h, q, hq => by
    unfold allPairsWithC at h
    cases hm : matrixTriple ctx (Nat.lor eqX (Nat.land maskX dy)) with
    | false => rw [hm] at h; exact Bool.noConfusion h
    | true =>
      rw [hm] at h
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hm
      · exact allPairsWithC_sound ys h q hq
theorem isFullCliqueC_sound {ctx : Ctx} {baseEq u1 u2 : Nat} :
    ∀ cands : List (Nat × Nat), (cands.map Prod.fst).Nodup →
      isFullCliqueC ctx baseEq u1 u2 cands = true →
      ∀ px ∈ cands, ∀ py ∈ cands, px.1 ≠ py.1 → matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true
  | [], _, _, _, hx, _, _, _ => by cases hx
  | (x, dx) :: rest, hnd, h, a, ha, b, hb, hne => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold isFullCliqueC at h; dsimp only at h
    cases hm : allPairsWithC ctx (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) rest with
    | false => rw [hm] at h; exact Bool.noConfusion h
    | true =>
      rw [hm] at h; dsimp only at h
      rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hne
      · exact allPairsWithC_sound rest hm b hb
      · rw [eqPairVal_symm]; exact allPairsWithC_sound rest hm a ha
      · exact isFullCliqueC_sound rest hnd.2 h a ha b hb hne
theorem filterFFC_sound {ctx : Ctx} {baseEq u1 u2 dx : Nat} :
    ∀ (miss : Nat) (ys acc : List (Nat × Nat)) (acnt : Nat) (nbrs : List (Nat × Nat)) (ncnt : Nat),
      (∀ p ∈ acc, matrixTriple ctx (eqPairVal baseEq u1 u2 dx p.2) = true) →
      acc.length = acnt →
      filterFFC ctx (Nat.lor baseEq (Nat.land u1 dx)) (Nat.lor u1 (Nat.land u2 dx)) miss ys acc acnt = some (nbrs, ncnt) →
      nbrs.length = ncnt ∧
      (∀ p ∈ nbrs, p ∈ ys ∨ p ∈ acc) ∧
      (∀ p ∈ nbrs, matrixTriple ctx (eqPairVal baseEq u1 u2 dx p.2) = true) ∧
      (((ys ++ acc).map Prod.fst).Nodup → (nbrs.map Prod.fst).Nodup)
  | _, [], acc, acnt, nbrs, ncnt, hacc, halen, h => by
    simp only [filterFFC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨halen, fun _ hp => Or.inr hp, hacc, fun hnd => by simpa using hnd⟩
  | miss, p :: ys, acc, acnt, nbrs, ncnt, hacc, halen, h => by
    unfold filterFFC at h
    cases hm : matrixTriple ctx (Nat.lor (Nat.lor baseEq (Nat.land u1 dx)) (Nat.land (Nat.lor u1 (Nat.land u2 dx)) p.2)) with
    | true =>
      simp only [hm] at h
      have hacc' : ∀ q ∈ p :: acc, matrixTriple ctx (eqPairVal baseEq u1 u2 dx q.2) = true := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exact hm; exact hacc q hq
      obtain ⟨h1, h2, h3, h4⟩ := filterFFC_sound miss ys (p :: acc) (Nat.add acnt 1) nbrs ncnt hacc' (by simp [halen]) h
      refine ⟨h1, fun q hq => by rcases h2 q hq with hq | hq; exact Or.inl (List.mem_cons_of_mem _ hq); rcases List.mem_cons.mp hq with rfl | hq; exact Or.inl List.mem_cons_self; exact Or.inr hq, h3, fun hnd => h4 ?_⟩
      have hp : ((ys ++ p :: acc).map Prod.fst).Perm ((p :: ys ++ acc).map Prod.fst) := by
        simp only [List.map_append, List.map_cons]; exact List.perm_middle
      exact hp.nodup_iff.mpr hnd
    | false =>
      simp only [hm] at h
      cases miss with
      | zero => simp at h
      | succ m' =>
        obtain ⟨h1, h2, h3, h4⟩ := filterFFC_sound m' ys acc acnt nbrs ncnt hacc halen h
        refine ⟨h1, fun q hq => by rcases h2 q hq with hq | hq; exact Or.inl (List.mem_cons_of_mem _ hq); exact Or.inr hq, h3, fun hnd => h4 ?_⟩
        simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd; exact hnd.2
theorem cliqueLoopFFC_sound {ctx : Ctx} {baseEq u1 u2 k : Nat}
    {sub : Nat → List (Nat × Nat) → Bool}
    (hsub : ∀ cnt cands, cands.length = cnt → (cands.map Prod.fst).Nodup →
      sub cnt cands = true →
      ∃ F : List (Nat × Nat), F.length = k ∧ (F.map Prod.fst).Nodup ∧ (∀ p ∈ F, p ∈ cands) ∧
        ∀ px ∈ F, ∀ py ∈ F, px.1 ≠ py.1 → matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true) :
    ∀ (miss : Nat) (cands : List (Nat × Nat)),
      cands.length = k + 1 + miss →
      (cands.map Prod.fst).Nodup →
      cliqueLoopFFC ctx baseEq u1 u2 k sub miss cands = true →
      ∃ F : List (Nat × Nat), F.length = k + 1 ∧ (F.map Prod.fst).Nodup ∧ (∀ p ∈ F, p ∈ cands) ∧
        ∀ px ∈ F, ∀ py ∈ F, px.1 ≠ py.1 → matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true
  | _, [], _, _, h => by simp [cliqueLoopFFC] at h
  | miss, p :: rest, hlen, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold cliqueLoopFFC at h
    cases miss with
    | zero =>
      have hfull := isFullCliqueC_sound (p :: rest) (by simp [hnd.1, hnd.2]) h
      exact ⟨p :: rest, by simpa using hlen, by simp [hnd.1, hnd.2], fun _ hq => hq, hfull⟩
    | succ m' =>
      dsimp only at h
      cases hf : filterFFC ctx (Nat.lor baseEq (Nat.land u1 p.2)) (Nat.lor u1 (Nat.land u2 p.2)) (m' + 1) rest [] 0 with
      | none =>
        rw [hf] at h; dsimp only at h
        obtain ⟨F, hFl, hFnd, hFm, hFtri⟩ :=
          cliqueLoopFFC_sound hsub m' rest (by simp at hlen; omega) hnd.2 h
        exact ⟨F, hFl, hFnd, fun q hq => List.mem_cons_of_mem _ (hFm q hq), hFtri⟩
      | some res =>
        obtain ⟨nbrs, ncnt⟩ := res
        rw [hf] at h; dsimp only at h
        cases hs1 : sub ncnt nbrs with
        | true =>
          obtain ⟨hnlen, hnmem, hntri, hnnd⟩ := filterFFC_sound (dx := p.2) (m' + 1) rest [] 0 nbrs ncnt (by simp) rfl hf
          have hnd_nbrs : (nbrs.map Prod.fst).Nodup := hnnd (by simpa using hnd.2)
          obtain ⟨F, hFl, hFnd, hFm, hFtri⟩ := hsub ncnt nbrs hnlen hnd_nbrs hs1
          have hxnot : p.1 ∉ F.map Prod.fst := by
            intro hxin
            obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hxin
            have hqr : q ∈ rest := (hnmem q (hFm q hq)).resolve_right (by simp)
            exact hnd.1 (List.mem_map.mpr ⟨q, hqr, hqx⟩)
          refine ⟨p :: F, by simp [hFl], by simp [hxnot, hFnd], ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((hnmem q (hFm q hq)).resolve_right (by simp))
          · intro a ha b hb hne
            rcases List.mem_cons.mp ha with rfl | ha'
            · rcases List.mem_cons.mp hb with rfl | hb'
              · exact absurd rfl hne
              · exact hntri b (hFm b hb')
            · rcases List.mem_cons.mp hb with rfl | hb'
              · rw [eqPairVal_symm]; exact hntri a (hFm a ha')
              · exact hFtri a ha' b hb' hne
        | false =>
          rw [hs1] at h; dsimp only at h
          obtain ⟨F, hFl, hFnd, hFm, hFtri⟩ :=
            cliqueLoopFFC_sound hsub m' rest (by simp at hlen; omega) hnd.2 h
          exact ⟨F, hFl, hFnd, fun q hq => List.mem_cons_of_mem _ (hFm q hq), hFtri⟩
theorem hasCliqueFFC_sound {ctx : Ctx} {baseEq u1 u2 : Nat} :
    ∀ (need cnt : Nat) (cands : List (Nat × Nat)),
      cands.length = cnt → (cands.map Prod.fst).Nodup →
      hasCliqueFFC ctx baseEq u1 u2 need cnt cands = true →
      ∃ F : List (Nat × Nat), F.length = need ∧ (F.map Prod.fst).Nodup ∧ (∀ p ∈ F, p ∈ cands) ∧
        ∀ px ∈ F, ∀ py ∈ F, px.1 ≠ py.1 → matrixTriple ctx (eqPairVal baseEq u1 u2 px.2 py.2) = true
  | 0, _, _, _, _, _ => ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
  | 1, cnt, cands, hlen, _, h => by
    unfold hasCliqueFFC at h
    cases cands with
    | nil => simp at hlen; subst hlen; simp at h
    | cons p rest =>
      exact ⟨[p], rfl, List.nodup_singleton _, fun q hq => by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self,
        fun a ha b hb hne => absurd (congrArg Prod.fst ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)) hne⟩
  | 2, _, cands, _, hnd, h => by
    unfold hasCliqueFFC at h
    obtain ⟨px, hx, py, hy, hne, hok⟩ := anyPairEdgeC_sound cands hnd h
    refine ⟨[px, py], rfl, by simp [hne], ?_, ?_⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl; exact hx; exact hy
    · intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hok
      · rw [eqPairVal_symm]; exact hok
      · exact absurd rfl hab
  | 3, _, cands, _, hnd, h => by
    unfold hasCliqueFFC at h
    obtain ⟨px, hx, py, hy, pz, hz, hxy, hxz, hyz, mxy, mxz, myz⟩ := sp2FirstC_sound cands hnd h
    refine ⟨[px, py, pz], rfl, by simp [hxy, hxz, hyz], ?_, ?_⟩
    · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl; exact hx; exact hy; exact hz
    · intro a ha b hb hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact mxy
      · exact mxz
      · rw [eqPairVal_symm]; exact mxy
      · exact absurd rfl hab
      · exact myz
      · rw [eqPairVal_symm]; exact mxz
      · rw [eqPairVal_symm]; exact myz
      · exact absurd rfl hab
  | k + 4, cnt, cands, hlen, hnd, h => by
    unfold hasCliqueFFC at h
    cases hle : Nat.ble (Nat.add (k + 3) 1) cnt with
    | false => simp [hle] at h
    | true =>
      simp only [hle] at h
      have hge : k + 4 ≤ cnt := Nat.le_of_ble_eq_true hle
      exact cliqueLoopFFC_sound
        (fun cnt' cands' hlen' hnd' h' => hasCliqueFFC_sound (k + 3) cnt' cands' hlen' hnd' h')
        (Nat.sub cnt (Nat.add (k + 3) 1)) cands (by change cands.length = k + 3 + 1 + (cnt - (k + 3 + 1)); omega) hnd h
theorem pruneDegC_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {c1 c2 c3 : Nat} (h3 : OnceMore3Inv c1 c2 c3 ws ctx.mm)
    {fuel : Nat} (hle_len : ws.length ≤ fuel + 2)
    (hpr : pruneDegC ctx fuel ws.length c1 c2 c3 ws = true) :
    ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  intro k hk plan
  have hom := h3.toOnceMore
  have hdiff : toW r.g ≠ toW r.h := fun eq => hne_gh (toW_inj hs.hg hs.hh eq)
  unfold pruneDegC at hpr
  dsimp only at hpr
  cases huA : Nat.beq (Nat.land (Nat.sub c1 c2) ctx.needA) 0 with
  | true => rw [huA] at hpr; exact Bool.noConfusion hpr
  | false =>
    rw [huA] at hpr; dsimp only at hpr
    cases huB : Nat.beq (Nat.land (Nat.sub c1 c2) ctx.needB) 0 with
    | true => rw [huB] at hpr; exact Bool.noConfusion hpr
    | false =>
      rw [huB] at hpr; dsimp only at hpr
      cases hsp0 : Nat.beq (Nat.sub (Nat.add fuel 2) ws.length) 0 with
      | true =>
        rw [hsp0] at hpr
        have hsp_eq : fuel + 2 = ws.length := by
          have h0 : fuel + 2 - ws.length = 0 := Nat.eq_of_beq_eq_true hsp0
          omega
        obtain ⟨p, hp, hug, huh⟩ := anySingle_sound hs hinv hom ws (fun _ h => h) hpr
        have hdeg := degree (F := {toW p.1}) hdiff plan (by
          intro x hx w hw
          have hxp := Finset.mem_singleton.mp hx; subst hxp
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hug
          · obtain rfl := Finset.mem_singleton.mp hw; exact huh) (by
          intro x hx y hy hne
          exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hne)
        rw [Finset.card_singleton, toWSet_card hinv] at hdeg
        omega
      | false =>
        rw [hsp0] at hpr; dsimp only at hpr
        have hcs := collectSings_spec (uA := Nat.land (Nat.sub c1 c2) ctx.needA)
          (uB := Nat.land (Nat.sub c1 c2) ctx.needB) ws [] 0 (by simp) rfl
        generalize hres : collectSings (Nat.land (Nat.sub c1 c2) ctx.needA) (Nat.land (Nat.sub c1 c2) ctx.needB) ws [] 0 = res at hpr hcs
        obtain ⟨sings, scnt⟩ := res
        dsimp only at hpr hcs
        obtain ⟨hslen, hsmem0, hsok, hsnd0⟩ := hcs
        have hsmem : ∀ p ∈ sings, p ∈ ws := fun p hp => (hsmem0 p hp).resolve_right (by simp)
        have hsnd : (sings.map Prod.fst).Nodup := hsnd0 (by simpa using hinv.2)
        cases hble : Nat.ble scnt (Nat.sub (Nat.add fuel 2) ws.length) with
        | true => rw [hble] at hpr; exact Bool.noConfusion hpr
        | false =>
          rw [hble] at hpr; dsimp only at hpr
          have hclq : ∃ F : List (Nat × Nat), F.length = (fuel + 2 - ws.length) + 1 ∧
              (F.map Prod.fst).Nodup ∧ (∀ p ∈ F, p ∈ sings) ∧
              ∀ px ∈ F, ∀ py ∈ F, px.1 ≠ py.1 →
                matrixTriple ctx (eqPairVal (Nat.sub ctx.mm c1) (Nat.sub c1 c2) (Nat.sub c2 c3) px.2 py.2) = true := by
            cases hsp1 : Nat.beq (Nat.sub (Nat.add fuel 2) ws.length) 1 with
            | true =>
              rw [hsp1] at hpr
              have h1 : fuel + 2 - ws.length = 1 := Nat.eq_of_beq_eq_true hsp1
              obtain ⟨px, hx, py, hy, hne, hmt⟩ := anyPairEdgeC_sound sings hsnd hpr
              refine ⟨[px, py], by simp [h1], by simp [hne], ?_, ?_⟩
              · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl; exact hx; exact hy
              · intro a ha b hb hab
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
                · exact absurd rfl hab
                · exact hmt
                · rw [eqPairVal_symm]; exact hmt
                · exact absurd rfl hab
            | false =>
              rw [hsp1] at hpr; dsimp only at hpr
              cases hsp2 : Nat.beq (Nat.sub (Nat.add fuel 2) ws.length) 2 with
              | true =>
                rw [hsp2] at hpr
                have h2 : fuel + 2 - ws.length = 2 := Nat.eq_of_beq_eq_true hsp2
                obtain ⟨px, hx, py, hy, pz, hz, hxy, hxz, hyz, mxy, mxz, myz⟩ := sp2FirstC_sound sings hsnd hpr
                refine ⟨[px, py, pz], by simp [h2], by simp [hxy, hxz, hyz], ?_, ?_⟩
                · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl | rfl; exact hx; exact hy; exact hz
                · intro a ha b hb hab
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
                  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
                  · exact absurd rfl hab
                  · exact mxy
                  · exact mxz
                  · rw [eqPairVal_symm]; exact mxy
                  · exact absurd rfl hab
                  · exact myz
                  · rw [eqPairVal_symm]; exact mxz
                  · rw [eqPairVal_symm]; exact myz
                  · exact absurd rfl hab
              | false =>
                rw [hsp2] at hpr
                exact hasCliqueFFC_sound (Nat.add (Nat.sub (Nat.add fuel 2) ws.length) 1) scnt sings hslen hsnd hpr
          obtain ⟨F, hFl, hFnd, hFm, hFtri⟩ := hclq
          have hFlt : ∀ a ∈ F.map Prod.fst, a < 2 ^ 64 := by
            intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            exact (hinv.1 p (hsmem p (hFm p hp))).1
          have hdeg := degree (F := (toWList (F.map Prod.fst)).toFinset) hdiff plan (by
            intro w hw g gmem
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            have hps := hFm p hp
            have hsing := single_uniqueAt hs hinv hom (hsmem p hps) (hsok p hps).1 (hsok p hps).2
            rcases Finset.mem_insert.mp gmem with rfl | gmem
            · exact hsing.1
            · obtain rfl := Finset.mem_singleton.mp gmem; exact hsing.2) (by
            intro u hu v hv huv
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
            obtain ⟨px, hpx, rfl⟩ := List.mem_map.mp ha
            obtain ⟨py, hpy, rfl⟩ := List.mem_map.mp hb
            have hab : px.1 ≠ py.1 := fun eq => huv (congrArg toW eq)
            exact eqPair_tripleAt hs hinv h3 (hsmem px (hFm px hpx)) (hsmem py (hFm py hpy)) hab (hFtri px hpx py hpy hab))
          rw [List.toFinset_card_of_nodup (toWList_nodup hFlt hFnd), toWSet_card hinv] at hdeg
          simp only [toWList, List.length_map, hFl] at hdeg
          omega
theorem BTree_set_preserves {α : Type} {P : α → Prop} {val : α} (hv : P val) :
    ∀ (t : BTree α) (idx j : Nat) (x : α),
      (∀ i y, t.get? i = some y → P y) → (t.set val idx).get? j = some x → P x
  | .empty, _, j, x, _, h => by
    unfold BTree.set BTree.get? at h
    cases hj : Nat.beq j 0 with
    | true => simp [hj] at h; exact h ▸ hv
    | false =>
      rw [hj] at h; dsimp only at h
      cases hbit : Nat.beq (Nat.land (Nat.sub j 1) 1) 0 <;> (rw [hbit] at h; dsimp only at h; cases h)
  | .node v l r, idx, j, x, ht, h => by
    have hv0 : P v := ht 0 v (by simp [BTree.get?])
    have hl : ∀ i y, l.get? i = some y → P y := by
      intro i y hy
      apply ht (2 * i + 1) y
      have hne : Nat.beq (2 * i + 1) 0 = false := nbeq_false.mpr (by omega)
      have hsub : Nat.sub (2 * i + 1) 1 = 2 * i := by change (2 * i + 1) - 1 = 2 * i; omega
      have hbit : Nat.beq (Nat.land (2 * i) 1) 0 = true := by
        rw [Nat.beq_eq]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [nland_eq, Nat.testBit_and, Nat.zero_testBit]
        cases k with
        | zero => simp [Nat.testBit_zero]
        | succ k =>
          have hpow : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h1k : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by omega)
          simp [h1k]
      have hshr : Nat.shiftRight (2 * i) 1 = i := by simp [Nat.shiftRight_eq_div_pow]
      unfold BTree.get?; rw [hne]; dsimp only; rw [hsub, hbit]; dsimp only; rw [hshr]; exact hy
    have hr : ∀ i y, r.get? i = some y → P y := by
      intro i y hy
      apply ht (2 * i + 2) y
      have hne : Nat.beq (2 * i + 2) 0 = false := nbeq_false.mpr (by omega)
      have hsub : Nat.sub (2 * i + 2) 1 = 2 * i + 1 := by change (2 * i + 2) - 1 = 2 * i + 1; omega
      have hbit : Nat.beq (Nat.land (2 * i + 1) 1) 0 = false := by
        apply nbeq_false.mpr; intro hz
        have := congrArg (fun n => n.testBit 0) hz
        simp [nland_eq, Nat.testBit_and, Nat.testBit_zero] at this
      have hshr : Nat.shiftRight (2 * i + 1) 1 = i := by simp [Nat.shiftRight_eq_div_pow]; omega
      unfold BTree.get?; rw [hne]; dsimp only; rw [hsub, hbit]; dsimp only; rw [hshr]; exact hy
    unfold BTree.set at h
    cases hi : Nat.beq idx 0 with
    | true =>
      simp only [hi] at h
      unfold BTree.get? at h
      cases hj : Nat.beq j 0 with
      | true => simp [hj] at h; exact h ▸ hv
      | false =>
        simp only [hj] at h
        cases hbit : Nat.beq (Nat.land (Nat.sub j 1) 1) 0 with
        | true => simp only [hbit] at h; exact hl _ _ h
        | false => simp only [hbit] at h; exact hr _ _ h
    | false =>
      simp only [hi] at h
      cases hbi : Nat.beq (Nat.land (Nat.sub idx 1) 1) 0 with
      | true =>
        simp only [hbi] at h
        unfold BTree.get? at h
        cases hj : Nat.beq j 0 with
        | true => simp [hj] at h; exact h ▸ hv0
        | false =>
          simp only [hj] at h
          cases hbj : Nat.beq (Nat.land (Nat.sub j 1) 1) 0 with
          | true => simp only [hbj] at h; exact BTree_set_preserves hv l _ _ x hl h
          | false => simp only [hbj] at h; exact hr _ _ h
      | false =>
        simp only [hbi] at h
        unfold BTree.get? at h
        cases hj : Nat.beq j 0 with
        | true => simp [hj] at h; exact h ▸ hv0
        | false =>
          simp only [hj] at h
          cases hbj : Nat.beq (Nat.land (Nat.sub j 1) 1) 0 with
          | true => simp only [hbj] at h; exact hl _ _ h
          | false => simp only [hbj] at h; exact BTree_set_preserves hv r _ _ x hr h
theorem BTree_ofListGo_preserves {α : Type} {P : α → Prop} :
    ∀ (t : BTree α) (idx : Nat) (xs : List α),
      (∀ i y, t.get? i = some y → P y) → (∀ x ∈ xs, P x) →
      ∀ i y, (BTree.ofListGo t idx xs).get? i = some y → P y
  | t, _, [], ht, _, i, y, hy => ht i y hy
  | t, idx, x :: xs, ht, hxs, i, y, hy =>
    BTree_ofListGo_preserves (t.set x idx) (Nat.add idx 1) xs
      (fun j z hz => BTree_set_preserves (hxs x List.mem_cons_self) t idx j z ht hz)
      (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) i y hy
theorem BTree_ofList_preserves {α : Type} {P : α → Prop} {xs : List α} (hxs : ∀ x ∈ xs, P x) :
    ∀ i y, (BTree.ofList xs).get? i = some y → P y :=
  BTree_ofListGo_preserves .empty 0 xs (by intro _ _ h; cases h) hxs
def RestValid (c : RestN) : Prop :=
  c.mask < 2 ^ 64 ∧ c.g < 2 ^ 64 ∧ c.h < 2 ^ 64 ∧
  c.g ≠ 0 ∧ c.h ≠ 0 ∧
  (∃ anc : Fin 64, c.anchorBit = Nat.shiftLeft 1 anc.val) ∧
  (∀ w ∈ c.base, w < 2 ^ 64) ∧
  Lower (toW c.g) (toW c.h) c.lb (toWList c.base)
theorem getDNat_spec : ∀ (bank : List Nat) (i : Nat), getDNat bank i = 0 ∨ getDNat bank i ∈ bank
  | [], _ => Or.inl rfl
  | x :: xs, i => by
    unfold getDNat
    cases h : Nat.beq i 0 with
    | true => exact Or.inr List.mem_cons_self
    | false => exact (getDNat_spec xs (Nat.sub i 1)).imp id (List.mem_cons_of_mem _)
theorem runOps_supply {G : Finset Word} :
    ∀ (rlen bits : Nat) (bank : List Nat) (cost : Nat),
      (0 : Nat) ∈ bank →
      (∀ w ∈ bank, w < 2 ^ 64) →
      Supply G cost (toWList (runOps bank rlen bits)).toFinset →
      Supply G (cost + rlen) (toWList bank).toFinset
  | 0, _, bank, cost, _, _, p => by simpa [runOps] using p
  | r + 1, bits, bank, cost, hz, hlt, p => by
    unfold runOps at p
    let x := getDNat bank (Nat.land bits 15)
    let y := getDNat bank (Nat.land (Nat.shiftRight bits 4) 15)
    let d := Nat.land (Nat.shiftRight bits 8) 3
    have hx_mem : x ∈ bank := by
      rcases getDNat_spec bank (Nat.land bits 15) with e | h
      · dsimp only [x]; rw [e]; exact hz
      · exact h
    have hy_mem : y ∈ bank := by
      rcases getDNat_spec bank (Nat.land (Nat.shiftRight bits 4) 15) with e | h
      · dsimp only [y]; rw [e]; exact hz
      · exact h
    have hx_lt : x < 2 ^ 64 := hlt x hx_mem
    have hy_lt : y < 2 ^ 64 := hlt y hy_mem
    have hd_lt : d < 4 := by
      have : d ≤ 3 := by simpa [d, nland_eq] using Nat.and_le_right
      omega
    have hlt' : ∀ w ∈ opN d x y :: bank, w < 2 ^ 64 := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · exact opN_lt hx_lt hy_lt
      · exact hlt w hw
    have ih := runOps_supply r (Nat.shiftRight bits 10) (opN d x y :: bank) cost
      (List.mem_cons_of_mem _ hz) hlt' p
    have hwx : toW x ∈ (toWList bank).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hx_mem)
    have hwy : toW y ∈ (toWList bank).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hy_mem)
    have hstep := Supply.step (d := ⟨d, hd_lt⟩) hwx hwy (by
      have heq : op ⟨d, hd_lt⟩ (toW x) (toW y) = toW (opN d x y) := (opN_toW ⟨d, hd_lt⟩ hx_lt hy_lt).symm
      rw [heq]
      simpa [toWList] using ih)
    simpa [Nat.add_assoc] using hstep
theorem checkProjCovers_spec {m anc : Nat} {bank : List Nat} :
    ∀ (ws : List (Nat × Nat)) (flat out : Nat),
      checkProjCovers m anc bank flat ws = some out →
      out = flat + (ws.filter fun p => projN m anc p.1 == 0).length ∧
      ∀ p ∈ ws, projN m anc p.1 = 0 ∨ projN m anc p.1 ∈ bank
  | [], flat, out, h => by simp [checkProjCovers] at h; subst h; simp
  | (w, dw) :: ws, flat, out, h => by
    unfold checkProjCovers at h
    cases hz : Nat.beq (projN m anc w) 0 with
    | true =>
      have hw0 : projN m anc w = 0 := Nat.eq_of_beq_eq_true hz
      simp only [hz] at h
      obtain ⟨h1, h2⟩ := checkProjCovers_spec ws (Nat.add flat 1) out h
      refine ⟨?_, ?_⟩
      · simp [hw0, h1]; omega
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp; exact Or.inl hw0; exact h2 p hp
    | false =>
      have hwnz : projN m anc w ≠ 0 := nbeq_false.mp hz
      simp only [hz] at h
      cases hm : memNat (projN m anc w) bank with
      | false => simp [hm] at h
      | true =>
        simp only [hm] at h
        obtain ⟨h1, h2⟩ := checkProjCovers_spec ws flat out h
        refine ⟨?_, ?_⟩
        · simp [hwnz, h1]
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
          · exact Or.inr ((memNat_iff bank).mp hm)
          · exact h2 p hp
theorem cutOKN_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {fuel hint : Nat}
    (hok : cutOKN ctx fuel ws hint = true) :
    ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  intro k hk plan
  unfold cutOKN at hok
  dsimp only at hok
  cases hget : ctx.cuts.get? (Nat.land (Nat.shiftRight hint 1) 1023) with
  | none => rw [hget] at hok; exact Bool.noConfusion hok
  | some c =>
    rw [hget] at hok; dsimp only at hok
    obtain ⟨hcm, hcg, hch, hcgnz, hchnz, ⟨anc, hanc⟩, hcblt, hclow⟩ := hcuts _ c hget
    cases heg : Nat.beq (projN c.mask c.anchorBit ctx.g) c.g with
    | false => rw [heg] at hok; exact Bool.noConfusion hok
    | true =>
      rw [heg] at hok; dsimp only at hok
      cases heh : Nat.beq (projN c.mask c.anchorBit ctx.h) c.h with
      | false => rw [heh] at hok; exact Bool.noConfusion hok
      | true =>
        rw [heh] at hok; dsimp only at hok
        let rlen := Nat.land (Nat.shiftRight hint 11) 3
        let bank := runOps (0 :: c.base) rlen (Nat.shiftRight hint 13)
        cases hcov : checkProjCovers c.mask c.anchorBit bank 0 ws with
        | none => rw [hcov] at hok; exact Bool.noConfusion hok
        | some flat =>
          rw [hcov] at hok; dsimp only at hok
          have hbound : rlen + fuel + 1 ≤ c.lb + flat := Nat.le_of_ble_eq_true hok
          obtain ⟨hflat_eq, hcov_mem⟩ := checkProjCovers_spec ws 0 flat hcov
          rw [Nat.zero_add] at hflat_eq
          let P := proj (toW c.mask) anc
          have hPg : P (toW r.g) = toW c.g := by
            dsimp only [P]
            rw [← projN_toW hcm hs.hg, ← hanc, ← hs.g_eq, Nat.eq_of_beq_eq_true heg]
          have hPh : P (toW r.h) = toW c.h := by
            dsimp only [P]
            rw [← projN_toW hcm hs.hh, ← hanc, ← hs.h_eq, Nat.eq_of_beq_eq_true heh]
          obtain ⟨cost, hcharged, hbuilt⟩ := projectPlan plan P (projOp (toW c.mask) anc)
          have hcg_w : toW c.g ≠ 0 := fun e => hcgnz (toW_inj hcg (by decide) e)
          have hch_w : toW c.h ≠ 0 := fun e => hchnz (toW_inj hch (by decide) e)
          have hfg : (flats P {toW r.g, toW r.h}).card = 0 := by
            apply Finset.card_eq_zero.mpr; apply Finset.eq_empty_iff_forall_notMem.mpr
            intro w hw; rcases Finset.mem_filter.mp hw with ⟨hw, hz⟩
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact hcg_w (hPg.symm.trans hz)
            · obtain rfl := Finset.mem_singleton.mp hw; exact hch_w (hPh.symm.trans hz)
          rw [hfg, Nat.add_zero] at hcharged
          have hfl_eq : (flats P (toWSet ws)).card = flat := by
            have hset : flats P (toWSet ws) = ((ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map (fun p => toW p.1)).toFinset := by
              ext w
              simp only [flats, Finset.mem_filter, mem_toWSet_iff hinv, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
              constructor
              · rintro ⟨⟨p, hp, rfl⟩, hP0⟩
                refine ⟨p, ⟨hp, ?_⟩, rfl⟩
                have := projN_toW (anc := anc) hcm (hinv.1 p hp).1
                rw [← hanc] at this
                exact toW_inj (projN_lt hcm) (by decide) (this.trans hP0)
              · rintro ⟨p, ⟨hp, hP0⟩, rfl⟩
                refine ⟨⟨p, hp, rfl⟩, ?_⟩
                have := projN_toW (anc := anc) hcm (hinv.1 p hp).1
                rw [← hanc, hP0] at this; exact this.symm
            rw [hset, List.toFinset_card_of_nodup]
            · simp [hflat_eq]
            · have hfilt_nd : ((ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map Prod.fst).Nodup := by
                have hsub : (ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).Sublist ws := List.filter_sublist
                exact hinv.2.sublist (hsub.map Prod.fst)
              have hlt_f : ∀ x ∈ (ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map Prod.fst, x < 2 ^ 64 := by
                intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
                exact (hinv.1 p (List.mem_filter.mp hp).1).1
              have heq_map : (ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map (fun p => toW p.1) =
                  toWList ((ws.filter fun p => projN c.mask c.anchorBit p.1 == 0).map Prod.fst) := by
                simp [toWList, List.map_map, Function.comp_def]
              rw [heq_map]; exact toWList_nodup hlt_f hfilt_nd
          rw [hfl_eq] at hcharged
          have hbank0 : (0 : Nat) ∈ bank := by
            have keep0 : ∀ r b (l : List Nat), (0 : Nat) ∈ l → (0 : Nat) ∈ runOps l r b := by
              intro r; induction r with
              | zero => intro _ _ h; exact h
              | succ r ih => intro b l h; exact ih _ _ (List.mem_cons_of_mem _ h)
            exact keep0 rlen _ (0 :: c.base) List.mem_cons_self
          have hsub_bank : projected P (toWSet ws) ⊆ (toWList bank).toFinset := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact List.mem_toFinset.mpr (List.mem_map_of_mem hbank0)
            · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
              obtain ⟨p, hp, rfl⟩ := (mem_toWSet_iff hinv).mp hw
              have hPw : P (toW p.1) = toW (projN c.mask c.anchorBit p.1) := by
                rw [hanc, projN_toW hcm (hinv.1 p hp).1]
              rw [hPw]
              rcases hcov_mem p hp with hz | hmem
              · rw [hz]; exact List.mem_toFinset.mpr (List.mem_map_of_mem hbank0)
              · exact List.mem_toFinset.mpr (List.mem_map_of_mem hmem)
          have hgs : Finset.image P {toW r.g, toW r.h} = {toW c.g, toW c.h} := by simp [hPg, hPh]
          rw [hgs] at hbuilt
          have h0blt : ∀ w ∈ (0 :: c.base), w < 2 ^ 64 := by
            intro w hw; rcases List.mem_cons.mp hw with rfl | hw; decide; exact hcblt w hw
          have hsup := runOps_supply rlen (Nat.shiftRight hint 13) (0 :: c.base) cost List.mem_cons_self h0blt
            (supplyLarger hsub_bank hbuilt)
          have h0list : toWList (0 :: c.base) = (0 : Word) :: toWList c.base := rfl
          rw [h0list] at hsup
          exact hclow (cost + rlen) (by omega) hsup
theorem insertSortNat_mem (x : Nat) : ∀ xs y, y ∈ insertSortNat x xs ↔ y = x ∨ y ∈ xs
  | [], y => by simp [insertSortNat]
  | a :: xs, y => by
    unfold insertSortNat
    cases Nat.ble x a with
    | true => simp
    | false =>
      simp only [List.mem_cons, insertSortNat_mem x xs y]
      tauto
theorem sortW_mem : ∀ (ws : List (Nat × Nat)) (y : Nat), y ∈ sortW ws ↔ ∃ p ∈ ws, p.1 = y
  | [], y => by simp [sortW]
  | (w, dw) :: ws, y => by
    simp only [sortW, insertSortNat_mem, sortW_mem ws, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (rfl | ⟨p, hp, rfl⟩); exact Or.inl rfl; exact Or.inr ⟨p, hp, rfl⟩
    · rintro (rfl | ⟨p, hp, rfl⟩); exact Or.inl rfl; exact Or.inr ⟨p, hp, rfl⟩
theorem eqListNat_eq : ∀ xs ys : List Nat, eqListNat xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold eqListNat at h
    cases hb : Nat.beq x y with
    | false => simp [hb] at h
    | true => simp only [hb] at h; rw [Nat.eq_of_beq_eq_true hb, eqListNat_eq xs ys h]
  | [], _ :: _, h => by simp [eqListNat] at h
  | _ :: _, [], h => by simp [eqListNat] at h
theorem toWSet_eq_of_sortW {ws : List (Nat × Nat)} {ys : List Nat} (heq : sortW ws = ys) :
    toWSet ws = (toWList ys).toFinset := by
  ext w
  simp only [toWSet, toWList, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, heq ▸ (sortW_mem ws p.1).mpr ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := (sortW_mem ws x).mp (heq.symm ▸ hx)
    exact ⟨p, hp, rfl⟩
def ValidTree (r : RestN) (t : BTree (Nat × List Nat)) : Prop :=
  ∀ idx f ws, t.get? idx = some (f, ws) →
    ∀ k, k ≤ f → Plan {toW r.g, toW r.h} k (toWList ws).toFinset → False
theorem checkLeafHint_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c)
    {fuel : Nat} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws)
    {st st' : DState} (hvt : ValidTree r st.1)
    (hok : checkLeafHint ctx fuel ws st = some st') :
    ValidTree r st'.1 ∧ ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  obtain ⟨tree, nid, stream⟩ := st
  unfold checkLeafHint at hok
  cases stream with
  | nil => simp at hok
  | cons hint rest =>
    dsimp only at hok
    cases hbit : Nat.beq (Nat.land hint 1) 1 with
    | true =>
      simp only [hbit] at hok
      cases hc : cutOKN ctx fuel ws hint with
      | false => simp [hc] at hok
      | true =>
        simp only [hc, Option.some.injEq] at hok; subst hok
        exact ⟨hvt, cutOKN_sound hs hcuts hinv hc⟩
    | false =>
      rw [hbit] at hok
      dsimp only at hok
      cases hg : tree.get? (Nat.sub (Nat.shiftRight hint 1) 1) with
      | none => rw [hg] at hok; dsimp only at hok; cases hok
      | some entry =>
        obtain ⟨f', ws'⟩ := entry
        rw [hg] at hok; dsimp only at hok
        cases hle : Nat.ble fuel f' with
        | false => rw [hle] at hok; dsimp only at hok; cases hok
        | true =>
          rw [hle] at hok; dsimp only at hok
          cases heq : eqListNat (sortW ws) ws' with
          | false => rw [heq] at hok; dsimp only at hok; cases hok
          | true =>
            rw [heq] at hok; dsimp only at hok; cases hok
            refine ⟨hvt, fun k hk plan => ?_⟩
            have hsw := toWSet_eq_of_sortW (eqListNat_eq _ _ heq)
            rw [hsw] at plan
            exact hvt _ f' ws' hg k (Nat.le_trans hk (Nat.le_of_ble_eq_true hle)) plan
theorem kill00_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) {o m : Nat} (hom : OnceMoreInv o m ws ctx.mm)
    (hmt : matrixTriple ctx (Nat.sub ctx.mm o) = true) :
    ∀ (z : Word) (k : Nat), Plan {toW r.g, toW r.h} k (insert z (toWSet ws)) → False := by
  intro z k plan
  have hmm_lt : ctx.mm < 2 ^ 4096 := hs.mm_eq ▸ mm_lt hs.hm
  have heq_lt : Nat.sub ctx.mm o < 2 ^ 4096 := sub_lt_pow hmm_lt
  obtain ⟨row, i, j, l, hi, hj, hl, hij, hjl, hil⟩ := matrixTriple_witness hs heq_lt hmt
  have hconst (u : Fin 64) (hu : (Nat.sub ctx.mm o).testBit (64 * row.val + u.val) = true) :
      ∀ p ∈ ws, p.1.testBit row.val = p.1.testBit u.val := by
    rw [testBit_sub_of_sub hom.2.1, Bool.and_eq_true, Bool.not_eq_true'] at hu
    intro p hp
    have hp2 : p.2.testBit (64 * row.val + u.val) = false := by
      cases h : p.2.testBit (64 * row.val + u.val) with
      | false => rfl
      | true => have := (hom.2.2.1 _).mpr ⟨p, hp, h⟩; rw [hu.2] at this; exact Bool.noConfusion this
    rw [(hinv.1 p hp).2, nland_eq, Nat.testBit_and, diffPairs_testBit (hinv.1 p hp).1 row.isLt u.isLt,
      hu.1, Bool.and_true] at hp2
    simpa using hp2
  have hpair (u v : Fin 64)
      (hu : (Nat.sub ctx.mm o).testBit (64 * row.val + u.val) = true)
      (hv : (Nat.sub ctx.mm o).testBit (64 * row.val + v.val) = true)
      (hdiff : r.g.testBit u.val ≠ r.g.testBit v.val ∨ r.h.testBit u.val ≠ r.h.testBit v.val) :
      z.getLsbD u.val ≠ z.getLsbD v.val := by
    have hhit : ∃ w ∈ ({toW r.g, toW r.h} : Finset Word), validChange w u v := by
      rcases hdiff with hdg | hdh
      · refine ⟨toW r.g, by simp, ?_⟩
        simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt]; exact hdg
      · refine ⟨toW r.h, by simp, ?_⟩
        simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt]; exact hdh
    obtain ⟨w, hw, hchg⟩ := backwardRise plan hhit
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hchg
    · obtain ⟨p, hp, rfl⟩ := (mem_toWSet_iff hinv).mp hw
      simp only [validChange, changeAt, toW_getLsbD u.isLt, toW_getLsbD v.isLt] at hchg
      exact absurd ((hconst u hu p hp).symm.trans (hconst v hv p hp)) hchg
  have p1 := hpair i j hi hj hij
  have p2 := hpair j l hj hl hjl
  have p3 := hpair i l hi hl hil
  exact (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a ≠ c → False) _ _ _ p1 p2 p3
theorem checkSurvC_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h)
    {n : Nat} {base : List (Nat × Nat)} (hbinv : WsInv ctx base)
    {c1Base c2Base c3Base z : Nat}
    (h3 : OnceMore3Inv c1Base c2Base c3Base base ctx.mm)
    (hz_lt : z < 2 ^ 64) (hz_fresh : ∀ q ∈ base, q.1 ≠ z)
    (hlen_le : base.length + 1 ≤ n + 2)
    {cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState}
    (hcont : ∀ len c1 c2 c3 ys st st',
      WsInv ctx ys → ys.length = len → OnceMore3Inv c1 c2 c3 ys ctx.mm → ValidTree r st.1 →
      cont len c1 c2 c3 ys st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (toWSet ys) → False)
    {st st' : DState} (hvt : ValidTree r st.1)
    (hok : checkSurvC ctx n (base.length + 1) c1Base c2Base c3Base z (Nat.land (diffPairs z) ctx.mm) base cont st = some st') :
    ValidTree r st'.1 ∧ ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet base)) → False := by
  let dz := Nat.land (diffPairs z) ctx.mm
  have hdz_sub : ∀ k, dz.testBit k = true → ctx.mm.testBit k = true := by
    intro k hk; simp only [dz, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  have hys_inv : WsInv ctx ((z, dz) :: base) := by
    refine ⟨?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hz_lt, rfl⟩
      · exact hbinv.1 p hp
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hm; exact hz_fresh q hq hqz, hbinv.2⟩
  have hys_set : toWSet ((z, dz) :: base) = insert (toW z) (toWSet base) := by simp [toWSet]
  have h3' := onceMore3_step h3 hdz_sub hz_fresh
  change checkSurvC ctx n (base.length + 1) c1Base c2Base c3Base z dz base cont st = some st' at hok
  unfold checkSurvC at hok; dsimp only at hok
  cases hpr : pruneDegC ctx n (base.length + 1) (Nat.lor c1Base dz) (Nat.lor c2Base (Nat.land c1Base dz))
      (Nat.lor c3Base (Nat.land c2Base dz)) ((z, dz) :: base) with
  | true =>
    rw [hpr] at hok; dsimp only at hok; cases hok
    refine ⟨hvt, fun k hk plan => ?_⟩
    rw [← hys_set] at plan
    exact pruneDegC_sound hs hne_gh hys_inv h3' (by simpa using hlen_le) hpr k hk plan
  | false =>
    rw [hpr] at hok; dsimp only at hok
    obtain ⟨hvt', hex⟩ := hcont (base.length + 1) _ _ _ ((z, dz) :: base) st st' hys_inv rfl h3' hvt hok
    exact ⟨hvt', fun k hk plan => hex k hk (hys_set.symm ▸ plan)⟩
theorem r1_miss_excluded {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    {base : List (Nat × Nat)} (hbinv : WsInv ctx base)
    {z missBase : Nat} (hz_lt : z < 2 ^ 64) (hz_fresh : ∀ q ∈ base, q.1 ≠ z)
    (hmiss : ∀ k, missBase.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ base, q.2.testBit k = false)
    (hr1 : Nat.beq (Nat.land (Nat.land (diffPairs z) ctx.mm) missBase) missBase = false) :
    ∀ k, Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet base)) → False := by
  let dz := Nat.land (diffPairs z) ctx.mm
  have hdz_sub : ∀ k, dz.testBit k = true → ctx.mm.testBit k = true := by
    intro k hk; simp only [dz, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
  have hys_inv : WsInv ctx ((z, dz) :: base) := by
    refine ⟨?_, ?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hz_lt, rfl⟩
      · exact hbinv.1 p hp
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨q, hq, hqz⟩ := List.mem_map.mp hm; exact hz_fresh q hq hqz, hbinv.2⟩
  have hys_set : toWSet ((z, dz) :: base) = insert (toW z) (toWSet base) := by simp [toWSet]
  have h3b := onceMore3All_spec hbinv
  have h3' := onceMore3_step h3b hdz_sub hz_fresh
  intro k plan
  rw [← hys_set] at plan
  apply r1_excluded hs hys_inv h3'.toOnceMore _ k plan
  apply nbeq_false.mpr
  intro heq
  apply nbeq_false.mp hr1
  apply Nat.eq_of_testBit_eq; intro b
  rw [nland_eq, Nat.testBit_and]
  cases hmb : missBase.testBit b with
  | false => simp
  | true =>
    obtain ⟨hwb, hq0⟩ := hmiss b hmb
    have hob : (onceMore3All 0 0 0 base).1.testBit b = false := by
      cases ho : (onceMore3All 0 0 0 base).1.testBit b with
      | false => rfl
      | true => obtain ⟨q, hq, hqk⟩ := (h3b.2.2.2.1 b).mp ho; rw [hq0 q hq] at hqk; exact Bool.noConfusion hqk
    have := congrArg (fun x => x.testBit b) heq
    rw [nland_eq, nlor_eq, Nat.testBit_and, Nat.testBit_or, hob, hwb] at this
    simpa [dz] using this
theorem lor_shift65_eq_add {a b : Nat} (hb : b < 2 ^ 65) :
    Nat.lor (Nat.shiftLeft a 65) b = a * 2 ^ 65 + b := by
  have hdisj : ((a <<< 65) &&& b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases hk : 65 ≤ k
    · have hbk : b.testBit k = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hk))
      simp [hbk]
    · simp [hk]
  have hxor : ((a <<< 65) ||| b) = ((a <<< 65) ^^^ b) := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_xor]
    have h0 := congrArg (fun x => x.testBit k) hdisj
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    cases ha : (a <<< 65).testBit k <;> cases hbb : b.testBit k <;> simp_all
  rw [nlor_eq, nshl_eq, hxor, ← nxor_eq, ← nat_add_eq_xor_of_and_zero (a <<< 65) b hdisj, Nat.shiftLeft_eq]
theorem memWSwar_step (pack ones low high w z : Nat) (hw : w < 2 ^ 64) (hz : z < 2 ^ 64) :
    memWSwar
      (Nat.lor (Nat.shiftLeft pack 65) w)
      (Nat.lor (Nat.shiftLeft ones 65) 1)
      (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) z = true ↔
    (memWSwar pack ones low high z = true ∨ w = z) := by
  have h264 : 2 ^ 64 < 2 ^ 65 := by decide
  have hlo_v : (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 := by decide
  have hhi_v : (0x10000000000000000 : Nat) = 2 ^ 64 := by decide
  have hw65 : w < 2 ^ 65 := Nat.lt_trans hw h264
  have h1_65 : 1 < 2 ^ 65 := by decide
  have hlo65 : (0xffffffffffffffff : Nat) < 2 ^ 65 := by decide
  have hhi65 : (0x10000000000000000 : Nat) < 2 ^ 65 := by decide
  have hpk : Nat.lor (Nat.shiftLeft pack 65) w = pack * 2 ^ 65 + w := lor_shift65_eq_add hw65
  have hon : Nat.lor (Nat.shiftLeft ones 65) 1 = ones * 2 ^ 65 + 1 := lor_shift65_eq_add h1_65
  have hlo : Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff = low * 2 ^ 65 + (2 ^ 64 - 1) := by
    rw [lor_shift65_eq_add hlo65, hlo_v]
  have hhi : Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000 = high * 2 ^ 65 + 2 ^ 64 := by
    rw [lor_shift65_eq_add hhi65, hhi_v]
  have hdiff_eq : Nat.xor (Nat.lor (Nat.shiftLeft pack 65) w) (Nat.mul (Nat.lor (Nat.shiftLeft ones 65) 1) z) =
      (Nat.xor pack (Nat.mul ones z)) * 2 ^ 65 + (w ^^^ z) := by
    rw [hpk, hon]
    have hmul : Nat.mul (ones * 2 ^ 65 + 1) z = (Nat.mul ones z) * 2 ^ 65 + z := by
      change (ones * 2 ^ 65 + 1) * z = (ones * z) * 2 ^ 65 + z
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm]
    rw [hmul]
    have hlt1 : w < 2 ^ 65 := hw65
    have hlt2 : z < 2 ^ 65 := Nat.lt_trans hz h264
    have hlt3 : (w ^^^ z) < 2 ^ 65 := Nat.lt_trans (Nat.xor_lt_two_pow hw hz) h264
    apply Nat.eq_of_testBit_eq; intro k
    rw [nxor_eq, Nat.testBit_xor]
    have hsplit : ∀ (q r : Nat), r < 2 ^ 65 → (q * 2 ^ 65 + r).testBit k = if k < 65 then r.testBit k else q.testBit (k - 65) := by
      intro q r hr
      by_cases hk : k < 65
      · rw [if_pos hk, Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr, if_pos hk]
      · rw [if_neg hk, Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr, if_neg hk]
    rw [hsplit _ _ hlt1, hsplit _ _ hlt2, hsplit _ _ hlt3]
    by_cases hk : k < 65
    · simp [hk, Nat.testBit_xor]
    · simp [hk, nxor_eq, Nat.testBit_xor]
  have hwz_lt : (w ^^^ z) < 2 ^ 64 := Nat.xor_lt_two_pow hw hz
  have hsum_eq : Nat.add (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.xor (Nat.lor (Nat.shiftLeft pack 65) w) (Nat.mul (Nat.lor (Nat.shiftLeft ones 65) 1) z)) =
      (Nat.add low (Nat.xor pack (Nat.mul ones z))) * 2 ^ 65 + ((2 ^ 64 - 1) + (w ^^^ z)) := by
    rw [hlo, hdiff_eq]
    change low * 2 ^ 65 + (2 ^ 64 - 1) + ((Nat.xor pack (Nat.mul ones z)) * 2 ^ 65 + (w ^^^ z)) =
      (low + Nat.xor pack (Nat.mul ones z)) * 2 ^ 65 + ((2 ^ 64 - 1) + (w ^^^ z))
    rw [Nat.add_mul]; omega
  have hlow_lt : (2 ^ 64 - 1) + (w ^^^ z) < 2 ^ 65 := by
    have h2 : 2 ^ 65 = 2 ^ 64 + 2 ^ 64 := by decide
    omega
  have hbit64 : (((2 ^ 64 - 1) + (w ^^^ z)).testBit 64) = decide (w ≠ z) := by
    by_cases hne : w = z
    · subst hne
      have : (w ^^^ w) = 0 := Nat.xor_self w
      rw [this, Nat.add_zero, decide_eq_false (not_not.mpr rfl)]
      exact Nat.testBit_eq_false_of_lt (by decide)
    · rw [decide_eq_true hne]
      have hpos : 0 < (w ^^^ z) := by
        cases h0 : (w ^^^ z) with
        | zero => exact absurd (Nat.eq_of_xor_eq_zero h0) hne
        | succ m => exact Nat.succ_pos m
      have hge : 2 ^ 64 ≤ (2 ^ 64 - 1) + (w ^^^ z) := by omega
      have hlt2 : (2 ^ 64 - 1) + (w ^^^ z) < 2 * 2 ^ 64 := by
        have h2 : 2 * 2 ^ 64 = 2 ^ 65 := by decide
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : ((2 ^ 64 - 1) + (w ^^^ z)) / 2 ^ 64 = 1 := by omega
      rw [hdiv]; rfl
  have hand_iff : (Nat.land (Nat.add (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.xor (Nat.lor (Nat.shiftLeft pack 65) w) (Nat.mul (Nat.lor (Nat.shiftLeft ones 65) 1) z)))
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) =
      Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) ↔
      (Nat.land (Nat.add low (Nat.xor pack (Nat.mul ones z))) high = high ∧ w ≠ z) := by
    rw [hsum_eq, hhi]
    have hsplit : ∀ (q r k : Nat), r < 2 ^ 65 → (q * 2 ^ 65 + r).testBit k = if k < 65 then r.testBit k else q.testBit (k - 65) := by
      intro q r k hr
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add q hr]
    constructor
    · intro heq
      constructor
      · apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun x => x.testBit (k + 65)) heq
        rw [nland_eq, Nat.testBit_and, hsplit _ _ _ hlow_lt, hsplit _ _ _ h264] at hk
        have hnk : ¬ (k + 65 < 65) := by omega
        simp only [hnk, ↓reduceIte, Nat.add_sub_cancel] at hk
        rw [nland_eq, Nat.testBit_and]; exact hk
      · have h64 := congrArg (fun x => x.testBit 64) heq
        rw [nland_eq, Nat.testBit_and, hsplit _ _ _ hlow_lt, hsplit _ _ _ h264] at h64
        have hlt64 : 64 < 65 := by omega
        simp only [hlt64, ↓reduceIte, Nat.testBit_two_pow_self, Bool.and_true] at h64
        rw [hbit64, decide_eq_true_eq] at h64
        exact h64
    · rintro ⟨hhigh, hne⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [nland_eq, Nat.testBit_and, hsplit _ _ _ hlow_lt, hsplit _ _ _ h264]
      by_cases hk : k < 65
      · simp only [hk, ↓reduceIte]
        by_cases hk64 : k = 64
        · subst hk64; rw [Nat.testBit_two_pow_self, Bool.and_true, hbit64, decide_eq_true hne]
        · have hb : (2 ^ 64 : Nat).testBit k = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk64)
          rw [hb, Bool.and_false]
      · simp only [hk, ↓reduceIte]
        have := congrArg (fun x => x.testBit (k - 65)) hhigh
        rw [nland_eq, Nat.testBit_and] at this; exact this
  unfold memWSwar
  dsimp only
  cases h1 : Nat.beq (Nat.land (Nat.add (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.xor (Nat.lor (Nat.shiftLeft pack 65) w) (Nat.mul (Nat.lor (Nat.shiftLeft ones 65) 1) z)))
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000))
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    obtain ⟨hh, hne⟩ := hand_iff.mp h1'
    have h2 : Nat.beq (Nat.land (Nat.add low (Nat.xor pack (Nat.mul ones z))) high) high = true := by
      rw [hh]; exact Nat.beq_refl _
    rw [h2]; simp [hne]
  | false =>
    have h1' := nbeq_false.mp h1
    cases h2 : Nat.beq (Nat.land (Nat.add low (Nat.xor pack (Nat.mul ones z))) high) high with
    | false => simp
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hweq : w = z := by
        by_contra hne
        exact h1' (hand_iff.mpr ⟨h2', hne⟩)
      simp [hweq]
theorem packWs_memWSwar_iff :
    ∀ (ws : List (Nat × Nat)) (pack ones low high z : Nat),
      (∀ q ∈ ws, q.1 < 2 ^ 64) → z < 2 ^ 64 →
      let pk := packWs pack ones low high ws
      (memWSwar pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 z = true ↔
        memWSwar pack ones low high z = true ∨ ∃ q ∈ ws, q.1 = z)
  | [], pack, ones, low, high, z, _, _ => by simp [packWs]
  | (w, dw) :: rest, pack, ones, low, high, z, hlt, hz => by
    dsimp only [packWs]
    have hw : w < 2 ^ 64 := hlt (w, dw) List.mem_cons_self
    have ih := packWs_memWSwar_iff rest
      (Nat.lor (Nat.shiftLeft pack 65) w)
      (Nat.lor (Nat.shiftLeft ones 65) 1)
      (Nat.lor (Nat.shiftLeft low 65) 0xffffffffffffffff)
      (Nat.lor (Nat.shiftLeft high 65) 0x10000000000000000) z
      (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) hz
    dsimp only at ih
    rw [ih, memWSwar_step pack ones low high w z hw hz]
    constructor
    · rintro ((hm | rfl) | ⟨q, hq, rfl⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨(w, dw), List.mem_cons_self, rfl⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
    · rintro (hm | ⟨q, hq, rfl⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨q, hq, rfl⟩
theorem packWs0_memWSwar_iff (ws : List (Nat × Nat)) {z : Nat}
    (hlt : ∀ q ∈ ws, q.1 < 2 ^ 64) (hz : z < 2 ^ 64) :
    let pk := packWs 0 0 0 0 ws
    (memWSwar pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 z = true ↔ ∃ q ∈ ws, q.1 = z) := by
  have h := packWs_memWSwar_iff ws 0 0 0 0 z hlt hz
  dsimp only at h ⊢
  have h0 : memWSwar 0 0 0 0 z = false := by
    unfold memWSwar; simp
  rw [h, h0]; simp
def PairCtxValid (r : RestN) (ctx : Ctx) (pc : PairCtx) (x : Nat) : Prop :=
  (pc.wpack, pc.wones, pc.wlow, pc.whigh) = packWs 0 0 0 0 pc.ws ∧
  pc.fit01 = Nat.ble pc.len (Nat.add pc.n 2) ∧
  pc.fit11 = Nat.ble (Nat.add pc.len 1) (Nat.add pc.n 2) ∧
  WsInv ctx pc.ws ∧ pc.ws.length = pc.len ∧
  OnceMore3Inv pc.c1W pc.c2W pc.c3W pc.ws ctx.mm ∧
  (∃ px ∈ pc.ws, px.1 = x) ∧ (∃ py ∈ pc.ws, py.1 = pc.y) ∧ x ≠ pc.y ∧
  pc.wsNoX = dropOneW x pc.ws ∧
  pc.wsNoY = dropOneW pc.y pc.ws ∧
  (pc.len ≤ pc.n + 2 → OnceMore3Inv pc.ox pc.mx pc.tx pc.wsNoX ctx.mm ∧ OnceMore3Inv pc.oy pc.my pc.ty pc.wsNoY ctx.mm) ∧
  (pc.kill00 = false → pc.len - 1 ≤ pc.n + 2 ∧
    ∀ k, pc.missXY.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ dropOneW pc.y pc.wsNoX, q.2.testBit k = false) ∧
  (pc.kill00 = true → pc.len - 1 > pc.n + 2 ∨
    ∀ (z : Word) (k : Nat), Plan {toW r.g, toW r.h} k (insert z (toWSet (dropOneW pc.y pc.wsNoX))) → False) ∧
  (∀ k, pc.missX.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ pc.wsNoX, q.2.testBit k = false) ∧
  (∀ k, pc.missY.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ pc.wsNoY, q.2.testBit k = false)
theorem size_excluded {r : RestN} {ctx : Ctx} {base : List (Nat × Nat)} (hbinv : WsInv ctx base)
    {z n : Nat} (hz_lt : z < 2 ^ 64) (hz_fresh : ∀ q ∈ base, q.1 ≠ z) (hgt : n + 2 < base.length + 1) :
    ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet base)) → False := by
  intro k hk plan
  have hsz := planSize plan
  have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
  have hznot : toW z ∉ toWSet base := by
    intro hm; obtain ⟨q, hq, heq⟩ := (mem_toWSet_iff hbinv).mp hm
    exact hz_fresh q hq (toW_inj (hbinv.1 q hq).1 hz_lt heq)
  rw [Finset.card_insert_of_notMem hznot, toWSet_card hbinv] at hsz
  omega
theorem checkZ_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) {pc : PairCtx} {x z : Nat}
    (hpc : PairCtxValid r ctx pc x) (hz_lt : z < 2 ^ 64)
    {cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState}
    (hcont : ∀ len c1 c2 c3 ys st st',
      WsInv ctx ys → ys.length = len → OnceMore3Inv c1 c2 c3 ys ctx.mm → ValidTree r st.1 →
      cont len c1 c2 c3 ys st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (toWSet ys) → False)
    {st st' : DState} (hvt : ValidTree r st.1)
    (hok : checkZ ctx pc z cont st = some st') :
    ValidTree r st'.1 ∧
    (z ≠ 0 → toW z ∉ toWSet pc.ws →
      ∀ (U : Finset Word), toWSet pc.ws = insert (toW x) (insert (toW pc.y) U) →
      ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) U) → False) := by
  obtain ⟨hpk, hfit01, hfit11, hinv, hlen, h3W, hxin, hyin, hxy, hnoX, hnoY, homXY_len, h00f, h00t, hmissX, hmissY⟩ := hpc
  have hmem_iff : memWSwar pc.wpack pc.wones pc.wlow pc.whigh z = true ↔ ∃ q ∈ pc.ws, q.1 = z := by
    have h0 := packWs0_memWSwar_iff pc.ws (fun q hq => (hinv.1 q hq).1) hz_lt
    dsimp only at h0
    have h1 : pc.wpack = (packWs 0 0 0 0 pc.ws).1 := congrArg Prod.fst hpk
    have h2 : pc.wones = (packWs 0 0 0 0 pc.ws).2.1 := congrArg (fun t => t.2.1) hpk
    have h3 : pc.wlow = (packWs 0 0 0 0 pc.ws).2.2.1 := congrArg (fun t => t.2.2.1) hpk
    have h4 : pc.whigh = (packWs 0 0 0 0 pc.ws).2.2.2 := congrArg (fun t => t.2.2.2) hpk
    rw [h1, h2, h3, h4]; exact h0
  have hx_lt : x < 2 ^ 64 := by obtain ⟨p, hp, rfl⟩ := hxin; exact (hinv.1 p hp).1
  have hy_lt : pc.y < 2 ^ 64 := by obtain ⟨p, hp, hp1⟩ := hyin; exact hp1 ▸ (hinv.1 p hp).1
  let wsNoXY := dropOneW pc.y pc.wsNoX
  have hinvX : WsInv ctx pc.wsNoX := hnoX ▸ dropOneW_inv hinv
  have hinvY : WsInv ctx pc.wsNoY := hnoY ▸ dropOneW_inv hinv
  have hinvXY : WsInv ctx wsNoXY := dropOneW_inv hinvX
  have hlenX : pc.wsNoX.length + 1 = pc.len := by rw [hnoX, ← hlen]; exact dropOneW_length hinv.2 hxin
  have hlenY : pc.wsNoY.length + 1 = pc.len := by rw [hnoY, ← hlen]; exact dropOneW_length hinv.2 hyin
  have hy_in_X : ∃ p ∈ pc.wsNoX, p.1 = pc.y := by
    obtain ⟨p, hp, hp1⟩ := hyin
    refine ⟨p, ?_, hp1⟩
    rw [hnoX, (dropOneW_nodup pc.ws hinv.2).2]
    exact ⟨hp, hp1 ▸ Ne.symm hxy⟩
  have hlenXY : wsNoXY.length + 1 = pc.wsNoX.length := dropOneW_length hinvX.2 hy_in_X
  unfold checkZ at hok; dsimp only at hok
  cases hz0 : Nat.beq z 0 with
  | true =>
    rw [hz0] at hok; dsimp only at hok; cases hok
    exact ⟨hvt, fun hnz => absurd (Nat.eq_of_beq_eq_true hz0) hnz⟩
  | false =>
    rw [hz0] at hok; dsimp only at hok
    cases hmem : memWSwar pc.wpack pc.wones pc.wlow pc.whigh z with
    | true =>
      rw [hmem] at hok; dsimp only at hok; cases hok
      refine ⟨hvt, fun _ hnot => False.elim (hnot ?_)⟩
      obtain ⟨p, hp, hpz⟩ := hmem_iff.mp hmem
      exact (mem_toWSet_iff hinv).mpr ⟨p, hp, congrArg toW hpz⟩
    | false =>
      rw [hmem] at hok; dsimp only at hok
      have hfresh : ∀ q ∈ pc.ws, q.1 ≠ z := by
        intro q hq heq; have := hmem_iff.mpr ⟨q, hq, heq⟩; rw [hmem] at this; exact Bool.noConfusion this
      have hfreshX : ∀ q ∈ pc.wsNoX, q.1 ≠ z := fun q hq => hfresh q (dropOneW_sub pc.ws q (hnoX ▸ hq))
      have hfreshY : ∀ q ∈ pc.wsNoY, q.1 ≠ z := fun q hq => hfresh q (dropOneW_sub pc.ws q (hnoY ▸ hq))
      have hfreshXY : ∀ q ∈ wsNoXY, q.1 ≠ z := fun q hq => hfreshX q (dropOneW_sub pc.wsNoX q hq)
      let dz := Nat.land (diffPairs z) ctx.mm
      have hs1_ex : ∃ st1,
          (match pc.kill00 with
          | true => some st
          | false =>
            match Nat.beq (Nat.land dz pc.missXY) pc.missXY with
            | false => some st
            | true => checkSurv00 ctx pc.n (Nat.sub pc.len 1) pc.y z dz pc.wsNoX cont st) = some st1 ∧
          (match pc.fit01 with
          | false => some st1
          | true =>
            match (match Nat.beq (Nat.land dz pc.missY) pc.missY with
              | false => some st1
              | true => checkSurvC ctx pc.n pc.len pc.oy pc.my pc.ty z dz pc.wsNoY cont st1) with
            | none => none
            | some st2 =>
              match (match Nat.beq (Nat.land dz pc.missX) pc.missX with
                | false => some st2
                | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2) with
              | none => none
              | some st3 =>
                match pc.fit11 with
                | false => some st3
                | true => checkSurvC ctx pc.n (Nat.add pc.len 1) pc.c1W pc.c2W pc.c3W z dz pc.ws cont st3) = some st' := by
        cases h1 : (match pc.kill00 with
          | true => some st
          | false =>
            match Nat.beq (Nat.land dz pc.missXY) pc.missXY with
            | false => some st
            | true => checkSurv00 ctx pc.n (Nat.sub pc.len 1) pc.y z dz pc.wsNoX cont st) with
        | none => rw [h1] at hok; dsimp only at hok; cases hok
        | some st1 => rw [h1] at hok; dsimp only at hok; exact ⟨st1, rfl, hok⟩
      obtain ⟨st1, hs1, hrest1⟩ := hs1_ex
      have h00_res : ValidTree r st1.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet wsNoXY)) → False := by
        cases hk0 : pc.kill00 with
        | true =>
          rw [hk0] at hs1; dsimp only at hs1; cases hs1
          rcases h00t hk0 with hszgt | hkill
          · exact ⟨hvt, size_excluded hinvXY hz_lt hfreshXY (by omega)⟩
          · exact ⟨hvt, fun k _ plan => hkill (toW z) k plan⟩
        | false =>
          rw [hk0] at hs1; dsimp only at hs1
          obtain ⟨hle00, hmissXY⟩ := h00f hk0
          cases hr1 : Nat.beq (Nat.land dz pc.missXY) pc.missXY with
          | false =>
            rw [hr1] at hs1; dsimp only at hs1; cases hs1
            exact ⟨hvt, fun k _ plan => r1_miss_excluded hs hinvXY hz_lt hfreshXY hmissXY hr1 k plan⟩
          | true =>
            rw [hr1] at hs1; dsimp only at hs1
            unfold checkSurv00 at hs1; dsimp only at hs1
            have hlen_eq : Nat.sub pc.len 1 = wsNoXY.length + 1 := by change pc.len - 1 = wsNoXY.length + 1; omega
            rw [hlen_eq] at hs1
            exact checkSurvC_sound hs hne_gh hinvXY (onceMore3All_spec hinvXY) hz_lt hfreshXY (by omega) hcont hvt hs1
      have hrest_res : ValidTree r st'.1 ∧
          (∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.wsNoY)) → False) ∧
          (∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.wsNoX)) → False) ∧
          (∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.ws)) → False) := by
        cases hf01 : pc.fit01 with
        | false =>
          rw [hf01] at hrest1; dsimp only at hrest1; cases hrest1
          have hble_f : Nat.ble pc.len (Nat.add pc.n 2) = false := hfit01.symm.trans hf01
          have hgt01 : pc.n + 2 < pc.len := Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hble_f; exact Bool.noConfusion hble_f)
          exact ⟨h00_res.1,
            size_excluded hinvY hz_lt hfreshY (by omega),
            size_excluded hinvX hz_lt hfreshX (by omega),
            size_excluded hinv hz_lt hfresh (by omega)⟩
        | true =>
          rw [hf01] at hrest1; dsimp only at hrest1
          have hble_t : Nat.ble pc.len (Nat.add pc.n 2) = true := hfit01.symm.trans hf01
          have hle01 : pc.len ≤ pc.n + 2 := Nat.le_of_ble_eq_true hble_t
          obtain ⟨h3X, h3Y⟩ := homXY_len hle01
          have hs2_ex : ∃ st2,
              (match Nat.beq (Nat.land dz pc.missY) pc.missY with
              | false => some st1
              | true => checkSurvC ctx pc.n pc.len pc.oy pc.my pc.ty z dz pc.wsNoY cont st1) = some st2 ∧
              (match (match Nat.beq (Nat.land dz pc.missX) pc.missX with
                | false => some st2
                | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2) with
              | none => none
              | some st3 =>
                match pc.fit11 with
                | false => some st3
                | true => checkSurvC ctx pc.n (Nat.add pc.len 1) pc.c1W pc.c2W pc.c3W z dz pc.ws cont st3) = some st' := by
            cases h2 : (match Nat.beq (Nat.land dz pc.missY) pc.missY with
              | false => some st1
              | true => checkSurvC ctx pc.n pc.len pc.oy pc.my pc.ty z dz pc.wsNoY cont st1) with
            | none => rw [h2] at hrest1; dsimp only at hrest1; cases hrest1
            | some st2 => rw [h2] at hrest1; dsimp only at hrest1; exact ⟨st2, rfl, hrest1⟩
          obtain ⟨st2, hs2, hrest2⟩ := hs2_ex
          have h10_res : ValidTree r st2.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.wsNoY)) → False := by
            cases hr1 : Nat.beq (Nat.land dz pc.missY) pc.missY with
            | false =>
              rw [hr1] at hs2; dsimp only at hs2; cases hs2
              exact ⟨h00_res.1, fun k _ plan => r1_miss_excluded hs hinvY hz_lt hfreshY hmissY hr1 k plan⟩
            | true =>
              rw [hr1] at hs2; dsimp only at hs2
              rw [← hlenY] at hs2
              exact checkSurvC_sound hs hne_gh hinvY h3Y hz_lt hfreshY (by omega) hcont h00_res.1 hs2
          have hs3_ex : ∃ st3,
              (match Nat.beq (Nat.land dz pc.missX) pc.missX with
              | false => some st2
              | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2) = some st3 ∧
              (match pc.fit11 with
              | false => some st3
              | true => checkSurvC ctx pc.n (Nat.add pc.len 1) pc.c1W pc.c2W pc.c3W z dz pc.ws cont st3) = some st' := by
            cases h3 : (match Nat.beq (Nat.land dz pc.missX) pc.missX with
              | false => some st2
              | true => checkSurvC ctx pc.n pc.len pc.ox pc.mx pc.tx z dz pc.wsNoX cont st2) with
            | none => rw [h3] at hrest2; dsimp only at hrest2; cases hrest2
            | some st3 => rw [h3] at hrest2; dsimp only at hrest2; exact ⟨st3, rfl, hrest2⟩
          obtain ⟨st3, hs3, hs4⟩ := hs3_ex
          have h01_res : ValidTree r st3.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.wsNoX)) → False := by
            cases hr1 : Nat.beq (Nat.land dz pc.missX) pc.missX with
            | false =>
              rw [hr1] at hs3; dsimp only at hs3; cases hs3
              exact ⟨h10_res.1, fun k _ plan => r1_miss_excluded hs hinvX hz_lt hfreshX hmissX hr1 k plan⟩
            | true =>
              rw [hr1] at hs3; dsimp only at hs3
              rw [← hlenX] at hs3
              exact checkSurvC_sound hs hne_gh hinvX h3X hz_lt hfreshX (by omega) hcont h10_res.1 hs3
          have h11_res : ValidTree r st'.1 ∧ ∀ k, k ≤ pc.n → Plan {toW r.g, toW r.h} k (insert (toW z) (toWSet pc.ws)) → False := by
            cases hf11 : pc.fit11 with
            | false =>
              rw [hf11] at hs4; dsimp only at hs4; cases hs4
              have hble_f : Nat.ble (Nat.add pc.len 1) (Nat.add pc.n 2) = false := hfit11.symm.trans hf11
              have hgt11 : pc.n + 2 < pc.len + 1 := Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hble_f; exact Bool.noConfusion hble_f)
              exact ⟨h01_res.1, size_excluded hinv hz_lt hfresh (by omega)⟩
            | true =>
              rw [hf11] at hs4; dsimp only at hs4
              have hble_t : Nat.ble (Nat.add pc.len 1) (Nat.add pc.n 2) = true := hfit11.symm.trans hf11
              have hle11 : pc.len + 1 ≤ pc.n + 2 := Nat.le_of_ble_eq_true hble_t
              rw [← hlen] at hs4
              exact checkSurvC_sound hs hne_gh hinv h3W hz_lt hfresh (by omega) hcont h01_res.1 hs4
          exact ⟨h11_res.1, h10_res.2, h01_res.2, h11_res.2⟩
      refine ⟨hrest_res.1, fun _ _ U hU k hk plan => ?_⟩
      have hwx_ne_wy : toW x ≠ toW pc.y := fun e => hxy (toW_inj hx_lt hy_lt e)
      have hsetX : toWSet pc.wsNoX = (toWSet pc.ws).erase (toW x) := by
        ext w; simp only [mem_toWSet_iff hinvX, Finset.mem_erase, mem_toWSet_iff hinv]
        rw [hnoX]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨hpw, hpne⟩ := ((dropOneW_nodup (x := x) pc.ws hinv.2).2 p).mp hp
          exact ⟨fun e => hpne (toW_inj (hinv.1 p hpw).1 hx_lt e), p, hpw, rfl⟩
        · rintro ⟨hne, p, hpw, rfl⟩
          exact ⟨p, ((dropOneW_nodup (x := x) pc.ws hinv.2).2 p).mpr ⟨hpw, fun e => hne (congrArg toW e)⟩, rfl⟩
      have hsetY : toWSet pc.wsNoY = (toWSet pc.ws).erase (toW pc.y) := by
        ext w; simp only [mem_toWSet_iff hinvY, Finset.mem_erase, mem_toWSet_iff hinv]
        rw [hnoY]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨hpw, hpne⟩ := ((dropOneW_nodup (x := pc.y) pc.ws hinv.2).2 p).mp hp
          exact ⟨fun e => hpne (toW_inj (hinv.1 p hpw).1 hy_lt e), p, hpw, rfl⟩
        · rintro ⟨hne, p, hpw, rfl⟩
          exact ⟨p, ((dropOneW_nodup (x := pc.y) pc.ws hinv.2).2 p).mpr ⟨hpw, fun e => hne (congrArg toW e)⟩, rfl⟩
      have hsetXY : toWSet wsNoXY = ((toWSet pc.ws).erase (toW x)).erase (toW pc.y) := by
        ext w; simp only [wsNoXY, mem_toWSet_iff hinvXY, Finset.mem_erase, ← hsetX, mem_toWSet_iff hinvX]
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨hpw, hpne⟩ := ((dropOneW_nodup (x := pc.y) pc.wsNoX hinvX.2).2 p).mp hp
          exact ⟨fun e => hpne (toW_inj (hinvX.1 p hpw).1 hy_lt e), p, hpw, rfl⟩
        · rintro ⟨hne, p, hpw, rfl⟩
          exact ⟨p, ((dropOneW_nodup (x := pc.y) pc.wsNoX hinvX.2).2 p).mpr ⟨hpw, fun e => hne (congrArg toW e)⟩, rfl⟩
      by_cases hxU : toW x ∈ U <;> by_cases hyU : toW pc.y ∈ U
      · have heq : U = toWSet pc.ws := by rw [hU, Finset.insert_eq_of_mem hyU, Finset.insert_eq_of_mem hxU]
        exact hrest_res.2.2.2 k hk (heq ▸ plan)
      · have heq : U = toWSet pc.wsNoY := by
          rw [hsetY, hU]; ext w; simp only [Finset.mem_erase, Finset.mem_insert]; grind
        exact hrest_res.2.1 k hk (heq ▸ plan)
      · have heq : U = toWSet pc.wsNoX := by
          rw [hsetX, hU]; ext w; simp only [Finset.mem_erase, Finset.mem_insert]; grind
        exact hrest_res.2.2.1 k hk (heq ▸ plan)
      · have heq : U = toWSet wsNoXY := by
          rw [hsetXY, hU]; ext w; simp only [Finset.mem_erase, Finset.mem_insert]; grind
        exact h00_res.2 k hk (heq ▸ plan)
def LeaveOneEntry (ctx : Ctx) (ws : List (Nat × Nat)) (needOM : Bool)
    (e : Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat)) : Prop :=
  let (x, dx, ox, mx, tx, missX, wsNoX) := e
  (x, dx) ∈ ws ∧
  wsNoX = dropOneW x ws ∧
  (needOM = true → OnceMore3Inv ox mx tx wsNoX ctx.mm) ∧
  (∀ k, missX.testBit k = true → ctx.want.testBit k = true ∧ ∀ q ∈ wsNoX, q.2.testBit k = false)
theorem prepLeaveOne_spec {ctx : Ctx} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws)
    {c1W c2W c3W : Nat} (h3W : OnceMore3Inv c1W c2W c3W ws ctx.mm) (needOM : Bool) :
    ∀ sub : List (Nat × Nat), (∀ p ∈ sub, p ∈ ws) →
      let lo := prepLeaveOne (Nat.land (Nat.sub c1W c2W) ctx.want) needOM ws sub
      lo.map Prod.fst = sub.map Prod.fst ∧
      ∀ e ∈ lo, LeaveOneEntry ctx ws needOM e
  | [], _ => by simp [prepLeaveOne]
  | (x, dx) :: rest, hsub => by
    have hx_mem : (x, dx) ∈ ws := hsub (x, dx) List.mem_cons_self
    have ih := prepLeaveOne_spec hinv h3W needOM rest (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
    have homW := h3W.toOnceMore
    unfold prepLeaveOne
    refine ⟨by dsimp only; simp only [List.map_cons, ih.1], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨hx_mem, rfl, ?_, ?_⟩
      · intro htr; rw [htr]; exact onceMore3All_spec (dropOneW_inv hinv)
      · intro k hk
        simp only [nland_eq, Nat.testBit_and, testBit_sub_of_sub homW.1, Bool.and_eq_true, Bool.not_eq_true'] at hk
        obtain ⟨⟨⟨ho1, hm0⟩, hwk⟩, hdxk⟩ := hk
        refine ⟨hwk, fun q hq => ?_⟩
        obtain ⟨hqw, hqne⟩ := ((dropOneW_nodup (x := x) ws hinv.2).2 q).mp hq
        cases hq2 : q.2.testBit k with
        | false => rfl
        | true =>
          obtain ⟨p, hp, _, huniq⟩ := (homW.2.2.2 k).mp ⟨ho1, hm0⟩
          have h1 : x = p.1 := huniq (x, dx) hx_mem hdxk
          have h2 : q.1 = p.1 := huniq q hqw hq2
          exact absurd (h2.trans h1.symm) hqne
    · exact ih.2 e he
theorem branchJD_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) {wpack wones wlow whigh n len : Nat} {fit00 fit01 fit11 : Bool}
    {c1W c2W c3W x dx ox mx tx missX : Nat}
    {ws wsNoX : List (Nat × Nat)} (hinv : WsInv ctx ws) (hlen : ws.length = len)
    (hpk : (wpack, wones, wlow, whigh) = packWs 0 0 0 0 ws)
    (hf00 : fit00 = Nat.ble (Nat.sub len 1) (Nat.add n 2))
    (hf01 : fit01 = Nat.ble len (Nat.add n 2))
    (hf11 : fit11 = Nat.ble (Nat.add len 1) (Nat.add n 2))
    (h3W : OnceMore3Inv c1W c2W c3W ws ctx.mm)
    (hx_ent : LeaveOneEntry ctx ws fit01 (x, dx, ox, mx, tx, missX, wsNoX))
    {cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState}
    (hcont : ∀ len' c1 c2 c3 ys st st',
      WsInv ctx ys → ys.length = len' → OnceMore3Inv c1 c2 c3 ys ctx.mm → ValidTree r st.1 →
      cont len' c1 c2 c3 ys st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (toWSet ys) → False) :
    ∀ (restJ : List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat))) (st st' : DState),
      (∀ e ∈ restJ, LeaveOneEntry ctx ws fit01 e ∧ e.1 ≠ x) →
      ValidTree r st.1 →
      branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x
        (Nat.lor (Nat.sub ctx.mm c1W) (Nat.land (Nat.sub c1W c2W) dx))
        (Nat.lor (Nat.sub c1W c2W) (Nat.land (Nat.sub c2W c3W) dx))
        ox mx tx missX ws wsNoX cont restJ st = some st' →
      ValidTree r st'.1 ∧
      ∀ y ∈ restJ.map Prod.fst, ∀ (d : Fin 4) (U : Finset Word),
        toWSet ws = insert (toW x) (insert (toW y) U) →
        op d (toW x) (toW y) ≠ 0 → op d (toW x) (toW y) ∉ toWSet ws →
        ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (op d (toW x) (toW y)) U) → False
  | [], st, st', _, hvt, hok => by
    simp only [branchJD, Option.some.injEq] at hok; subst hok
    exact ⟨hvt, fun _ hy => by cases hy⟩
  | (y, dy, oy, my, ty, missY, wsNoY) :: restJ, st, st', hrest, hvt, hok => by
    obtain ⟨hy_ent, hyx⟩ := hrest (y, dy, oy, my, ty, missY, wsNoY) List.mem_cons_self
    have hinvX : WsInv ctx wsNoX := hx_ent.2.1 ▸ dropOneW_inv hinv
    let wsNoXY := dropOneW y wsNoX
    have hinvXY : WsInv ctx wsNoXY := dropOneW_inv hinvX
    have hx_lt : x < 2 ^ 64 := (hinv.1 (x, dx) hx_ent.1).1
    have hy_lt : y < 2 ^ 64 := (hinv.1 (y, dy) hy_ent.1).1
    have hlenX : wsNoX.length + 1 = len := by rw [hx_ent.2.1, ← hlen]; exact dropOneW_length hinv.2 ⟨(x, dx), hx_ent.1, rfl⟩
    have hy_in_X : ∃ p ∈ wsNoX, p.1 = y :=
      ⟨(y, dy), by rw [hx_ent.2.1, (dropOneW_nodup ws hinv.2).2]; exact ⟨hy_ent.1, hyx⟩, rfl⟩
    have hlenXY : wsNoXY.length + 1 = wsNoX.length := dropOneW_length hinvX.2 hy_in_X
    have h3xy := onceMore3All_spec hinvXY
    have hmem_xy : ∀ u, u ∈ wsNoXY ↔ u ∈ ws ∧ u.1 ≠ x ∧ u.1 ≠ y := by
      intro u
      have h1 := (dropOneW_nodup (x := y) wsNoX hinvX.2).2 u
      have h2 := (dropOneW_nodup (x := x) ws hinv.2).2 u
      change u ∈ dropOneW y wsNoX ↔ u ∈ ws ∧ u.1 ≠ x ∧ u.1 ≠ y
      rw [h1, hx_ent.2.1, h2]
      tauto
    have heq_sub : eqPairVal (Nat.sub ctx.mm c1W) (Nat.sub c1W c2W) (Nat.sub c2W c3W) dx dy =
        Nat.sub ctx.mm (onceMore3All 0 0 0 wsNoXY).1 := by
      apply Nat.eq_of_testBit_eq; intro k
      have hbit := eqPairVal_bit hinv.2 h3W (px := (x, dx)) (py := (y, dy)) hx_ent.1 hy_ent.1 (Ne.symm hyx) k
      have hsub_xy := h3xy.toOnceMore.2.1
      have h1_xy := h3xy.toOnceMore.2.2.1 k
      rw [Bool.eq_iff_iff, hbit, testBit_sub_of_sub hsub_xy, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨hmk, hzero⟩
        refine ⟨hmk, ?_⟩
        cases ho : (onceMore3All 0 0 0 wsNoXY).1.testBit k with
        | false => rfl
        | true =>
          obtain ⟨u, hu, huk⟩ := h1_xy.mp ho
          obtain ⟨huw, hux, huy⟩ := (hmem_xy u).mp hu
          rw [hzero u huw hux huy] at huk; exact Bool.noConfusion huk
      · rintro ⟨hmk, ho0⟩
        refine ⟨hmk, fun u huw hux huy => ?_⟩
        cases huk : u.2.testBit k with
        | false => rfl
        | true =>
          have := h1_xy.mpr ⟨u, (hmem_xy u).mpr ⟨huw, hux, huy⟩, huk⟩
          rw [ho0] at this; exact Bool.noConfusion this
    unfold branchJD at hok; dsimp only at hok
    let eqXY := match fit00 with
      | false => 0
      | true => Nat.lor (Nat.lor (Nat.sub ctx.mm c1W) (Nat.land (Nat.sub c1W c2W) dx))
          (Nat.land (Nat.lor (Nat.sub c1W c2W) (Nat.land (Nat.sub c2W c3W) dx)) dy)
    let kill00 := match fit00 with | false => true | true => matrixTriple ctx eqXY
    have hkill00_t : kill00 = true → len - 1 > n + 2 ∨ ∀ (z : Word) (k : Nat), Plan {toW r.g, toW r.h} k (insert z (toWSet wsNoXY)) → False := by
      intro hk
      cases hf : fit00 with
      | false =>
        left
        have hf' : Nat.ble (len - 1) (n + 2) = false := hf00.symm.trans hf
        exact Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hf'; exact Bool.noConfusion hf')
      | true =>
        right
        have hmt : matrixTriple ctx (eqPairVal (Nat.sub ctx.mm c1W) (Nat.sub c1W c2W) (Nat.sub c2W c3W) dx dy) = true := by
          simpa [kill00, eqXY, eqPairVal, hf] using hk
        rw [heq_sub] at hmt
        exact kill00_sound hs hinvXY h3xy.toOnceMore hmt
    cases hany : (match kill00 with | false => true | true => fit01) with
    | false =>
      rw [hany] at hok; dsimp only at hok
      have hk_true : kill00 = true := by cases hk : kill00 <;> simp_all
      have hlen_gt : len > n + 2 := by
        have hble : Nat.ble len (n + 2) = false := by
          have : fit01 = false := by simpa [hk_true] using hany
          exact hf01.symm.trans this
        exact Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hble; exact Bool.noConfusion hble)
      obtain ⟨hvt', htail⟩ := branchJD_sound hs hne_gh hinv hlen hpk hf00 hf01 hf11 h3W hx_ent hcont restJ st st'
        (fun e he => hrest e (List.mem_cons_of_mem _ he)) hvt hok
      refine ⟨hvt', fun y' hy' d U hU hznz hznot k hk plan => ?_⟩
      rcases List.mem_cons.mp hy' with hyeq | hy'
      · rw [hyeq] at hU hznz hznot plan
        have hsetXY : toWSet wsNoXY = ((toWSet ws).erase (toW x)).erase (toW y) := by
          ext w; simp only [wsNoXY, mem_toWSet_iff hinvXY, Finset.mem_erase, mem_toWSet_iff hinv]
          constructor
          · rintro ⟨p, hp, rfl⟩
            obtain ⟨hpw, hpx, hpy⟩ := (hmem_xy p).mp hp
            exact ⟨fun e => hpy (toW_inj (hinv.1 p hpw).1 hy_lt e), fun e => hpx (toW_inj (hinv.1 p hpw).1 hx_lt e), p, hpw, rfl⟩
          · rintro ⟨hpy, hpx, p, hpw, rfl⟩
            exact ⟨p, (hmem_xy p).mpr ⟨hpw, fun e => hpx (congrArg toW e), fun e => hpy (congrArg toW e)⟩, rfl⟩
        by_cases hboth : toW x ∉ U ∧ toW y ∉ U
        · have heq : U = toWSet wsNoXY := by
            rw [hsetXY, hU]; ext w; simp only [Finset.mem_erase, Finset.mem_insert]
            have hne : toW x ≠ toW y := fun e => hyx (toW_inj hy_lt hx_lt e.symm)
            grind
          rcases hkill00_t hk_true with hgt00 | hkill
          · have hsz := planSize plan
            have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
            have hzU : op d (toW x) (toW y) ∉ U := fun hm => hznot (by rw [hU]; simp [hm])
            rw [Finset.card_insert_of_notMem hzU, heq, toWSet_card hinvXY] at hsz
            omega
          · exact hkill _ k (heq ▸ plan)
        · have hsz := planSize plan
          have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
          have hzU : op d (toW x) (toW y) ∉ U := fun hm => hznot (by rw [hU]; simp [hm])
          rw [Finset.card_insert_of_notMem hzU] at hsz
          have hcard : (toWSet ws).card ≤ U.card + 1 := by
            rw [hU]
            by_cases hxU : toW x ∈ U
            · rw [Finset.insert_comm, Finset.insert_eq_of_mem hxU]
              exact Finset.card_insert_le _ _
            · have hyU : toW y ∈ U := by tauto
              have hyU' : toW (y, dy, oy, my, ty, missY, wsNoY).1 ∈ U := hyU
              rw [Finset.insert_eq_of_mem hyU']
              exact Finset.card_insert_le _ _
          rw [toWSet_card hinv, hlen] at hcard
          omega
      · exact htail y' hy' d U hU hznz hznot k hk plan
    | true =>
      rw [hany] at hok; dsimp only at hok
      let missXY := match kill00 with | true => 0 | false => Nat.land eqXY ctx.want
      let pc : PairCtx := ⟨wpack, wones, wlow, whigh, n, len, fit01, fit11, c1W, c2W, c3W, ox, mx, tx, missX, oy, my, ty, missY, y, missXY, ws, wsNoX, wsNoY, kill00⟩
      have hpc : PairCtxValid r ctx pc x := by
        refine ⟨hpk, hf01, hf11, hinv, hlen, h3W, ⟨(x, dx), hx_ent.1, rfl⟩, ⟨(y, dy), hy_ent.1, rfl⟩, Ne.symm hyx,
          hx_ent.2.1, hy_ent.2.1, ?_, ?_, hkill00_t, hx_ent.2.2.2, hy_ent.2.2.2⟩
        · intro hle
          have htr : fit01 = true := hf01.trans (Nat.ble_eq_true_of_le hle)
          exact ⟨hx_ent.2.2.1 htr, hy_ent.2.2.1 htr⟩
        · intro hkf
          change kill00 = false at hkf
          have hf00t : fit00 = true := by cases hf : fit00 <;> simp_all [kill00]
          have hle00 : len - 1 ≤ n + 2 := Nat.le_of_ble_eq_true (hf00.symm.trans hf00t)
          refine ⟨hle00, fun k hk => ?_⟩
          change missXY.testBit k = true at hk
          have hmeq : missXY = Nat.land (eqPairVal (Nat.sub ctx.mm c1W) (Nat.sub c1W c2W) (Nat.sub c2W c3W) dx dy) ctx.want := by
            dsimp only [missXY, eqXY, eqPairVal]; rw [hkf, hf00t]
          rw [hmeq, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk
          obtain ⟨heqk, hwk⟩ := hk
          have hzero := ((eqPairVal_bit hinv.2 h3W (px := (x, dx)) (py := (y, dy)) hx_ent.1 hy_ent.1 (Ne.symm hyx) k).mp heqk).2
          refine ⟨hwk, fun q hq => ?_⟩
          obtain ⟨hqw, hqx, hqy⟩ := (hmem_xy q).mp hq
          exact hzero q hqw hqx hqy
      let ab := Nat.land x y
      have run_ex : ∃ st1 st2 st3 st4,
          checkZ ctx pc ab cont st = some st1 ∧
          checkZ ctx pc (Nat.sub x ab) cont st1 = some st2 ∧
          checkZ ctx pc (Nat.sub y ab) cont st2 = some st3 ∧
          checkZ ctx pc (Nat.lor x y) cont st3 = some st4 ∧
          branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x
            (Nat.lor (Nat.sub ctx.mm c1W) (Nat.land (Nat.sub c1W c2W) dx))
            (Nat.lor (Nat.sub c1W c2W) (Nat.land (Nat.sub c2W c3W) dx))
            ox mx tx missX ws wsNoX cont restJ st4 = some st' := by
        cases h1 : checkZ ctx pc ab cont st with | none => rw [h1] at hok; dsimp only at hok; cases hok | some st1 =>
        rw [h1] at hok; dsimp only at hok
        cases h2 : checkZ ctx pc (Nat.sub x ab) cont st1 with | none => rw [h2] at hok; dsimp only at hok; cases hok | some st2 =>
        rw [h2] at hok; dsimp only at hok
        cases h3 : checkZ ctx pc (Nat.sub y ab) cont st2 with | none => rw [h3] at hok; dsimp only at hok; cases hok | some st3 =>
        rw [h3] at hok; dsimp only at hok
        cases h4 : checkZ ctx pc (Nat.lor x y) cont st3 with | none => rw [h4] at hok; dsimp only at hok; cases hok | some st4 =>
        rw [h4] at hok; dsimp only at hok
        exact ⟨st1, st2, st3, st4, rfl, h2, h3, h4, hok⟩
      obtain ⟨st1, st2, st3, st4, hc0, hc1, hc2, hc3, htail_ok⟩ := run_ex
      have r0 := checkZ_sound hs hne_gh hpc (opN_lt (d := 0) hx_lt hy_lt) hcont hvt hc0
      have r1 := checkZ_sound hs hne_gh hpc (opN_lt (d := 1) hx_lt hy_lt) hcont r0.1 hc1
      have r2 := checkZ_sound hs hne_gh hpc (opN_lt (d := 2) hx_lt hy_lt) hcont r1.1 hc2
      have r3 := checkZ_sound hs hne_gh hpc (opN_lt (d := 3) hx_lt hy_lt) hcont r2.1 hc3
      obtain ⟨hvt', htail⟩ := branchJD_sound hs hne_gh hinv hlen hpk hf00 hf01 hf11 h3W hx_ent hcont restJ st4 st'
        (fun e he => hrest e (List.mem_cons_of_mem _ he)) r3.1 htail_ok
      refine ⟨hvt', fun y' hy' d U hU hznz hznot k hk plan => ?_⟩
      rcases List.mem_cons.mp hy' with hyeq | hy'
      · rw [hyeq] at hU hznz hznot plan
        have hop : op d (toW x) (toW y) = toW (opN d.val x y) := (opN_toW d hx_lt hy_lt).symm
        have hnz : opN d.val x y ≠ 0 := fun e => hznz (by rw [hop, e]; rfl)
        rw [hop] at hznot plan
        fin_cases d
        · exact r0.2 hnz hznot U hU k hk plan
        · exact r1.2 hnz hznot U hU k hk plan
        · exact r2.2 hnz hznot U hU k hk plan
        · exact r3.2 hnz hznot U hU k hk plan
      · exact htail y' hy' d U hU hznz hznot k hk plan
theorem branchID_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) {wpack wones wlow whigh n len : Nat} {fit00 fit01 fit11 : Bool}
    {c1W c2W c3W : Nat} {ws : List (Nat × Nat)} (hinv : WsInv ctx ws) (hlen : ws.length = len)
    (hpk : (wpack, wones, wlow, whigh) = packWs 0 0 0 0 ws)
    (hf00 : fit00 = Nat.ble (Nat.sub len 1) (Nat.add n 2))
    (hf01 : fit01 = Nat.ble len (Nat.add n 2))
    (hf11 : fit11 = Nat.ble (Nat.add len 1) (Nat.add n 2))
    (h3W : OnceMore3Inv c1W c2W c3W ws ctx.mm)
    {cont : Nat → Nat → Nat → Nat → List (Nat × Nat) → DState → Option DState}
    (hcont : ∀ len' c1 c2 c3 ys st st',
      WsInv ctx ys → ys.length = len' → OnceMore3Inv c1 c2 c3 ys ctx.mm → ValidTree r st.1 →
      cont len' c1 c2 c3 ys st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (toWSet ys) → False) :
    ∀ (lo : List (Nat × Nat × Nat × Nat × Nat × Nat × List (Nat × Nat))) (st st' : DState),
      (lo.map Prod.fst).Nodup →
      (∀ e ∈ lo, LeaveOneEntry ctx ws fit01 e) →
      ValidTree r st.1 →
      branchID ctx wpack wones wlow whigh n len fit00 fit01 fit11
        (Nat.sub ctx.mm c1W) (Nat.sub c1W c2W) (Nat.sub c2W c3W) c1W c2W c3W ws cont lo st = some st' →
      ValidTree r st'.1 ∧
      ∀ x y, x ∈ lo.map Prod.fst → y ∈ lo.map Prod.fst → x ≠ y →
        ∀ (d : Fin 4) (U : Finset Word),
          toWSet ws = insert (toW x) (insert (toW y) U) →
          op d (toW x) (toW y) ≠ 0 → op d (toW x) (toW y) ∉ toWSet ws →
          ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (op d (toW x) (toW y)) U) → False
  | [], st, st', _, _, hvt, hok => by
    simp only [branchID, Option.some.injEq] at hok; subst hok
    exact ⟨hvt, fun _ _ hx => by cases hx⟩
  | (x, dx, ox, mx, tx, missX, wsNoX) :: restI, st, st', hnd, hent, hvt, hok => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold branchID at hok; dsimp only at hok
    cases hj : branchJD ctx wpack wones wlow whigh n len fit00 fit01 fit11 c1W c2W c3W x
        (Nat.lor (Nat.sub ctx.mm c1W) (Nat.land (Nat.sub c1W c2W) dx))
        (Nat.lor (Nat.sub c1W c2W) (Nat.land (Nat.sub c2W c3W) dx))
        ox mx tx missX ws wsNoX cont restI st with
    | none => rw [hj] at hok; dsimp only at hok; cases hok
    | some st1 =>
      rw [hj] at hok; dsimp only at hok
      have hrest : ∀ e ∈ restI, LeaveOneEntry ctx ws fit01 e ∧ e.1 ≠ x := by
        intro e he
        refine ⟨hent e (List.mem_cons_of_mem _ he), fun eq => hnd.1 (List.mem_map.mpr ⟨e, he, eq⟩)⟩
      obtain ⟨hvt1, hcur⟩ := branchJD_sound hs hne_gh hinv hlen hpk hf00 hf01 hf11 h3W
        (hent _ List.mem_cons_self) hcont restI st st1 hrest hvt hj
      obtain ⟨hvt', htail⟩ := branchID_sound hs hne_gh hinv hlen hpk hf00 hf01 hf11 h3W hcont restI st1 st' hnd.2
        (fun e he => hent e (List.mem_cons_of_mem _ he)) hvt1 hok
      refine ⟨hvt', fun a b ha hb hab d U hU hznz hznot k hk plan => ?_⟩
      simp only [List.map_cons, List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hcur b hb d U hU hznz hznot k hk plan
      · have hU' : toWSet ws = insert (toW b) (insert (toW a) U) := by rw [Finset.insert_comm, ← hU]
        have hcomm := opComm d (toW a) (toW b)
        exact hcur a ha (swapOp d) U hU' (hcomm.symm ▸ hznz) (hcomm.symm ▸ hznot) k hk (hcomm.symm ▸ plan)
      · exact htail a b ha hb hab d U hU hznz hznot k hk plan
theorem stepExclude_of_branchID {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0) {n : Nat}
    {ws : List (Nat × Nat)} (hinv : WsInv ctx ws)
    (hstop : (match memW ctx.g ws with | true => memW ctx.h ws | false => false) = false)
    (hbr : ∀ x y, x ∈ ws.map Prod.fst → y ∈ ws.map Prod.fst → x ≠ y →
      ∀ (d : Fin 4) (U : Finset Word),
        toWSet ws = insert (toW x) (insert (toW y) U) →
        op d (toW x) (toW y) ≠ 0 → op d (toW x) (toW y) ∉ toWSet ws →
        ∀ k, k ≤ n → Plan {toW r.g, toW r.h} k (insert (op d (toW x) (toW y)) U) → False) :
    ∀ k, k ≤ n + 1 → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
  intro k hk plan
  have hgood : ∀ v ∈ ({toW r.g, toW r.h} : Finset Word), v ≠ 0 := by
    intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv
    · exact fun e => hgnz (toW_inj hs.hg (by decide) e)
    · obtain rfl := Finset.mem_singleton.mp hv; exact fun e => hhnz (toW_inj hs.hh (by decide) e)
  generalize hS : toWSet ws = S at plan
  cases plan with
  | stop =>
    have hg_in : toW r.g ∈ toWSet ws := by rw [hS]; simp
    have hh_in : toW r.h ∈ toWSet ws := by rw [hS]; simp
    obtain ⟨pg, hpg, heqg⟩ := (mem_toWSet_iff hinv).mp hg_in
    obtain ⟨ph, hph, heqh⟩ := (mem_toWSet_iff hinv).mp hh_in
    have hmg : memW ctx.g ws = true := (memW_iff ws).mpr ⟨pg, hpg, hs.g_eq ▸ toW_inj (hinv.1 pg hpg).1 hs.hg heqg⟩
    have hmh : memW ctx.h ws = true := (memW_iff ws).mpr ⟨ph, hph, hs.h_eq ▸ toW_inj (hinv.1 ph hph).1 hs.hh heqh⟩
    rw [hmg, hmh] at hstop; exact Bool.noConfusion hstop
  | @step k' U a b d _ _ hab hfresh tail =>
    have ha_in : a ∈ toWSet ws := by rw [hS]; simp
    have hb_in : b ∈ toWSet ws := by rw [hS]; simp
    obtain ⟨pa, hpa, rfl⟩ := (mem_toWSet_iff hinv).mp ha_in
    obtain ⟨pb, hpb, rfl⟩ := (mem_toWSet_iff hinv).mp hb_in
    have hne : pa.1 ≠ pb.1 := fun e => hab (congrArg toW e)
    have hznz : op d (toW pa.1) (toW pb.1) ≠ 0 := planProper hgood tail _ (Finset.mem_insert_self ..)
    have hznot : op d (toW pa.1) (toW pb.1) ∉ toWSet ws := by rw [hS]; exact hfresh
    exact hbr pa.1 pb.1 (List.mem_map.mpr ⟨pa, hpa, rfl⟩) (List.mem_map.mpr ⟨pb, hpb, rfl⟩) hne
      d U hS hznz hznot k' (by omega) tail
theorem checkNode_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c) :
    ∀ (fuel len c1 c2 c3 : Nat) (ws : List (Nat × Nat)) (st st' : DState),
      WsInv ctx ws → ws.length = len → OnceMore3Inv c1 c2 c3 ws ctx.mm → ValidTree r st.1 →
      checkNode ctx fuel len c1 c2 c3 ws st = some st' →
      ValidTree r st'.1 ∧ ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet ws) → False
  | fuel, len, c1, c2, c3, ws, (tree, nextId, stream), st', hinv, hlen, h3, hvt, hok => by
    unfold checkNode at hok
    cases stream with
    | nil => simp at hok
    | cons hint rest =>
      cases hh0 : Nat.beq hint 0 with
      | true =>
        simp only [hh0] at hok
        cases hreach : (match memW ctx.g ws with | true => memW ctx.h ws | false => false) with
        | true => simp [hreach] at hok
        | false =>
          simp only [hreach] at hok
          cases fuel with
          | zero =>
            simp only [Option.some.injEq] at hok; subst hok
            have hex : ∀ k, k ≤ 0 → Plan {toW r.g, toW r.h} k (toWSet ws) → False := by
              intro k hk plan
              have hk0 : k = 0 := by omega
              subst hk0
              generalize hS : toWSet ws = S at plan
              cases plan
              have hg_in : toW r.g ∈ toWSet ws := by rw [hS]; simp
              have hh_in : toW r.h ∈ toWSet ws := by rw [hS]; simp
              obtain ⟨pg, hpg, heqg⟩ := (mem_toWSet_iff hinv).mp hg_in
              obtain ⟨ph, hph, heqh⟩ := (mem_toWSet_iff hinv).mp hh_in
              have hmg : memW ctx.g ws = true := (memW_iff ws).mpr ⟨pg, hpg, hs.g_eq ▸ toW_inj (hinv.1 pg hpg).1 hs.hg heqg⟩
              have hmh : memW ctx.h ws = true := (memW_iff ws).mpr ⟨ph, hph, hs.h_eq ▸ toW_inj (hinv.1 ph hph).1 hs.hh heqh⟩
              rw [hmg, hmh] at hreach; exact Bool.noConfusion hreach
            have hvt' : ValidTree r (tree.set (0, sortW ws) nextId) := by
              intro idx f ws' hget k hk plan
              exact BTree_set_preserves (P := fun e : Nat × List Nat => ∀ k ≤ e.1, Plan {toW r.g, toW r.h} k (toWList e.2).toFinset → False)
                (fun k hk pl => hex k hk (toWSet_eq_of_sortW rfl ▸ pl)) tree nextId idx (f, ws')
                (fun i ⟨f0, ws0⟩ hg => hvt i f0 ws0 hg) hget k hk plan
            exact ⟨hvt', hex⟩
          | succ n =>
            dsimp only at hok
            let u1 := Nat.sub c1 c2
            let u2 := Nat.sub c2 c3
            let baseEq := Nat.sub ctx.mm c1
            let uWant := Nat.land u1 ctx.want
            let fit00 := Nat.ble (Nat.sub len 1) (Nat.add n 2)
            let fit01 := Nat.ble len (Nat.add n 2)
            let fit11 := Nat.ble (Nat.add len 1) (Nat.add n 2)
            let pk := packWs 0 0 0 0 ws
            let lo := prepLeaveOne uWant fit01 ws ws
            change (match branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n len fit00 fit01 fit11 baseEq u1 u2 c1 c2 c3 ws (checkNode ctx n) lo (tree, nextId, rest) with
              | none => none
              | some (t', nid', rest') => some (t'.set (Nat.add n 1, sortW ws) nid', Nat.add nid' 1, rest')) = some st' at hok
            cases hbr : branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n len fit00 fit01 fit11 baseEq u1 u2 c1 c2 c3 ws (checkNode ctx n) lo (tree, nextId, rest) with
            | none => rw [hbr] at hok; dsimp only at hok; cases hok
            | some res =>
              obtain ⟨t', nid', rest'⟩ := res
              rw [hbr] at hok; dsimp only at hok; cases hok
              have hlo := prepLeaveOne_spec hinv h3 fit01 ws (fun _ h => h)
              have hlo_nd : (lo.map Prod.fst).Nodup := hlo.1 ▸ hinv.2
              obtain ⟨hvt1, hall⟩ := branchID_sound hs hne_gh hinv hlen rfl rfl rfl rfl h3
                (fun len' c1' c2' c3' ys s1 s2 hi hl h3' hv hk => checkNode_sound hs hne_gh hgnz hhnz hcuts n len' c1' c2' c3' ys s1 s2 hi hl h3' hv hk)
                lo (tree, nextId, rest) (t', nid', rest') hlo_nd hlo.2 hvt hbr
              have hex := stepExclude_of_branchID hs hgnz hhnz hinv hreach
                (fun x y hx hy => hall x y (hlo.1 ▸ hx) (hlo.1 ▸ hy))
              have hvt' : ValidTree r (t'.set (Nat.add n 1, sortW ws) nid') := by
                intro idx f ws' hget k hk plan
                exact BTree_set_preserves (P := fun e : Nat × List Nat => ∀ k ≤ e.1, Plan {toW r.g, toW r.h} k (toWList e.2).toFinset → False)
                  (fun k hk pl => hex k hk (toWSet_eq_of_sortW rfl ▸ pl)) t' nid' idx (f, ws')
                  (fun i ⟨f0, ws0⟩ hg => hvt1 i f0 ws0 hg) hget k hk plan
              exact ⟨hvt', hex⟩
      | false =>
        simp only [hh0] at hok
        have hlh : checkLeafHint ctx fuel ws (tree, nextId, hint :: rest) = some st' := by
          unfold checkLeafHint; exact hok
        exact checkLeafHint_sound hs hcuts hinv hvt hlh
theorem checkSubsetsD_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c) (fuel : Nat) :
    ∀ (rest acc : List (Nat × Nat)) (len c1 c2 c3 : Nat) (st st' : DState),
      WsInv ctx (rest ++ acc) → acc.length = len → OnceMore3Inv c1 c2 c3 acc ctx.mm → ValidTree r st.1 →
      checkSubsetsD ctx fuel acc len c1 c2 c3 rest st = some st' →
      ValidTree r st'.1 ∧
      ∀ sub : List (Nat × Nat), sub.Sublist rest →
        ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet (sub ++ acc)) → False
  | [], acc, len, c1, c2, c3, st, st', hinv, hlen, h3, hvt, hok => by
    unfold checkSubsetsD at hok
    have hex_acc : ValidTree r st'.1 ∧ ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet acc) → False := by
      cases hle : Nat.ble len (Nat.add fuel 2) with
      | false =>
        simp only [hle, Option.some.injEq] at hok; subst hok
        refine ⟨hvt, fun k hk plan => ?_⟩
        have hgt : fuel + 2 < acc.length := by
          rw [hlen]; exact Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hle; exact Bool.noConfusion hle)
        have hsz := planSize plan; have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
        rw [toWSet_card (by simpa using hinv)] at hsz; omega
      | true =>
        simp only [hle] at hok
        cases hr1 : Nat.beq (Nat.land c1 ctx.want) ctx.want with
        | false =>
          simp only [hr1, Option.some.injEq] at hok; subst hok
          exact ⟨hvt, fun k _ plan => r1_excluded hs hinv h3.toOnceMore hr1 k plan⟩
        | true =>
          simp only [hr1] at hok
          cases hpr : pruneDegC ctx fuel len c1 c2 c3 acc with
          | true =>
            simp only [hpr, Option.some.injEq] at hok; subst hok
            have hle' : acc.length ≤ fuel + 2 := hlen ▸ Nat.le_of_ble_eq_true hle
            exact ⟨hvt, pruneDegC_sound hs hne_gh hinv h3 hle' (hlen ▸ hpr)⟩
          | false =>
            simp only [hpr] at hok
            exact checkNode_sound hs hne_gh hgnz hhnz hcuts fuel len c1 c2 c3 acc st st' hinv hlen h3 hvt hok
    refine ⟨hex_acc.1, fun sub hsub k hk plan => ?_⟩
    have hnil : sub = [] := List.sublist_nil.mp hsub
    subst hnil; exact hex_acc.2 k hk plan
  | (w, dw) :: rest, acc, len, c1, c2, c3, st, st', hinv, hlen, h3, hvt, hok => by
    unfold checkSubsetsD at hok
    cases h1 : checkSubsetsD ctx fuel acc len c1 c2 c3 rest st with
    | none => simp [h1] at hok
    | some st1 =>
      simp only [h1] at hok
      have hinv1 : WsInv ctx (rest ++ acc) := by
        refine ⟨fun p hp => hinv.1 p (List.mem_cons_of_mem _ hp), ?_⟩
        have := hinv.2; simp only [List.cons_append, List.map_cons, List.nodup_cons] at this; exact this.2
      have hinv2 : WsInv ctx (rest ++ (w, dw) :: acc) := by
        have hp : (rest ++ (w, dw) :: acc).Perm ((w, dw) :: rest ++ acc) := List.perm_middle
        exact ⟨fun p h => hinv.1 p (hp.subset h), (hp.map Prod.fst).nodup_iff.mpr hinv.2⟩
      have hdw_sub : ∀ k, dw.testBit k = true → ctx.mm.testBit k = true := by
        intro k hk
        have heq : dw = Nat.land (diffPairs w) ctx.mm := (hinv.1 (w, dw) List.mem_cons_self).2
        rw [heq, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
      have hfresh : ∀ q ∈ acc, q.1 ≠ w := by
        intro q hq heq
        have hnd := hinv.2; simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_map.mpr ⟨q, List.mem_append_right rest hq, heq⟩)
      have h3' := onceMore3_step h3 hdw_sub hfresh
      obtain ⟨hvt1, hex1⟩ := checkSubsetsD_sound hs hne_gh hgnz hhnz hcuts fuel rest acc len c1 c2 c3 st st1 hinv1 hlen h3 hvt h1
      obtain ⟨hvt2, hex2⟩ := checkSubsetsD_sound hs hne_gh hgnz hhnz hcuts fuel rest ((w, dw) :: acc) (Nat.add len 1)
        (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) st1 st' hinv2 (by simp [hlen]) h3' hvt1 hok
      refine ⟨hvt2, fun sub hsub k hk plan => ?_⟩
      cases hsub with
      | cons _ hsub' => exact hex1 sub hsub' k hk plan
      | cons_cons _ hsub' =>
        rename_i s'
        have heq : toWSet ((w, dw) :: s' ++ acc) = toWSet (s' ++ (w, dw) :: acc) := by
          ext v; simp only [toWSet, List.mem_toFinset, List.mem_map, List.mem_append, List.mem_cons]
          constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, by tauto, rfl⟩
        exact hex2 s' hsub' k hk (heq ▸ plan)
theorem checkSubsetsTopo_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c) (fuel : Nat) :
    ∀ (rest acc : List (Nat × Nat)) (len c1 c2 c3 : Nat) (st st' : DState),
      WsInv ctx (rest ++ acc) → acc.length = len → OnceMore3Inv c1 c2 c3 acc ctx.mm → ValidTree r st.1 →
      checkSubsetsTopo ctx fuel acc len c1 c2 c3 rest st = some st' →
      ValidTree r st'.1 ∧
      ∀ sub : List (Nat × Nat), sub.Sublist rest →
        ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet (sub ++ acc)) → False
  | [], acc, len, c1, c2, c3, st, st', hinv, hlen, h3, hvt, hok => by
    unfold checkSubsetsTopo at hok
    have hex_acc : ValidTree r st'.1 ∧ ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWSet acc) → False := by
      cases hle : Nat.ble len (Nat.add fuel 2) with
      | false =>
        simp only [hle, Option.some.injEq] at hok; subst hok
        refine ⟨hvt, fun k hk plan => ?_⟩
        have hgt : fuel + 2 < acc.length := by
          rw [hlen]; exact Nat.lt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hle; exact Bool.noConfusion hle)
        have hsz := planSize plan; have hgc : ({toW r.g, toW r.h} : Finset Word).card ≤ 2 := Finset.card_le_two
        rw [toWSet_card (by simpa using hinv)] at hsz; omega
      | true =>
        simp only [hle] at hok
        cases hr1 : Nat.beq (Nat.land c1 ctx.want) ctx.want with
        | false =>
          simp only [hr1, Option.some.injEq] at hok; subst hok
          exact ⟨hvt, fun k _ plan => r1_excluded hs hinv h3.toOnceMore hr1 k plan⟩
        | true =>
          simp only [hr1] at hok
          cases hpr : pruneDegC ctx fuel len c1 c2 c3 acc with
          | true =>
            simp only [hpr, Option.some.injEq] at hok; subst hok
            have hle' : acc.length ≤ fuel + 2 := hlen ▸ Nat.le_of_ble_eq_true hle
            exact ⟨hvt, pruneDegC_sound hs hne_gh hinv h3 hle' (hlen ▸ hpr)⟩
          | false =>
            simp only [hpr] at hok
            exact checkLeafHint_sound hs hcuts hinv hvt hok
    refine ⟨hex_acc.1, fun sub hsub k hk plan => ?_⟩
    have hnil : sub = [] := List.sublist_nil.mp hsub
    subst hnil; exact hex_acc.2 k hk plan
  | (w, dw) :: rest, acc, len, c1, c2, c3, st, st', hinv, hlen, h3, hvt, hok => by
    unfold checkSubsetsTopo at hok
    cases h1 : checkSubsetsTopo ctx fuel acc len c1 c2 c3 rest st with
    | none => simp [h1] at hok
    | some st1 =>
      simp only [h1] at hok
      have hinv1 : WsInv ctx (rest ++ acc) := by
        refine ⟨fun p hp => hinv.1 p (List.mem_cons_of_mem _ hp), ?_⟩
        have := hinv.2; simp only [List.cons_append, List.map_cons, List.nodup_cons] at this; exact this.2
      have hinv2 : WsInv ctx (rest ++ (w, dw) :: acc) := by
        have hp : (rest ++ (w, dw) :: acc).Perm ((w, dw) :: rest ++ acc) := List.perm_middle
        exact ⟨fun p h => hinv.1 p (hp.subset h), (hp.map Prod.fst).nodup_iff.mpr hinv.2⟩
      have hdw_sub : ∀ k, dw.testBit k = true → ctx.mm.testBit k = true := by
        intro k hk
        have heq : dw = Nat.land (diffPairs w) ctx.mm := (hinv.1 (w, dw) List.mem_cons_self).2
        rw [heq, nland_eq, Nat.testBit_and, Bool.and_eq_true] at hk; exact hk.2
      have hfresh : ∀ q ∈ acc, q.1 ≠ w := by
        intro q hq heq
        have hnd := hinv.2; simp only [List.cons_append, List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_map.mpr ⟨q, List.mem_append_right rest hq, heq⟩)
      have h3' := onceMore3_step h3 hdw_sub hfresh
      obtain ⟨hvt1, hex1⟩ := checkSubsetsTopo_sound hs hne_gh hcuts fuel rest acc len c1 c2 c3 st st1 hinv1 hlen h3 hvt h1
      obtain ⟨hvt2, hex2⟩ := checkSubsetsTopo_sound hs hne_gh hcuts fuel rest ((w, dw) :: acc) (Nat.add len 1)
        (Nat.lor c1 dw) (Nat.lor c2 (Nat.land c1 dw)) (Nat.lor c3 (Nat.land c2 dw)) st1 st' hinv2 (by simp [hlen]) h3' hvt1 hok
      refine ⟨hvt2, fun sub hsub k hk plan => ?_⟩
      cases hsub with
      | cons _ hsub' => exact hex1 sub hsub' k hk plan
      | cons_cons _ hsub' =>
        rename_i s'
        have heq : toWSet ((w, dw) :: s' ++ acc) = toWSet (s' ++ (w, dw) :: acc) := by
          ext v; simp only [toWSet, List.mem_toFinset, List.mem_map, List.mem_append, List.mem_cons]
          constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, by tauto, rfl⟩
        exact hex2 s' hsub' k hk (heq ▸ plan)
theorem isStrictSorted64_spec : ∀ xs : List Nat, isStrictSorted64 xs = true →
    xs.Nodup ∧ ∀ x ∈ xs, x < 2 ^ 64
  | [], _ => ⟨List.nodup_nil, by simp⟩
  | [x], h => by
    unfold isStrictSorted64 at h
    have hle : x ≤ full64 := Nat.le_of_ble_eq_true h
    exact ⟨List.nodup_singleton x, fun y hy => by rw [List.mem_singleton.mp hy]; exact Nat.lt_of_le_of_lt hle (by decide)⟩
  | x :: y :: rest, h => by
    unfold isStrictSorted64 at h
    cases hlt : Nat.blt x y with
    | false => rw [hlt] at h; exact Bool.noConfusion h
    | true =>
      rw [hlt] at h; dsimp only at h
      obtain ⟨hnd, hlt_all⟩ := isStrictSorted64_spec (y :: rest) h
      have hxy : x < y := Nat.le_of_ble_eq_true hlt
      have hall_gt : ∀ z ∈ y :: rest, x < z := by
        have mono : ∀ a l, isStrictSorted64 (a :: l) = true → ∀ z ∈ l, a < z := by
          intro a l; induction l generalizing a with
          | nil => intro _ _ hz; cases hz
          | cons b ls ih =>
            intro hs z hz
            unfold isStrictSorted64 at hs
            cases hab : Nat.blt a b with
            | false => rw [hab] at hs; exact Bool.noConfusion hs
            | true =>
              rw [hab] at hs; dsimp only at hs
              have hltab : a < b := Nat.le_of_ble_eq_true hab
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hltab
              · exact Nat.lt_trans hltab (ih b hs z hz)
        intro z hz; rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact Nat.lt_trans hxy (mono y rest h z hz)
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl x (hall_gt x hmem), hnd⟩, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.lt_trans hxy (hlt_all y List.mem_cons_self)
      · exact hlt_all z hz
theorem checkBatch_sound {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hne_gh : r.g ≠ r.h) (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0)
    (hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c) :
    ∀ (idx : Nat) (t : BTree (Nat × List Nat)) (batch : List (Nat × List Nat × List Nat)),
      ValidTree r t →
      checkBatch ctx idx t batch = true →
      ValidTree r (insertBatch idx t batch)
  | _, t, [], hvt, _ => hvt
  | idx, t, (fuel, wsRaw, hints) :: rest, hvt, hok => by
    unfold checkBatch at hok
    cases h1 : checkOneTopoNode ctx t fuel wsRaw hints with
    | false => rw [h1] at hok; exact Bool.noConfusion hok
    | true =>
      rw [h1] at hok; dsimp only at hok
      have hex : ∀ k, k ≤ fuel → Plan {toW r.g, toW r.h} k (toWList wsRaw).toFinset → False := by
        unfold checkOneTopoNode at h1
        dsimp only at h1
        cases hss : isStrictSorted64 wsRaw with
        | false => rw [hss] at h1; exact Bool.noConfusion h1
        | true =>
          rw [hss] at h1; dsimp only at h1
          obtain ⟨hnd, hlt⟩ := isStrictSorted64_spec wsRaw hss
          let ws := wsRaw.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
          have hmap : ws.map Prod.fst = wsRaw := by simp [ws, List.map_map, Function.comp_def]
          have hinv : WsInv ctx ws := ⟨by intro p hp; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp; exact ⟨hlt w hw, rfl⟩, hmap ▸ hnd⟩
          have hset : toWSet ws = (toWList wsRaw).toFinset := by rw [toWSet_eq_toFinset, hmap]
          rw [← hset]
          cases hreach : (match memW ctx.g ws with | true => memW ctx.h ws | false => false) with
          | true =>
            have hreach' := hreach; dsimp only [ws] at hreach'
            rw [hreach'] at h1; dsimp only at h1; exact Bool.noConfusion h1
          | false =>
            have hreach' := hreach; dsimp only [ws] at hreach'
            rw [hreach'] at h1; dsimp only at h1
            cases fuel with
            | zero =>
              intro k hk plan
              have hk0 : k = 0 := by omega
              subst hk0
              generalize hS : toWSet ws = S at plan
              cases plan
              have hg_in : toW r.g ∈ toWSet ws := by rw [hS]; simp
              have hh_in : toW r.h ∈ toWSet ws := by rw [hS]; simp
              obtain ⟨pg, hpg, heqg⟩ := (mem_toWSet_iff hinv).mp hg_in
              obtain ⟨ph, hph, heqh⟩ := (mem_toWSet_iff hinv).mp hh_in
              have hmg : memW ctx.g ws = true := (memW_iff ws).mpr ⟨pg, hpg, hs.g_eq ▸ toW_inj (hinv.1 pg hpg).1 hs.hg heqg⟩
              have hmh : memW ctx.h ws = true := (memW_iff ws).mpr ⟨ph, hph, hs.h_eq ▸ toW_inj (hinv.1 ph hph).1 hs.hh heqh⟩
              rw [hmg, hmh] at hreach; exact Bool.noConfusion hreach
            | succ n =>
              dsimp only at h1
              let pm := onceMore3All 0 0 0 ws
              have h3 := onceMore3All_spec hinv
              let u1 := Nat.sub pm.1 pm.2.1
              let u2 := Nat.sub pm.2.1 pm.2.2
              let baseEq := Nat.sub ctx.mm pm.1
              let fit00 := Nat.ble (Nat.sub ws.length 1) (Nat.add n 2)
              let fit01 := Nat.ble ws.length (Nat.add n 2)
              let fit11 := Nat.ble (Nat.add ws.length 1) (Nat.add n 2)
              let pk := packWs 0 0 0 0 ws
              let lo := prepLeaveOne (Nat.land u1 ctx.want) fit01 ws ws
              cases hbr : branchID ctx pk.1 pk.2.1 pk.2.2.1 pk.2.2.2 n ws.length fit00 fit01 fit11 baseEq u1 u2 pm.1 pm.2.1 pm.2.2 ws
                  (fun _ _ _ _ ys s => checkLeafHint ctx n ys s) lo (t, 0, hints) with
              | none =>
                have hbr' := hbr; dsimp only [ws, pm, u1, u2, baseEq, fit00, fit01, fit11, pk, lo] at hbr'
                rw [hbr'] at h1; dsimp only at h1; exact Bool.noConfusion h1
              | some st' =>
                have hlo := prepLeaveOne_spec hinv h3 fit01 ws (fun _ h => h)
                obtain ⟨_, hall⟩ := branchID_sound hs hne_gh hinv rfl rfl rfl rfl rfl h3
                  (fun _ _ _ _ ys s1 s2 hi _ _ hv hk => checkLeafHint_sound hs hcuts hi hv hk)
                  lo (t, 0, hints) st' (hlo.1 ▸ hinv.2) hlo.2 hvt hbr
                exact stepExclude_of_branchID hs hgnz hhnz hinv hreach
                  (fun x y hx hy => hall x y (hlo.1 ▸ hx) (hlo.1 ▸ hy))
      have hvt1 : ValidTree r (t.set (fuel, wsRaw) idx) := by
        intro j f ws' hget k hk plan
        exact BTree_set_preserves (P := fun e : Nat × List Nat => ∀ k ≤ e.1, Plan {toW r.g, toW r.h} k (toWList e.2).toFinset → False)
          hex t idx j (f, ws') (fun i ⟨f0, ws0⟩ hg => hvt i f0 ws0 hg) hget k hk plan
      exact checkBatch_sound hs hne_gh hgnz hhnz hcuts (Nat.add idx 1) (t.set (fuel, wsRaw) idx) rest hvt1 hok
theorem lower_of_subsets {r : RestN} {ctx : Ctx} (hs : CtxSpec r ctx)
    (hgnz : r.g ≠ 0) (hhnz : r.h ≠ 0) (hlb : 0 < r.lb)
    (_hblt : ∀ w ∈ r.base, w < 2 ^ 64)
    (hall : ∀ sub : List (Nat × Nat), sub.Sublist (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) →
      ∀ k, k ≤ Nat.sub r.lb 1 → Plan {toW r.g, toW r.h} k (toWSet sub) → False) :
    Lower (toW r.g) (toW r.h) r.lb (toWList r.base) := by
  intro t ht sup
  have hgood : ∀ w ∈ ({toW r.g, toW r.h} : Finset Word), w ≠ 0 := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · exact fun e => hgnz (toW_inj hs.hg (by decide) e)
    · obtain rfl := Finset.mem_singleton.mp hw; exact fun e => hhnz (toW_inj hs.hh (by decide) e)
  obtain ⟨k, U, hk, plan, hUsub⟩ := supplyPlan hgood sup
  let baseP := r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))
  let sub := baseP.filter (fun p => decide (toW p.1 ∈ U))
  have hsub_eq : toWSet sub = U := by
    ext w
    simp only [toWSet, sub, baseP, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨_, hpin⟩, rfl⟩; exact hpin
    · intro hw
      have hmem := List.mem_toFinset.mp (hUsub hw)
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact False.elim (planProper hgood plan 0 hw rfl)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
        exact ⟨(x, Nat.land (diffPairs x) ctx.mm), ⟨⟨x, hx, rfl⟩, hw⟩, rfl⟩
  exact hall sub List.filter_sublist k (by change k ≤ r.lb - 1; omega) (hsub_eq ▸ plan)
theorem seqProof {p q : Prop} (_ : p) (hq : q) : q := hq
def factsN (r : RestN) (anc : Fin 64) : Bool :=
  Nat.ble r.mask full64 &&
  Nat.beq (Nat.land r.g r.mask) r.g &&
  Nat.beq (Nat.land r.h r.mask) r.h &&
  !(Nat.beq r.g r.h) && !(Nat.beq r.g 0) && !(Nat.beq r.h 0) &&
  Nat.beq r.anchorBit (Nat.shiftLeft 1 anc.val) &&
  decide r.base.Nodup &&
  r.base.all (fun w => Nat.ble w full64) &&
  Nat.ble 1 r.lb
theorem factsN_spec {r : RestN} {anc : Fin 64} (hf : factsN r anc = true) :
    r.mask < 2 ^ 64 ∧
    (∀ i, r.g.testBit i = true → r.mask.testBit i = true) ∧
    (∀ i, r.h.testBit i = true → r.mask.testBit i = true) ∧
    r.g ≠ r.h ∧ r.g ≠ 0 ∧ r.h ≠ 0 ∧
    r.anchorBit = Nat.shiftLeft 1 anc.val ∧
    r.base.Nodup ∧ (∀ w ∈ r.base, w < 2 ^ 64) ∧ 0 < r.lb := by
  simp only [factsN, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hgs⟩, hhs⟩, hne⟩, hgnz⟩, hhnz⟩, hanc⟩, hnd⟩, hblt⟩, hlb⟩ := hf
  have hm_lt : r.mask < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hm) (by decide)
  have hgsub : ∀ i, r.g.testBit i = true → r.mask.testBit i = true := by
    intro i hi; have := congrArg (fun x => x.testBit i) (Nat.eq_of_beq_eq_true hgs)
    rw [nland_eq, Nat.testBit_and, hi, Bool.true_and] at this; exact this
  have hhsub : ∀ i, r.h.testBit i = true → r.mask.testBit i = true := by
    intro i hi; have := congrArg (fun x => x.testBit i) (Nat.eq_of_beq_eq_true hhs)
    rw [nland_eq, Nat.testBit_and, hi, Bool.true_and] at this; exact this
  refine ⟨hm_lt, hgsub, hhsub, nbeq_false.mp hne, nbeq_false.mp hgnz,
    nbeq_false.mp hhnz, Nat.eq_of_beq_eq_true hanc, hnd, ?_, Nat.le_of_ble_eq_true hlb⟩
  intro w hw; exact Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true (hblt w hw)) (by decide)
theorem bAndL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b ▸ h).1
theorem bAndR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b ▸ h).2
theorem restValid_nil : ∀ c ∈ ([] : List RestN), RestValid c := fun _ h => by cases h
theorem restValid_cons {x : RestN} {xs : List RestN} (hx : RestValid x) (hxs : ∀ c ∈ xs, RestValid c) :
    ∀ c ∈ x :: xs, RestValid c := fun c hc => (List.mem_cons.mp hc).elim (· ▸ hx) (hxs c)
theorem packD_raw (r : RestN) (anc : Fin 64) (ds : List RestN) (stream : List Nat)
    (hds : ∀ c ∈ ds, RestValid c)
    (hf : factsN r anc = true) (hpass : checkMaskD r ds stream = true) : RestValid r := by
  obtain ⟨hm, hgs, hhs, hne, hgnz, hhnz, hanc, hnd, hblt, hlb⟩ := factsN_spec hf
  let ctx := makeCtx r ds
  have hs : CtxSpec r ctx := makeCtx_spec r ds hm hgs hhs
  have hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c :=
    BTree_ofList_preserves (P := RestValid) hds
  unfold checkMaskD at hpass
  dsimp only at hpass
  change (match checkSubsetsD ctx (Nat.sub r.lb 1) [] 0 0 0 0 (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) (.empty, 0, stream) with
    | some _ => true | none => false) = true at hpass
  cases hsub : checkSubsetsD ctx (Nat.sub r.lb 1) [] 0 0 0 0 (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) (.empty, 0, stream) with
  | none => rw [hsub] at hpass; exact Bool.noConfusion hpass
  | some st' =>
    have hinv0 : WsInv ctx (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm)) ++ []) := by
      simp only [List.append_nil]
      refine ⟨fun p hp => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp; exact ⟨hblt w hw, rfl⟩, ?_⟩
      simpa [List.map_map, Function.comp_def] using hnd
    have hvt0 : ValidTree r .empty := fun _ _ _ h => by cases h
    obtain ⟨_, hall⟩ := checkSubsetsD_sound hs hne hgnz hhnz hcuts (Nat.sub r.lb 1) _ [] 0 0 0 0 _ st' hinv0 rfl (onceMore3_nil ctx.mm) hvt0 hsub
    have hlow := lower_of_subsets hs hgnz hhnz hlb hblt (fun sub hs' => by simpa using hall sub hs')
    exact ⟨hm, hs.hg, hs.hh, hgnz, hhnz, ⟨anc, hanc⟩, hblt, hlow⟩
theorem packTopo_raw (r : RestN) (anc : Fin 64) (ds : List RestN) (t : BTree (Nat × List Nat)) (rootHints : List Nat)
    (hds : ∀ c ∈ ds, RestValid c)
    (hf : factsN r anc = true)
    (hvt : ValidTree r t)
    (hroot : checkTopoRoot r (makeCtx r ds) t rootHints = true) : RestValid r := by
  obtain ⟨hm, hgs, hhs, hne, hgnz, hhnz, hanc, hnd, hblt, hlb⟩ := factsN_spec hf
  let ctx := makeCtx r ds
  have hs : CtxSpec r ctx := makeCtx_spec r ds hm hgs hhs
  have hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c :=
    BTree_ofList_preserves (P := RestValid) hds
  unfold checkTopoRoot at hroot
  dsimp only at hroot
  change (match checkSubsetsTopo ctx (Nat.sub r.lb 1) [] 0 0 0 0 (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) (t, 0, rootHints) with
    | some _ => true | none => false) = true at hroot
  cases hsub : checkSubsetsTopo ctx (Nat.sub r.lb 1) [] 0 0 0 0 (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm))) (t, 0, rootHints) with
  | none => rw [hsub] at hroot; exact Bool.noConfusion hroot
  | some st' =>
    have hinv0 : WsInv ctx (r.base.map (fun w => (w, Nat.land (diffPairs w) ctx.mm)) ++ []) := by
      simp only [List.append_nil]
      refine ⟨fun p hp => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp; exact ⟨hblt w hw, rfl⟩, ?_⟩
      simpa [List.map_map, Function.comp_def] using hnd
    obtain ⟨_, hall⟩ := checkSubsetsTopo_sound hs hne hcuts (Nat.sub r.lb 1) _ [] 0 0 0 0 _ st' hinv0 rfl (onceMore3_nil ctx.mm) hvt hsub
    have hlow := lower_of_subsets hs hgnz hhnz hlb hblt (fun sub hs' => by simpa using hall sub hs')
    exact ⟨hm, hs.hg, hs.hh, hgnz, hhnz, ⟨anc, hanc⟩, hblt, hlow⟩
theorem extendValidTree_raw (r : RestN) (anc : Fin 64) (ds : List RestN) (idx : Nat) (t : BTree (Nat × List Nat))
    (batch : List (Nat × List Nat × List Nat))
    (hds : ∀ c ∈ ds, RestValid c)
    (hf : factsN r anc = true) (hvt : ValidTree r t)
    (hok : checkBatch (makeCtx r ds) idx t batch = true) :
    ValidTree r (insertBatch idx t batch) := by
  obtain ⟨hm, hgs, hhs, hne, hgnz, hhnz, _, _, _, _⟩ := factsN_spec hf
  let ctx := makeCtx r ds
  have hs : CtxSpec r ctx := makeCtx_spec r ds hm hgs hhs
  have hcuts : ∀ i c, ctx.cuts.get? i = some c → RestValid c :=
    BTree_ofList_preserves (P := RestValid) hds
  exact checkBatch_sound hs hne hgnz hhnz hcuts idx t batch hvt hok
def goal : Word := 0xff808880a0808080
def other : Word := 0xfefefeeefefafc00
def raw : List Word := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def pins : List Nat := [454, 453, 451, 1877, 1869, 2763]
theorem pinOK : raw.all (fun w => singleOK raw w goal (pins.getD (raw.idxOf w) 0)) = true := by decide +kernel
theorem goodGoals : ∀ v ∈ ({goal,other} : Finset _), v ≠ 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro v (rfl|rfl) <;> decide
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem rowFromExclusion (root : Excluded goal other 11 raw) : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (35878710988996479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403832151735296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  rintro ⟨C,fan,budget,_,u,v,_,_,wa,wb⟩
  let final := C.gates.foldl hcsStep raw
  let input (i : Fin 64) (j : Fin 6) := i.val.testBit j.val
  have eqraw : ∀ i : Fin 64, raw.map (fun w => w.getLsbD i.val) = List.ofFn (input i) := by decide +kernel
  have bits (i : Fin 64) : final.map (fun w => w.getLsbD i.val) = C.wires (List.ofFn (input i)) := by
    change (C.gates.foldl hcsStep raw).map _ = _
    rw [hcsFoldBits raw i C.gates fan,eqraw]
    rfl
  have readWord (w : Word) (num id : Nat)
      (correct : ∀ i : Fin 64, w.getLsbD i.val = num.testBit (tableIndex (input i)))
      (given : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD id false = num.testBit (tableIndex x)) :
      final.getD id 0 = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [hcsGetDBit,bits ⟨i,hi⟩,correct ⟨i,hi⟩]
    exact given _
  have ra := readWord 0x7f777f5f7f7f7f 35878710988996479 u (by decide +kernel) wa
  have rb := readWord 0xfefefeeefefafc00 18374403832151735296 v (by decide +kernel) wb
  have mem (w : Word) (j : Nat) (nz : w ≠ 0) (eq : final.getD j 0 = w) : w ∈ final := by
    have h := getMem final j
    rwa [eq,or_iff_right nz] at h
  have ma := mem _ _ (by decide) ra
  have mb := mem _ _ (by decide) rb
  have present : ∀ w ∈ ({goal,other} : Finset _), w ∈ final.map Joint98981Topo12.norm := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro w (rfl|rfl)
    · exact (by decide : Joint98981Topo12.norm 0x7f777f5f7f7f7f = goal) ▸ List.mem_map_of_mem ma
    · exact (by decide : Joint98981Topo12.norm 0xfefefeeefefafc00 = other) ▸ List.mem_map_of_mem mb
  obtain ⟨k,S,hk,p,sub⟩ := extract _ goodGoals raw C.gates fan present
  have ns : raw.map Joint98981Topo12.norm = raw := by decide
  rw [ns] at sub
  have start : S = raw.toFinset := by
    ext w
    constructor
    · exact fun hw => List.mem_toFinset.mpr (sub w hw)
    · intro hw
      obtain ⟨i,j,up,only⟩ := singleSound (List.all_eq_true.mp pinOK w (List.mem_toFinset.mp hw))
      obtain ⟨z,hz,changes⟩ := backwardRise p (show ∃ x ∈ ({goal,other} : Finset _), validChange x i j from ⟨goal,by simp,up⟩)
      simpa [only z (List.mem_toFinset.mpr (sub z hz)) changes] using hz
  have ordered : ∀ z ∈ raw, nondecreasing z := by
    simp only [raw,List.mem_cons,List.not_mem_nil,or_false]
    rintro w (rfl|rfl|rfl|rfl|rfl|rfl) <;> unfold nondecreasing <;> decide
  have strict : binCount C.gates < C.gates.length := by
    rcases countStrictOrOrdered C.gates raw (fun q he => (fan q he).1) ordered with h|h
    · exact h
    · exact False.elim ((by decide : ¬ ((0x7f777f5f7f7f7f : Word).getLsbD 0 = true → (0x7f777f5f7f7f7f : Word).getLsbD 63 = true)) (h _ ma))
  change C.gates.length ≤ 12 at budget
  exact root k (by omega) (start ▸ p)

def targetRest : RestN := ⟨0xffffffffffffffff,1,0xff808880a0808080,0xfefefeeefefafc00,[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000],12⟩
set_option maxRecDepth 100000 in
def shortHints : List Nat := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,58,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,86,0,0,0,0,0,80,0,0,0,0,98,0,0,0,0,0,0,0,0,0,0,0,0,90,92,0,0,80,0,0,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,218,0,0,222,224,0,0,0,0,0,80,0,0,0,0,0,0,0,0,0,0,0,0,0,254,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,254,0,0,0,0,0,0,252,0,252,0,0,0,0,252,0,42,0,0,0,0,0,0,0,340,0,0,166,0,0,0,252,324,342,0,0,332,350,0,0,0,0,0,0,0,326,344,352,0,376,334,346,0,0,376,0,304,0,0,300,0,0,0,308,0,0,0,374,0,0,0,0,272,0,0,268,0,254,0,254,0,0,0,0,0,420,332,0,0,0,0,0,0,280,0,0,0,0,0,0,338,0,0,0,0,0,0,0,0,386,0,0,0,0,0,0,0,0,472,0,0,302,388,462,486,0,0,468,0,0,0,0,0,0,0,478,0,0,0,0,0,0,480,0,0,462,522,0,0,0,0,0,0,0,0,98,0,0,306,390,462,536,0,0,0,0,0,0,540,0,0,0,0,0,0,0,486,522,486,554,0,0,0,0,504,0,500,0,0,554,582,0,52,0,0,0,0,586,170,0,372,536,552,0,0,588,0,596,0,0,596,536,554,0,0,392,0,0,0,0,0,0,0,0,616,0,376,0,0,0,0,620,0,596,0,0,0,0,0,310,394,644,0,0,608,0,0,0,0,0,0,0,376,612,626,636,0,638,0,596,630,640,0,670,0,396,0,0,0,0,0,384,0,604,0,644,670,644,0,0,0,0,0,0,0,0,0,0,706,0,0,0,0,0,0,0,0,0,0,0,0,400,0,0,0,0,104,176,402,492,570,650,688,0,722,0,0,0,0,0,726,0,0,0,0,0,0,0,0,0,732,734,0,0,0,0,722,0,0,0,726,0,0,106,178,404,494,572,674,712,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,408,0,0,0,0,0,812,0,0,816,818,0,0,0,110,0,0,0,0,0,0,0,0,0,410,0,0,846,112,180,270,412,498,654,850,854,0,0,0,0,842,0,0,0,0,860,0,0,0,850,884,0,0,722,0,0,0,0,0,0,0,574,850,888,0,870,0,866,0,0,0,0,0,0,0,0,0,0,892,0,854,884,0,114,182,274,414,544,676,854,928,0,0,42,928,934,0,0,0,0,938,778,888,916,0,0,0,0,0,0,0,940,0,956,0,0,956,888,928,0,0,0,0,0,0,0,726,0,428,0,416,502,576,690,0,0,0,0,0,0,0,0,980,0,0,418,692,868,906,0,0,0,0,0,0,0,420,0,420,0,0,0,426,0,52,0,0,0,0,0,0,0,1030,0,0,784,0,0,0,420,1016,1032,0,0,426,1040,954,0,116,0,1018,1034,1042,0,1056,1024,1036,0,0,1056,118,184,230,276,312,428,506,578,694,716,872,908,0,0,0,1004,0,0,0,0,0,0,986,0,0,0,1028,0,0,0,0,0,122,1066,0,0,0,0,0,0,0,956,0,0,0,0,1104,0,1056,0,0,0,0,1108,0,0,124,510,1006,1068,1132,0,0,0,0,0,956,1112,1124,0,1056,1100,1114,1126,0,1116,0,0,1150,186,580,1070,0,0,0,964,0,1064,0,1132,1150,126,278,314,430,1132,0,0,0,0,0,0,0,1174,190,434,0,0,0,0,340,128,742,0,0,0,938,130,192,744,0,0,0,436,0,0,132,0,1180,0,1186,134,194,282,438,514,658,746,1138,1192,0,0,1196,0,166,0,778,0,1192,1210,0,196,696,748,788,984,1008,1072,1164,1192,0,0,1210,0,440,546,678,0,0,1220,0,1076,0,0,0,0,586,136,750,790,0,0,0,1030,140,752,0,0,0,0,0,1078,0,0,754,0,1238,0,1244,142,662,756,792,876,988,1080,1142,1248,0,0,1252,0,170,0,784,0,1248,1266,0,144,198,284,316,442,698,794,1166,1248,0,0,0,1266,910,1082,1154,0,0,0,1276,446,0,0,0,0,0,0,0,0,0,0,0,148,760,150,762,0,0,372,0,954,0,62,0,64,200,234,796,826,0,0,0,376,766,1086,0,0,956,0,24,154,518,548,664,768,1088,1144,1168,1264,1274,0,0,0,384,964,0,0,66,202,236,520,550,666,700,798,830,1090,1170,1280,1288,0,0,0,0,0,204,238,70,206,240,802,1094,0,0,0,596,0,0,1056,158,450,0,28,160,452,668,702,772,880,912,1146,1208,1218,1330,1340,0,604,0,1064,0,72,208,244,454,704,804,832,882,914,1148,1172,1224,1232,1332,1342,0,0,806,834,0,76,212,458,808,836]
def cw0 : Nat := 0x7700770077007700
def cw1 : Nat := 0xaaaaaaaaaaaaaaaa
def cw2 : Nat := 0xcccccccccccccccc
def cw3 : Nat := 0xf0f0f0f0f0f0f0f0
def cw4 : Nat := 0xff00ff00ff00ff00
def cw5 : Nat := 0xffff0000ffff0000
def cw6 : Nat := 0xffffffff00000000
def cw7 : Nat := 0xaaaa8888aaaa8888
def cw8 : Nat := 0xffff8888f0f08080
def cw9 : Nat := 0xffff8888ffff8888
def cw10 : Nat := 0xfffffffff0f0f0f0
def cw11 : Nat := 0xff008800ff008800
def cw12 : Nat := 0xfff08880f0f08080
def cw13 : Nat := 0xfff0fff0f0f0f0f0
def cw14 : Nat := 0xff00ff0000000000
def cw15 : Nat := 0x7777777700000000
def cw16 : Nat := 0xaaaaaaaa88888888
def cw17 : Nat := 0xffffffff88888888
def cw18 : Nat := 0x8888888888888888
def cw19 : Nat := 0xa0a0a0a0a0a0a0a0
def cw20 : Nat := 0xa0a0a0a0a0a0a0a
def cw21 : Nat := 0xeeeecccceeeecccc
def cw22 : Nat := 0xfafaf0f0fafaf0f0
def cw23 : Nat := 0x5500ff005500ff00
def cw24 : Nat := 0xaaaa0000aaaa0000
def cw25 : Nat := 0xeeeeeeeecccccccc
def cw26 : Nat := 0x7272727270707070
def cw27 : Nat := 0xfafafafaf0f0f0f0
def cw28 : Nat := 0xaaaaaaaa00000000
def cw29 : Nat := 0xaaaaaaaa
def cw30 : Nat := 0xf888f888f888f888
def cw31 : Nat := 0xfcccfcccfcccfccc
def cw32 : Nat := 0xf000f000f000f000
def cw33 : Nat := 0xf000f000f000f00
def cw34 : Nat := 0xf8f88888f8f88888
def cw35 : Nat := 0xfcfcccccfcfccccc
def cw36 : Nat := 0xf0f00000f0f00000
def cw37 : Nat := 0xf0f00000f0f0000
def cw38 : Nat := 0xff00ff00f000f000
def cw39 : Nat := 0xff888888ff888888
def cw40 : Nat := 0xff000000ff000000
def cw41 : Nat := 0xff88ff8888888888
def cw42 : Nat := 0xffff888888888888
def cw43 : Nat := 0xff00ff00ff00
def cw44 : Nat := 0xffff000000000000
def cw45 : Nat := 0xdd00dd00dd00dd00
def cw46 : Nat := 0xff00dd00ff00dd00
def cw47 : Nat := 0x222200002222
def cw48 : Nat := 0xff00ff00dd00dd00
def cw49 : Nat := 0x22222222
def cw50 : Nat := 0xffffffff22222222
def cw51 : Nat := 0x2222222222222222
def cw52 : Nat := 0xaaaa0000aaaa
def cw53 : Nat := 0xf000f000f000f0
def cw54 : Nat := 0xddd0ddd0ddd0ddd0
def cw55 : Nat := 0xfff0fff0fff0fff0
def cw56 : Nat := 0xff000000ff00
def cw57 : Nat := 0xf0f0f000f0f0f000
def cw58 : Nat := 0xffffff00ffffff00
def cw59 : Nat := 0xff00ff00
def cw60 : Nat := 0xdddddddddd00dd00
def cw61 : Nat := 0xffffffffff00ff00
def cw62 : Nat := 0xffffffffffff0000
def cw63 : Nat := 0xeeee0000eeee
def cw64 : Nat := 0xeeeeeeee00000000
def cw65 : Nat := 0xfefefeeef0f0f000
def cw66 : Nat := 0xeeeeeeeee0e0e0e0
def cw67 : Nat := 0xeeeeeeeeeeeeeeee
def cw68 : Nat := 0xeeeeeeee00ee00ee
def cw69 : Nat := 0xeeeeeeeeeeee0000
def cw70 : Nat := 0x5f005f005f005f00
def cw71 : Nat := 0x5f5f00005f5f0000
def cw72 : Nat := 0xaaaaa0a0aaaaa0a0
def cw73 : Nat := 0xffffa0a0ffffa0a0
def cw74 : Nat := 0xaaaaaaaaa0a0a0a0
def cw75 : Nat := 0xffffcccca0a08080
def cw76 : Nat := 0xffffccccffffcccc
def cw77 : Nat := 0xffffffffa0a0a0a0
def cw78 : Nat := 0xffcccccca0808080
def cw79 : Nat := 0xffccccccffcccccc
def cw80 : Nat := 0xff00ff00a000a000
def cw81 : Nat := 0x4e4e4c4c4e4e4c4c
def cw82 : Nat := 0x55005500ff00ff00
def cw83 : Nat := 0xeca0eca0eca0eca0
def cw84 : Nat := 0xfcf0fcf0fcf0fcf0
def cw85 : Nat := 0xcc00cc00cc00cc00
def cw86 : Nat := 0x3300330033003300
def cw87 : Nat := 0xff00cc00ff00cc00
def cw88 : Nat := 0xececececa0a0a0a0
def cw89 : Nat := 0xfcfcfcfcf0f0f0f0
def cw90 : Nat := 0xcccccccc00000000
def cw91 : Nat := 0x3333333300000000
def cw92 : Nat := 0xffa0a0a0ffa0a0a0
def cw93 : Nat := 0xffa0ffa0a0a0a0a0
def cw94 : Nat := 0xffffa0a0a0a0a0a0
def cw95 : Nat := 0xf500f500f500f500
def cw96 : Nat := 0xff00f500ff00f500
def cw97 : Nat := 0xa0a00000a0a
def cw98 : Nat := 0xffff0a0affff0a0a
def cw99 : Nat := 0xff00ff00f500f500
def cw100 : Nat := 0xa0a0a0a
def cw101 : Nat := 0xcc00cc00cc00cc
def cw102 : Nat := 0xf5c4f5c4f5c4f5c4
def cw103 : Nat := 0xffccffccffccffcc
def cw104 : Nat := 0xf5f5f500f5f5f500
def cw105 : Nat := 0xcccccccccc00cc00
def cw106 : Nat := 0xfafac8c8fafac8c8
def cw107 : Nat := 0xfafafafafafafafa
def cw108 : Nat := 0xfafa0000fafa0000
def cw109 : Nat := 0xfefeccccfefacc00
def cw110 : Nat := 0xfafafafa
def cw111 : Nat := 0xfafa00fafafa00fa
def cw112 : Nat := 0xfafafafafafa0000
def cw113 : Nat := 0x4444cccc4444cccc
def cw114 : Nat := 0xffaaff00ffaaff00
def cw115 : Nat := 0xffffffffaaaa0000
def cw116 : Nat := 0xeeaacc00eeaacc00
def cw117 : Nat := 0xaaaaccccaaaacccc
def cw118 : Nat := 0xcccc0000cccc
def cw119 : Nat := 0xeeeeccccaaaa0000
def cw120 : Nat := 0xfaaaf000faaaf000
def cw121 : Nat := 0xffaaff00aaaa0000
def cw122 : Nat := 0xcccceeeecccceeee
def cw123 : Nat := 0xf0f0fafaf0f0fafa
def cw124 : Nat := 0xffff555500000000
def cw125 : Nat := 0xf0f0f0f0
def cw126 : Nat := 0xf0f0f0f00000000
def cw127 : Nat := 0xffffffff55550000
def cw128 : Nat := 0x5555000055550000
def cw129 : Nat := 0xcccccccc
def cw130 : Nat := 0xffffaaaaf0f0a0a0
def cw131 : Nat := 0xffffaaaaffffaaaa
def cw132 : Nat := 0xffffaaaa00ff00aa
def cw133 : Nat := 0xffffaaaa00000000
def cw134 : Nat := 0x50505050f0f0f0f0
def cw135 : Nat := 0xffaaffaaff00ff00
def cw136 : Nat := 0xffffaaaaffff0000
def cw137 : Nat := 0xeeaaeeaacc00cc00
def cw138 : Nat := 0xfaaafaaaf000f000
def cw139 : Nat := 0xfafaaaaaf0f00000
def cw140 : Nat := 0xaaaaaaaaf0f0f0f0
def cw141 : Nat := 0xffaaaaaaff000000
def cw142 : Nat := 0xcccccccceeeeeeee
def cw143 : Nat := 0xf0f0f0f0fafafafa
def cw144 : Nat := 0xffff000055550000
def cw145 : Nat := 0x3333000033330000
def cw146 : Nat := 0xffff5555ffff0000
def cw147 : Nat := 0x5555555500000000
def cw148 : Nat := 0xf0f00000f0f0
def cw149 : Nat := 0xffffccccaaaa8888
def cw150 : Nat := 0xffffffffaaaaaaaa
def cw151 : Nat := 0xffff00ffaaaa00aa
def cw152 : Nat := 0xffff0000aaaa0000
def cw153 : Nat := 0x2a2a2a2a2a2a2a2a
def cw154 : Nat := 0x3f003f003f003f00
def cw155 : Nat := 0xaaaa8080aaaa8080
def cw156 : Nat := 0xff00c000ff00c000
def cw157 : Nat := 0xffffc0c0ffffc0c0
def cw158 : Nat := 0xaaaaaaaa80808080
def cw159 : Nat := 0xff00ff00c000c000
def cw160 : Nat := 0xffffffffc0c0c0c0
def cw161 : Nat := 0xffc0c0c0ffc0c0c0
def cw162 : Nat := 0xc0c0c0c0c0c0c0c0
def cw163 : Nat := 0xffc0ffc0c0c0c0c0
def cw164 : Nat := 0xa8a8a8a8a8a8a8a8
def cw165 : Nat := 0xfeaafeaafeaafc00
def cw166 : Nat := 0xaaaaaaaaaaaa0000
def cw167 : Nat := 0xfc00fc00fc00fc00
def cw168 : Nat := 0xfcfc0000fcfc
def cw169 : Nat := 0xaaaaa8a8aaaaa8a8
def cw170 : Nat := 0xff00fc00ff00fc00
def cw171 : Nat := 0xfffffcfcfffffcfc
def cw172 : Nat := 0xfcfcfcfc
def cw173 : Nat := 0xaaaaaaaaa8a8a8a8
def cw174 : Nat := 0xff00ff00fc00fc00
def cw175 : Nat := 0xfffffffffcfcfcfc
def cw176 : Nat := 0xfcfcfcfcfcfcfcfc
def cw177 : Nat := 0xfcfcfc00fcfcfc00
def cw178 : Nat := 0xfcfcfcfcfc00fc00
def cw179 : Nat := 0x22aa22aa22aa22aa
def cw180 : Nat := 0x33ff000033ff0000
def cw181 : Nat := 0xeeaaeeaaeeaaeeaa
def cw182 : Nat := 0xffffcc00ffffcc00
def cw183 : Nat := 0xff0000ffffcc00
def cw184 : Nat := 0xffffffffcc00cc00
def cw185 : Nat := 0xff00ff00cc00cc00
def cw186 : Nat := 0xff33cc00ff33cc00
def cw187 : Nat := 0xfcf0cc00fcf0cc00
def cw188 : Nat := 0xf0fcf0fcf0fcf0fc
def cw189 : Nat := 0xc0f0c0f0c0f0c0f0
def cw190 : Nat := 0xaaaa88aaaaaa88aa
def cw191 : Nat := 0x330000003300
def cw192 : Nat := 0xffff3300ffff3300
def cw193 : Nat := 0xaaaaaaaa88aa88aa
def cw194 : Nat := 0x33003300
def cw195 : Nat := 0xffffffff33003300
def cw196 : Nat := 0xf0c0f0c0f0c0f0c0
def cw197 : Nat := 0xffccffccf0c0f0c0
def cw198 : Nat := 0xaaaa2222aaaa2222
def cw199 : Nat := 0xff003300ff003300
def cw200 : Nat := 0xffffccccf0f0c0c0
def cw201 : Nat := 0xffff333300000000
def cw202 : Nat := 0xaaaaaaaa00008888
def cw203 : Nat := 0xff00ff000000cc00
def cw204 : Nat := 0xffffffff0000cccc
def cw205 : Nat := 0xf0f0ccccf0f0cccc
def cw206 : Nat := 0xf0fcccc0f0fcccc
def cw207 : Nat := 0x8888aaaa8888aaaa
def cw208 : Nat := 0xc0c0f0f0c0c0f0f0
def cw209 : Nat := 0xa2a2a0a0a2a2a0a0
def cw210 : Nat := 0xf300f000f300f000
def cw211 : Nat := 0xf3f3f0f0f3f3f0f0
def cw212 : Nat := 0xcc00ff00cc00ff00
def cw213 : Nat := 0xffffcccc33330000
def cw214 : Nat := 0x33330000ffffcccc
def cw215 : Nat := 0xff00cc00ff00cc
def cw216 : Nat := 0xffffcccc00000000
def cw217 : Nat := 0x5555444455554444
def cw218 : Nat := 0xffffcccc
def cw219 : Nat := 0xfff0ccc0fff0ccc0
def cw220 : Nat := 0xfffffffff0f00000
def cw221 : Nat := 0xf0f0c0c0f0f0c0c0
def cw222 : Nat := 0xfffffffff0f0c0c0
def cw223 : Nat := 0xf0f0c0c0f0f0c0c
def cw224 : Nat := 0xf0f0c0c
def cw225 : Nat := 0x333300003030
def cw226 : Nat := 0xfff0ccc0f0f0c0c0
def cw227 : Nat := 0xffffccccff00cc00
def cw228 : Nat := 0xfffffcfcf0f0f0f0
def cw229 : Nat := 0xaaaaaaaaaaaa8888
def cw230 : Nat := 0xff00ff00ff00cc00
def cw231 : Nat := 0xffffffffffffcccc
def cw232 : Nat := 0x30303030f0f0f0f0
def cw233 : Nat := 0xffffccccffff0000
def cw234 : Nat := 0x33330000ffff0000
def cw235 : Nat := 0xfcccfcccf000f000
def cw236 : Nat := 0xfcfcccccf0f00000
def cw237 : Nat := 0xccccccccf0f0f0f0
def cw238 : Nat := 0x33333333f0f0f0f0
def cw239 : Nat := 0xffccccccff000000
def cw240 : Nat := 0xf0f0f0f0fcfcfcfc
def cw241 : Nat := 0xff00ff0033003300
def cw242 : Nat := 0xffff000033330000
def cw243 : Nat := 0xaaaa0000aaaa8888
def cw244 : Nat := 0xff000000ff00cc00
def cw245 : Nat := 0xffff0000ffffcccc
def cw246 : Nat := 0xffffffffcccccccc
def cw247 : Nat := 0x88888888aaaaaaaa
def cw248 : Nat := 0xc0c0c0c0f0f0f0f0
def cw249 : Nat := 0xa2a2a2a2a0a0a0a0
def cw250 : Nat := 0xf300f300f000f000
def cw251 : Nat := 0xf3f3f3f3f0f0f0f0
def cw252 : Nat := 0xffff3333ffff0000
def cw253 : Nat := 0x5555555544444444
def cw254 : Nat := 0xf0f0f0f0c0c0c0c
def cw255 : Nat := 0xff00ff00cc00cc
def cw256 : Nat := 0xffff0000cccc
def cw257 : Nat := 0xaaa0aaa0aaa0aaa
def cw258 : Nat := 0xfff0fff00000000
def cw259 : Nat := 0xfaaafaaafaaafaaa
def cw260 : Nat := 0xfffffffff000f000
def cw261 : Nat := 0xfffff000fffff000
def cw262 : Nat := 0xff00f000ff00f000
def cw263 : Nat := 0xffffff0000f000
def cw264 : Nat := 0xff0fff0ff000f000
def cw265 : Nat := 0xccfcccfcccfcccfc
def cw266 : Nat := 0xc0ccc0ccc0ccc0cc
def cw267 : Nat := 0xaaaaa0aaaaaaa0aa
def cw268 : Nat := 0xf0000000f00
def cw269 : Nat := 0xffff0f00ffff0f00
def cw270 : Nat := 0xaaaaaaaaa0aaa0aa
def cw271 : Nat := 0xf000f00
def cw272 : Nat := 0xffffffff0f000f00
def cw273 : Nat := 0xccc0ccc0ccc0ccc0
def cw274 : Nat := 0xc0ccccc0c0ccccc
def cw275 : Nat := 0xf0fffff00000000
def cw276 : Nat := 0xffff0f0ff0f00000
def cw277 : Nat := 0xf0fffff0000f0f0
def cw278 : Nat := 0xfff0ff00f0f00000
def cw279 : Nat := 0xccccfcfcccccfcfc
def cw280 : Nat := 0xff000f00ff000f00
def cw281 : Nat := 0xfffff0f0fffff0f0
def cw282 : Nat := 0xffff0f0f00000000
def cw283 : Nat := 0xaaaaaaaa0000a0a0
def cw284 : Nat := 0xff00ff000000f000
def cw285 : Nat := 0xffffffff0000f0f0
def cw286 : Nat := 0xa0a0aaaaa0a0aaaa
def cw287 : Nat := 0xc0c0ccccc0c0cccc
def cw288 : Nat := 0x8a8a88888a8a8888
def cw289 : Nat := 0xcf00cc00cf00cc00
def cw290 : Nat := 0xcfcfcccccfcfcccc
def cw291 : Nat := 0xffffffff0f0f0000
def cw292 : Nat := 0x5555505055555050
def cw293 : Nat := 0x3333303033333030
def cw294 : Nat := 0xff00f000ff00f0
def cw295 : Nat := 0xfffff0f0
def cw296 : Nat := 0xaaaaaaaaaaaaa0a0
def cw297 : Nat := 0xff00ff00ff00f000
def cw298 : Nat := 0xfffffffffffff0f0
def cw299 : Nat := 0xaaaaaaaa0a0a0a0a
def cw300 : Nat := 0xff00ff000f000f00
def cw301 : Nat := 0xffff00000f0f0000
def cw302 : Nat := 0xaaaa0000aaaaa0a0
def cw303 : Nat := 0xff000000ff00f000
def cw304 : Nat := 0xffff0000fffff0f0
def cw305 : Nat := 0xa0a0a0a0aaaaaaaa
def cw306 : Nat := 0xc0c0c0c0cccccccc
def cw307 : Nat := 0x8a8a8a8a88888888
def cw308 : Nat := 0xcf00cf00cc00cc00
def cw309 : Nat := 0xcfcfcfcfcccccccc
def cw310 : Nat := 0xf000f000ff00ff00
def cw311 : Nat := 0xff00ff00f000f0
def cw312 : Nat := 0xffff0000f0f00000
def cw313 : Nat := 0x5555555550505050
def cw314 : Nat := 0xffff0000f0f0
def cw315 : Nat := 0xccccccccc0c0c0c0
def cw316 : Nat := 0xffffccccffffc0c0
def cw317 : Nat := 0x3333333330303030
def cw318 : Nat := 0xffccccccf0c0c0c0
def cw319 : Nat := 0xffffff00f0f0f000
def cw320 : Nat := 0xffffccccfcfccccc
def cw321 : Nat := 0xaaaaaa00aaaaaa
def cw322 : Nat := 0xaa888888aa888888
def cw323 : Nat := 0xf0f0f000f0f0f0
def cw324 : Nat := 0xfff0f0f0fff0f0f0
def cw325 : Nat := 0xaaaa00aaaaaa00aa
def cw326 : Nat := 0xf0f0fff0f0f0fff0
def cw327 : Nat := 0x3333330033333300
def cw328 : Nat := 0xaa00aaaaaaaaaa
def cw329 : Nat := 0xcc00cccccccccc
def cw330 : Nat := 0xffccffcccccccccc
def cw331 : Nat := 0xaaa0aaa0a0a0a0a0
def cw332 : Nat := 0xaaaaaaaa00aa00aa
def cw333 : Nat := 0xccccccccffccffcc
def cw334 : Nat := 0xf0f0f0f0f000f00
def cw335 : Nat := 0xaaaaaaaaaaaa
def cw336 : Nat := 0xaaaa888888888888
def cw337 : Nat := 0xff00cc00cc00cc00
def cw338 : Nat := 0xffffcccccccccccc
def cw339 : Nat := 0xaaaaa0a0a0a0a0a0
def cw340 : Nat := 0xff00f000f000f000
def cw341 : Nat := 0xfffff0f0f0f0f0f0
def cw342 : Nat := 0x3333333333330000
def cw343 : Nat := 0xf0f0f0f0f0f0000
def cw344 : Nat := 0xff00ff00ff000000
def cCtx := makeCtx targetRest []
def t0 : BTree (Nat × List Nat) := .empty
theorem vt0 : ValidTree targetRest t0 := fun _ _ _ h => by cases h
theorem fc : factsN targetRest 0 = true := by decide +kernel
def b0 : List (Nat × List Nat × List Nat) := [(9,[cw0,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw7,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(7,[cw1,cw2,cw3,cw4,cw5,cw8,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw9,cw6,cw10],[6]),
(8,[cw1,cw2,cw3,cw11,cw4,cw5,cw6],[]),
(6,[cw1,cw2,cw3,cw4,cw12,cw5,cw6],[]),
(7,[cw1,cw2,cw3,cw4,cw13,cw5,cw9,cw6],[12]),
(8,[cw1,cw2,cw3,cw14,cw4,cw5,cw9,cw6],[14]),
(9,[cw1,cw2,cw3,cw4,cw5,cw9,cw6],[4,8,10,16]),
(9,[cw15,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw16,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw17],[22]),
(9,[cw18,cw19,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw20,cw18,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw18,cw1,cw21,cw3,cw4,cw5,cw6],[]),
(8,[cw18,cw1,cw2,cw3,cw22,cw4,cw5,cw6],[]),
(8,[cw23,cw18,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw18,cw24,cw1,cw2,cw3,cw4,cw5,cw6],[4,30,32,34]),
(8,[cw18,cw1,cw25,cw3,cw4,cw5,cw6],[]),
(7,[cw26,cw1,cw2,cw3,cw4,cw5,cw6],[])]
def t20 := insertBatch 0 t0 b0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb0 : checkBatch cCtx 0 t0 b0 = true := by decide +kernel
theorem vt20 : ValidTree targetRest t20 := extendValidTree_raw targetRest 0 [] 0 t0 b0 restValid_nil fc vt0 cb0
def b20 : List (Nat × List Nat × List Nat) := [(8,[cw18,cw1,cw2,cw3,cw27,cw4,cw5,cw6],[40]),
(9,[cw18,cw28,cw1,cw2,cw3,cw4,cw5,cw6],[22,38,42]),
(9,[cw29,cw18,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw30,cw4,cw5,cw6],[]),
(8,[cw18,cw1,cw3,cw31,cw4,cw5,cw6],[]),
(9,[cw18,cw1,cw2,cw32,cw3,cw4,cw5,cw6],[48,50]),
(9,[cw33,cw18,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw34,cw4,cw5,cw6],[]),
(8,[cw18,cw1,cw3,cw35,cw4,cw5,cw6],[]),
(9,[cw18,cw1,cw2,cw36,cw3,cw4,cw5,cw6],[56,58]),
(9,[cw37,cw18,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw18,cw1,cw2,cw3,cw38,cw4,cw5,cw6],[]),
(9,[cw18,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[8,64]),
(8,[cw1,cw2,cw3,cw4,cw39,cw5,cw6],[]),
(9,[cw18,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[68]),
(8,[cw1,cw2,cw3,cw4,cw41,cw5,cw6],[]),
(8,[cw18,cw1,cw2,cw3,cw4,cw13,cw5,cw6],[14]),
(9,[cw18,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[72,16,74]),
(8,[cw1,cw2,cw3,cw4,cw5,cw42,cw6],[]),
(8,[cw43,cw18,cw1,cw2,cw3,cw4,cw5,cw6],[])]
def t40 := insertBatch 20 t20 b20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb20 : checkBatch cCtx 20 t20 b20 = true := by decide +kernel
theorem vt40 : ValidTree targetRest t40 := extendValidTree_raw targetRest 0 [] 20 t20 b20 restValid_nil fc vt20 cb20
def b40 : List (Nat × List Nat × List Nat) := [(9,[cw18,cw1,cw2,cw3,cw4,cw44,cw5,cw6],[78,80]),
(10,[cw18,cw1,cw2,cw3,cw4,cw5,cw6],[2,18,20,24,26,28,36,44,46,52,54,60,62,66,70,76,82]),
(9,[cw1,cw2,cw45,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw46,cw4,cw5,cw6],[]),
(9,[cw47,cw1,cw2,cw3,cw4,cw5,cw6],[4,88]),
(8,[cw1,cw2,cw3,cw48,cw4,cw5,cw6],[]),
(9,[cw49,cw1,cw2,cw3,cw4,cw5,cw6],[22,92]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw50],[]),
(9,[cw51,cw19,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw20,cw51,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw51,cw1,cw2,cw3,cw22,cw4,cw5,cw6],[]),
(9,[cw51,cw24,cw1,cw2,cw3,cw4,cw5,cw6],[102]),
(9,[cw52,cw51,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw29,cw51,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw53,cw51,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw54,cw3,cw4,cw5,cw6],[]),
(9,[cw51,cw1,cw2,cw3,cw4,cw55,cw5,cw6],[112]),
(9,[cw51,cw1,cw2,cw36,cw3,cw4,cw5,cw6],[]),
(9,[cw37,cw51,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw51,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[])]
def t60 := insertBatch 40 t40 b40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb40 : checkBatch cCtx 40 t40 b40 = true := by decide +kernel
theorem vt60 : ValidTree targetRest t60 := extendValidTree_raw targetRest 0 [] 40 t40 b40 restValid_nil fc vt40 cb40
def b60 : List (Nat × List Nat × List Nat) := [(9,[cw56,cw51,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw51,cw1,cw2,cw57,cw3,cw4,cw5,cw6],[]),
(9,[cw51,cw1,cw2,cw3,cw4,cw5,cw58,cw6],[124]),
(9,[cw59,cw51,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw60,cw3,cw4,cw5,cw6],[]),
(9,[cw51,cw1,cw2,cw3,cw4,cw5,cw6,cw61],[130]),
(9,[cw51,cw1,cw2,cw3,cw4,cw5,cw6,cw62],[]),
(10,[cw51,cw1,cw2,cw3,cw4,cw5,cw6],[86,90,94,96,98,100,104,106,108,110,114,116,118,120,122,126,128,132,134]),
(9,[cw63,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw56,cw1,cw2,cw64,cw3,cw4,cw5,cw6],[]),
(6,[cw1,cw2,cw3,cw65,cw4,cw5,cw6],[]),
(7,[cw1,cw2,cw64,cw57,cw3,cw4,cw5,cw6],[142]),
(8,[cw1,cw2,cw64,cw3,cw4,cw5,cw58,cw6],[144]),
(9,[cw1,cw2,cw64,cw3,cw4,cw5,cw6],[140,146]),
(8,[cw1,cw2,cw66,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw67,cw3,cw4,cw5,cw6,cw10],[150]),
(9,[cw56,cw1,cw2,cw67,cw3,cw4,cw5,cw6],[140]),
(8,[cw1,cw2,cw67,cw57,cw3,cw4,cw5,cw6],[144]),
(9,[cw1,cw2,cw67,cw3,cw4,cw5,cw58,cw6],[146,156]),
(8,[cw1,cw2,cw68,cw3,cw4,cw5,cw6],[])]
def t80 := insertBatch 60 t60 b60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb60 : checkBatch cCtx 60 t60 b60 = true := by decide +kernel
theorem vt80 : ValidTree targetRest t80 := extendValidTree_raw targetRest 0 [] 60 t60 b60 restValid_nil fc vt60 cb60
def b80 : List (Nat × List Nat × List Nat) := [(9,[cw59,cw1,cw2,cw67,cw3,cw4,cw5,cw6],[160]),
(8,[cw1,cw2,cw69,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw67,cw3,cw4,cw5,cw6,cw62],[164]),
(10,[cw1,cw2,cw67,cw3,cw4,cw5,cw6],[138,148,152,154,158,162,166]),
(9,[cw70,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw71,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw72,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw73,cw6],[174]),
(8,[cw74,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(7,[cw1,cw2,cw3,cw4,cw5,cw75,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw76,cw6,cw77],[180]),
(6,[cw1,cw2,cw3,cw4,cw78,cw5,cw6],[]),
(7,[cw1,cw2,cw3,cw4,cw79,cw5,cw6,cw77],[184]),
(8,[cw1,cw2,cw3,cw40,cw4,cw5,cw6,cw77],[186]),
(8,[cw1,cw2,cw3,cw80,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw77],[178,182,188,190]),
(7,[cw81,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw19,cw1,cw2,cw21,cw3,cw4,cw5,cw6],[194]),
(8,[cw19,cw1,cw2,cw22,cw4,cw5,cw6],[]),
(9,[cw19,cw24,cw1,cw2,cw3,cw4,cw5,cw6],[174,196,198])]
def t100 := insertBatch 80 t80 b80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb80 : checkBatch cCtx 80 t80 b80 = true := by decide +kernel
theorem vt100 : ValidTree targetRest t100 := extendValidTree_raw targetRest 0 [] 80 t80 b80 restValid_nil fc vt80 cb80
def b100 : List (Nat × List Nat × List Nat) := [(9,[cw52,cw19,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw19,cw1,cw2,cw25,cw3,cw4,cw5,cw6],[]),
(8,[cw19,cw1,cw2,cw27,cw4,cw5,cw6],[]),
(8,[cw82,cw19,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw19,cw28,cw1,cw2,cw3,cw4,cw5,cw6],[178,204,206,208]),
(8,[cw1,cw2,cw83,cw3,cw4,cw5,cw6],[]),
(8,[cw19,cw1,cw2,cw84,cw4,cw5,cw6],[]),
(9,[cw19,cw1,cw85,cw2,cw3,cw4,cw5,cw6],[212,214]),
(9,[cw86,cw19,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw19,cw1,cw2,cw3,cw87,cw4,cw5,cw6],[]),
(9,[cw19,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[182,220]),
(8,[cw1,cw2,cw88,cw3,cw4,cw5,cw6],[]),
(8,[cw19,cw1,cw2,cw89,cw4,cw5,cw6],[]),
(9,[cw19,cw1,cw90,cw2,cw3,cw4,cw5,cw6],[224,226]),
(9,[cw91,cw19,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw92,cw5,cw6],[]),
(8,[cw19,cw1,cw2,cw3,cw4,cw79,cw5,cw6],[186]),
(9,[cw19,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[232,188,234]),
(8,[cw1,cw2,cw3,cw4,cw93,cw5,cw6],[]),
(9,[cw19,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[238])]
def t120 := insertBatch 100 t100 b100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb100 : checkBatch cCtx 100 t100 b100 = true := by decide +kernel
theorem vt120 : ValidTree targetRest t120 := extendValidTree_raw targetRest 0 [] 100 t100 b100 restValid_nil fc vt100 cb100
def b120 : List (Nat × List Nat × List Nat) := [(8,[cw1,cw2,cw3,cw4,cw5,cw94,cw6],[]),
(8,[cw43,cw19,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw19,cw1,cw2,cw3,cw4,cw44,cw5,cw6],[242,244]),
(10,[cw19,cw1,cw2,cw3,cw4,cw5,cw6],[170,172,176,192,26,98,200,202,210,216,218,222,228,230,236,240,246]),
(9,[cw1,cw2,cw3,cw95,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw96,cw4,cw5,cw6],[]),
(9,[cw97,cw1,cw2,cw3,cw4,cw5,cw6],[174,252]),
(9,[cw1,cw2,cw3,cw4,cw5,cw98,cw6],[]),
(8,[cw1,cw2,cw3,cw99,cw4,cw5,cw6],[]),
(9,[cw100,cw1,cw2,cw3,cw4,cw5,cw6],[178,258]),
(9,[cw52,cw20,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw20,cw1,cw2,cw25,cw3,cw4,cw5,cw6],[]),
(9,[cw20,cw28,cw1,cw2,cw3,cw4,cw5,cw6],[264]),
(9,[cw29,cw20,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw101,cw20,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw102,cw4,cw5,cw6],[]),
(9,[cw20,cw1,cw2,cw3,cw4,cw103,cw5,cw6],[272]),
(9,[cw20,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[]),
(9,[cw20,cw1,cw90,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw20,cw91,cw1,cw2,cw3,cw4,cw5,cw6],[])]
def t140 := insertBatch 120 t120 b120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb120 : checkBatch cCtx 120 t120 b120 = true := by decide +kernel
theorem vt140 : ValidTree targetRest t140 := extendValidTree_raw targetRest 0 [] 120 t120 b120 restValid_nil fc vt120 cb120
def b140 : List (Nat × List Nat × List Nat) := [(9,[cw56,cw20,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw104,cw4,cw5,cw6],[]),
(9,[cw20,cw1,cw2,cw3,cw4,cw5,cw58,cw6],[284]),
(9,[cw59,cw20,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw20,cw1,cw105,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw20,cw1,cw2,cw3,cw4,cw5,cw6,cw61],[290]),
(9,[cw20,cw1,cw2,cw3,cw4,cw5,cw6,cw62],[]),
(10,[cw20,cw1,cw2,cw3,cw4,cw5,cw6],[250,254,256,260,28,100,262,266,268,270,274,276,278,280,282,286,288,292,294]),
(8,[cw1,cw2,cw3,cw106,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw107,cw4,cw5,cw76,cw6],[298]),
(8,[cw59,cw1,cw2,cw3,cw108,cw4,cw5,cw6],[]),
(6,[cw1,cw2,cw3,cw109,cw4,cw5,cw6],[]),
(7,[cw1,cw105,cw2,cw3,cw108,cw4,cw5,cw6],[304]),
(8,[cw1,cw2,cw3,cw108,cw4,cw5,cw6,cw61],[306]),
(9,[cw1,cw2,cw3,cw108,cw4,cw5,cw6],[302,308]),
(9,[cw110,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw111,cw4,cw5,cw6],[]),
(9,[cw56,cw1,cw2,cw3,cw107,cw4,cw5,cw6],[314]),
(9,[cw59,cw1,cw2,cw3,cw107,cw4,cw5,cw6],[302]),
(8,[cw1,cw105,cw2,cw3,cw107,cw4,cw5,cw6],[306])]
def t160 := insertBatch 140 t140 b140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb140 : checkBatch cCtx 140 t140 b140 = true := by decide +kernel
theorem vt160 : ValidTree targetRest t160 := extendValidTree_raw targetRest 0 [] 140 t140 b140 restValid_nil fc vt140 cb140
def b160 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw107,cw4,cw5,cw6,cw61],[320,308]),
(8,[cw1,cw2,cw3,cw112,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw107,cw4,cw5,cw6,cw62],[324]),
(10,[cw1,cw2,cw3,cw107,cw4,cw5,cw6],[300,310,312,316,318,322,326]),
(9,[cw52,cw24,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw52,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw113,cw23,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw113,cw24,cw1,cw2,cw3,cw4,cw5,cw6],[334]),
(9,[cw1,cw2,cw21,cw3,cw4,cw5,cw6],[30,4,196]),
(8,[cw1,cw2,cw21,cw3,cw4,cw114,cw5,cw6],[]),
(9,[cw24,cw1,cw2,cw21,cw3,cw4,cw5,cw6],[340]),
(9,[cw1,cw2,cw3,cw22,cw4,cw5,cw6],[32,102,198,174]),
(9,[cw23,cw1,cw2,cw3,cw4,cw5,cw6],[34]),
(9,[cw23,cw24,cw1,cw2,cw3,cw4,cw5,cw6],[334]),
(9,[cw24,cw1,cw2,cw3,cw4,cw114,cw5,cw6],[340]),
(8,[cw1,cw2,cw3,cw4,cw5,cw76,cw6,cw115],[]),
(8,[cw1,cw2,cw3,cw14,cw4,cw5,cw115],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw115],[352,354]),
(8,[cw1,cw2,cw116,cw3,cw4,cw5,cw6],[]),
(9,[cw24,cw1,cw85,cw2,cw3,cw4,cw5,cw6],[358])]
def t180 := insertBatch 160 t160 b160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb160 : checkBatch cCtx 160 t160 b160 = true := by decide +kernel
theorem vt180 : ValidTree targetRest t180 := extendValidTree_raw targetRest 0 [] 160 t160 b160 restValid_nil fc vt160 cb160
def b180 : List (Nat × List Nat × List Nat) := [(8,[cw1,cw117,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw118,cw24,cw1,cw2,cw3,cw4,cw5,cw6],[362]),
(9,[cw24,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[352]),
(8,[cw1,cw2,cw119,cw3,cw4,cw5,cw6],[]),
(9,[cw24,cw1,cw90,cw2,cw3,cw4,cw5,cw6],[368]),
(8,[cw1,cw2,cw3,cw120,cw4,cw5,cw6],[]),
(9,[cw24,cw1,cw2,cw32,cw3,cw4,cw5,cw6],[372]),
(8,[cw1,cw2,cw3,cw4,cw121,cw5,cw6],[]),
(9,[cw24,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[376,354]),
(10,[cw24,cw1,cw2,cw3,cw4,cw5,cw6],[330,332,336,338,342,344,346,348,350,356,36,104,200,330,360,364,366,370,374,378]),
(9,[cw1,cw2,cw122,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw123,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw124,cw6],[]),
(9,[cw52,cw86,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw52,cw33,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw125,cw52,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw52,cw126,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw52,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[]),
(9,[cw52,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[]),
(10,[cw52,cw1,cw2,cw3,cw4,cw5,cw6],[330,380,90,382,254,384,386,106,202,262,330,388,390,392,394,396,398])]
def t200 := insertBatch 180 t180 b180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb180 : checkBatch cCtx 180 t180 b180 = true := by decide +kernel
theorem vt200 : ValidTree targetRest t200 := extendValidTree_raw targetRest 0 [] 180 t180 b180 restValid_nil fc vt180 cb180
def b200 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw127],[]),
(9,[cw101,cw128,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw128,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[362]),
(9,[cw129,cw128,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw59,cw128,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw128,cw1,cw2,cw3,cw4,cw5,cw6],[380,402,404,406,408,410]),
(8,[cw1,cw2,cw3,cw4,cw5,cw130,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw131,cw6,cw10],[414]),
(8,[cw1,cw2,cw3,cw4,cw5,cw132,cw6],[]),
(9,[cw59,cw1,cw2,cw3,cw4,cw5,cw131,cw6],[418]),
(9,[cw1,cw2,cw3,cw4,cw5,cw133,cw6],[]),
(10,[cw1,cw2,cw3,cw4,cw5,cw131,cw6],[416,420,400,422]),
(9,[cw29,cw28,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw29,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw25,cw3,cw4,cw5,cw6],[38,22,204,264]),
(8,[cw134,cw82,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw134,cw28,cw1,cw2,cw3,cw4,cw5,cw6],[432]),
(9,[cw1,cw2,cw3,cw27,cw4,cw5,cw6],[42,206,178]),
(8,[cw1,cw2,cw3,cw27,cw4,cw135,cw5,cw6],[]),
(9,[cw28,cw1,cw2,cw3,cw27,cw4,cw5,cw6],[438])]
def t220 := insertBatch 200 t200 b200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb200 : checkBatch cCtx 200 t200 b200 = true := by decide +kernel
theorem vt220 : ValidTree targetRest t220 := extendValidTree_raw targetRest 0 [] 200 t200 b200 restValid_nil fc vt200 cb200
def b220 : List (Nat × List Nat × List Nat) := [(9,[cw82,cw1,cw2,cw3,cw4,cw5,cw6],[208]),
(9,[cw82,cw28,cw1,cw2,cw3,cw4,cw5,cw6],[432]),
(9,[cw28,cw1,cw2,cw3,cw4,cw135,cw5,cw6],[438]),
(8,[cw1,cw2,cw3,cw4,cw5,cw136,cw6,cw10],[]),
(8,[cw1,cw2,cw3,cw40,cw4,cw136,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw136,cw6],[448,450]),
(8,[cw1,cw2,cw137,cw3,cw4,cw5,cw6],[]),
(9,[cw28,cw1,cw85,cw2,cw3,cw4,cw5,cw6],[454]),
(8,[cw1,cw2,cw3,cw138,cw4,cw5,cw6],[]),
(9,[cw28,cw1,cw2,cw32,cw3,cw4,cw5,cw6],[458]),
(8,[cw1,cw2,cw3,cw139,cw4,cw5,cw6],[]),
(9,[cw28,cw1,cw2,cw36,cw3,cw4,cw5,cw6],[462]),
(8,[cw1,cw140,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw125,cw28,cw1,cw2,cw3,cw4,cw5,cw6],[466]),
(9,[cw28,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[448]),
(8,[cw1,cw2,cw3,cw4,cw141,cw5,cw6],[]),
(9,[cw28,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[472,450]),
(10,[cw28,cw1,cw2,cw3,cw4,cw5,cw6],[426,428,430,434,436,440,442,444,446,452,44,210,266,426,456,460,464,468,470,474]),
(9,[cw1,cw2,cw142,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw143,cw4,cw5,cw6],[])]
def t240 := insertBatch 220 t220 b220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb220 : checkBatch cCtx 220 t220 b220 = true := by decide +kernel
theorem vt240 : ValidTree targetRest t240 := extendValidTree_raw targetRest 0 [] 220 t220 b220 restValid_nil fc vt220 cb220
def b240 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw4,cw144,cw5,cw6],[]),
(9,[cw29,cw86,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw29,cw118,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw29,cw145,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw29,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[]),
(9,[cw29,cw33,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw29,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[]),
(10,[cw29,cw1,cw2,cw3,cw4,cw5,cw6],[426,476,94,478,260,480,482,46,108,268,426,484,486,488,490,492,494]),
(9,[cw1,cw2,cw3,cw4,cw5,cw146,cw6],[]),
(9,[cw53,cw147,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw148,cw147,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw147,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[466]),
(9,[cw56,cw147,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw147,cw1,cw2,cw3,cw4,cw5,cw6],[498,476,500,502,504,506]),
(8,[cw1,cw2,cw3,cw4,cw5,cw149,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw76,cw6,cw150],[510]),
(8,[cw1,cw2,cw3,cw4,cw5,cw151,cw6],[]),
(9,[cw56,cw1,cw2,cw3,cw4,cw5,cw6,cw150],[514]),
(9,[cw1,cw2,cw3,cw4,cw152,cw5,cw6],[]),
(10,[cw1,cw2,cw3,cw4,cw5,cw6,cw150],[512,516,518,496])]
def t260 := insertBatch 240 t240 b240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb240 : checkBatch cCtx 240 t240 b240 = true := by decide +kernel
theorem vt260 : ValidTree targetRest t260 := extendValidTree_raw targetRest 0 [] 240 t240 b240 restValid_nil fc vt240 cb240
def b260 : List (Nat × List Nat × List Nat) := [(8,[cw153,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[]),
(8,[cw153,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[]),
(9,[cw153,cw1,cw2,cw3,cw4,cw5,cw6],[522,524]),
(9,[cw154,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw155,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw156,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw157,cw6],[530,532]),
(8,[cw158,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw159,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw160],[536,538]),
(8,[cw1,cw2,cw3,cw4,cw161,cw5,cw6],[]),
(9,[cw1,cw162,cw2,cw3,cw40,cw4,cw5,cw6],[522,542]),
(8,[cw1,cw2,cw3,cw4,cw163,cw5,cw6],[]),
(9,[cw1,cw162,cw2,cw3,cw14,cw4,cw5,cw6],[524,546]),
(10,[cw1,cw162,cw2,cw3,cw4,cw5,cw6],[526,528,534,540,544,548]),
(9,[cw164,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(6,[cw1,cw2,cw3,cw165,cw4,cw5,cw6],[]),
(7,[cw166,cw1,cw2,cw3,cw167,cw4,cw5,cw6],[554]),
(8,[cw1,cw2,cw3,cw167,cw4,cw5,cw6,cw62],[556]),
(9,[cw1,cw2,cw3,cw167,cw4,cw5,cw6],[558])]
def t280 := insertBatch 260 t260 b260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb260 : checkBatch cCtx 260 t260 b260 = true := by decide +kernel
theorem vt280 : ValidTree targetRest t280 := extendValidTree_raw targetRest 0 [] 260 t260 b260 restValid_nil fc vt260 cb260
def b280 : List (Nat × List Nat × List Nat) := [(9,[cw168,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw169,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw170,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw170,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw171,cw6],[564,566,568]),
(9,[cw172,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw173,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw174,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw174,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw175],[574,576,578]),
(9,[cw56,cw1,cw2,cw3,cw176,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw177,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw176,cw4,cw5,cw58,cw6],[584]),
(9,[cw59,cw1,cw2,cw3,cw176,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw178,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw176,cw4,cw5,cw6,cw61],[590]),
(8,[cw166,cw1,cw2,cw3,cw176,cw4,cw5,cw6],[556]),
(9,[cw1,cw2,cw3,cw176,cw4,cw5,cw6,cw62],[594,558]),
(10,[cw1,cw2,cw3,cw176,cw4,cw5,cw6],[552,560,562,570,572,580,582,586,588,592,596]),
(8,[cw179,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[])]
def t300 := insertBatch 280 t280 b280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb280 : checkBatch cCtx 280 t280 b280 = true := by decide +kernel
theorem vt300 : ValidTree targetRest t300 := extendValidTree_raw targetRest 0 [] 280 t280 b280 restValid_nil fc vt280 cb280
def b300 : List (Nat × List Nat × List Nat) := [(9,[cw179,cw1,cw2,cw3,cw4,cw5,cw6],[600]),
(8,[cw179,cw180,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw179,cw1,cw85,cw2,cw3,cw4,cw5,cw6],[604]),
(8,[cw1,cw2,cw181,cw3,cw4,cw5,cw182,cw6],[]),
(9,[cw1,cw85,cw2,cw181,cw3,cw4,cw5,cw6],[608]),
(8,[cw1,cw2,cw3,cw84,cw4,cw5,cw76,cw6],[]),
(9,[cw1,cw2,cw3,cw84,cw4,cw5,cw6],[214,612]),
(9,[cw86,cw1,cw85,cw2,cw3,cw5,cw6],[]),
(9,[cw86,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw180,cw1,cw85,cw2,cw3,cw4,cw5,cw6],[604]),
(8,[cw1,cw2,cw3,cw40,cw4,cw182,cw6],[]),
(8,[cw1,cw2,cw3,cw87,cw4,cw5,cw6],[]),
(7,[cw183,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw14,cw4,cw5,cw182,cw6],[626]),
(9,[cw1,cw2,cw3,cw4,cw5,cw182,cw6],[622,624,628]),
(9,[cw1,cw85,cw2,cw3,cw4,cw5,cw182,cw6],[608]),
(8,[cw1,cw2,cw3,cw40,cw4,cw5,cw6,cw184],[]),
(8,[cw56,cw1,cw2,cw3,cw4,cw5,cw6,cw184],[]),
(8,[cw1,cw2,cw3,cw14,cw4,cw5,cw184],[]),
(8,[cw1,cw2,cw3,cw185,cw4,cw5,cw6],[])]
def t320 := insertBatch 300 t300 b300
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb300 : checkBatch cCtx 300 t300 b300 = true := by decide +kernel
theorem vt320 : ValidTree targetRest t320 := extendValidTree_raw targetRest 0 [] 300 t300 b300 restValid_nil fc vt300 cb300
def b320 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw184],[634,636,638,640]),
(8,[cw1,cw2,cw3,cw4,cw186,cw5,cw6],[]),
(9,[cw145,cw1,cw85,cw2,cw3,cw4,cw5,cw6],[644]),
(9,[cw1,cw85,cw2,cw3,cw4,cw5,cw76,cw6],[612]),
(8,[cw1,cw2,cw3,cw187,cw4,cw5,cw6],[]),
(9,[cw1,cw85,cw2,cw36,cw3,cw4,cw5,cw6],[650]),
(9,[cw1,cw85,cw2,cw3,cw40,cw4,cw5,cw6],[600,624,622,634]),
(9,[cw56,cw1,cw85,cw2,cw3,cw4,cw5,cw6],[636]),
(9,[cw1,cw85,cw2,cw3,cw14,cw4,cw5,cw6],[640,628,638]),
(10,[cw1,cw85,cw2,cw3,cw4,cw5,cw6],[602,606,610,216,360,456,614,616,618,620,630,632,642,616,646,648,652,654,656,658]),
(9,[cw1,cw2,cw3,cw188,cw4,cw5,cw6],[]),
(9,[cw101,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[644]),
(9,[cw101,cw37,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw101,cw1,cw2,cw3,cw4,cw5,cw6],[660,662,270,404,664,666]),
(9,[cw1,cw189,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw190,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw191,cw1,cw2,cw3,cw4,cw5,cw6],[672,624]),
(9,[cw1,cw2,cw3,cw4,cw5,cw192,cw6],[]),
(8,[cw193,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw194,cw1,cw2,cw3,cw4,cw5,cw6],[678,640])]
def t340 := insertBatch 320 t320 b320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb320 : checkBatch cCtx 320 t320 b320 = true := by decide +kernel
theorem vt340 : ValidTree targetRest t340 := extendValidTree_raw targetRest 0 [] 320 t320 b320 restValid_nil fc vt320 cb320
def b340 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw195],[]),
(9,[cw125,cw86,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw126,cw86,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw86,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[]),
(9,[cw56,cw86,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw86,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[]),
(9,[cw59,cw86,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw86,cw1,cw2,cw3,cw4,cw5,cw6],[670,616,660,674,676,680,682,218,388,484,616,684,686,688,690,692,694]),
(9,[cw1,cw2,cw196,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw197,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw103,cw5,cw6,cw10],[700]),
(10,[cw1,cw2,cw3,cw4,cw103,cw5,cw6],[274,696,698,702]),
(9,[cw198,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw199,cw4,cw5,cw6],[]),
(7,[cw1,cw2,cw3,cw4,cw5,cw200,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw76,cw6,cw10],[710]),
(9,[cw1,cw2,cw3,cw4,cw5,cw76,cw6],[4,712,624]),
(9,[cw1,cw2,cw3,cw4,cw5,cw201,cw6],[]),
(8,[cw202,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw203,cw4,cw5,cw6],[])]
def t360 := insertBatch 340 t340 b340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb340 : checkBatch cCtx 340 t340 b340 = true := by decide +kernel
theorem vt360 : ValidTree targetRest t360 := extendValidTree_raw targetRest 0 [] 340 t340 b340 restValid_nil fc vt340 cb340
def b360 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw204],[718,720]),
(9,[cw118,cw33,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw205,cw3,cw4,cw5,cw6],[]),
(9,[cw118,cw1,cw2,cw36,cw3,cw4,cw5,cw6],[726]),
(8,[cw206,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw118,cw37,cw1,cw2,cw3,cw4,cw5,cw6],[730]),
(9,[cw118,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[712]),
(10,[cw118,cw1,cw2,cw3,cw4,cw5,cw6],[706,708,714,716,722,364,486,724,728,732,734]),
(9,[cw207,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw208,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw209,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw210,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw211,cw4,cw5,cw6],[742,744]),
(9,[cw1,cw212,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw213,cw6],[]),
(9,[cw145,cw1,cw90,cw2,cw3,cw4,cw5,cw6],[750]),
(8,[cw214,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw129,cw145,cw1,cw2,cw3,cw4,cw5,cw6],[754]),
(9,[cw33,cw145,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw145,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[712])]
def t380 := insertBatch 360 t360 b360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb360 : checkBatch cCtx 360 t360 b360 = true := by decide +kernel
theorem vt380 : ValidTree targetRest t380 := extendValidTree_raw targetRest 0 [] 360 t360 b360 restValid_nil fc vt360 cb360
def b380 : List (Nat × List Nat × List Nat) := [(10,[cw145,cw1,cw2,cw3,cw4,cw5,cw6],[738,714,740,746,748,488,646,752,756,758,760]),
(8,[cw7,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[]),
(9,[cw7,cw1,cw2,cw3,cw4,cw5,cw6],[764]),
(8,[cw7,cw1,cw2,cw3,cw87,cw4,cw5,cw6],[]),
(8,[cw215,cw7,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw7,cw1,cw2,cw3,cw4,cw5,cw216,cw6],[]),
(9,[cw7,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[768,770,772]),
(8,[cw217,cw1,cw2,cw3,cw87,cw4,cw5,cw6],[]),
(8,[cw218,cw217,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw217,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[766,776,778]),
(8,[cw1,cw2,cw3,cw89,cw4,cw5,cw76,cw6],[]),
(9,[cw1,cw90,cw2,cw3,cw4,cw5,cw76,cw6],[782,754]),
(9,[cw129,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[750]),
(9,[cw33,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw219,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw55,cw5,cw76,cw6],[790]),
(8,[cw1,cw2,cw3,cw4,cw5,cw76,cw6,cw220],[]),
(9,[cw1,cw2,cw36,cw3,cw4,cw5,cw76,cw6],[730,794]),
(9,[cw37,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[726]),
(9,[cw1,cw2,cw221,cw3,cw4,cw5,cw6],[])]
def t400 := insertBatch 380 t380 b380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb380 : checkBatch cCtx 380 t380 b380 = true := by decide +kernel
theorem vt400 : ValidTree targetRest t400 := extendValidTree_raw targetRest 0 [] 380 t380 b380 restValid_nil fc vt380 cb380
def b400 : List (Nat × List Nat × List Nat) := [(8,[cw1,cw2,cw3,cw4,cw5,cw76,cw6,cw222],[710]),
(8,[cw1,cw2,cw221,cw3,cw87,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw221,cw3,cw4,cw5,cw216,cw6],[710]),
(9,[cw1,cw2,cw221,cw3,cw4,cw5,cw76,cw6],[802,804,806]),
(9,[cw223,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw224,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[710]),
(8,[cw215,cw223,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw223,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[812,814]),
(9,[cw125,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[712]),
(9,[cw126,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[712]),
(8,[cw1,cw2,cw3,cw4,cw5,cw200,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw200,cw76,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw200,cw6,cw10],[]),
(8,[cw225,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[822]),
(9,[cw1,cw2,cw3,cw4,cw5,cw76,cw6,cw10],[822,824,826,812,828]),
(9,[cw1,cw2,cw3,cw87,cw4,cw5,cw6],[220]),
(9,[cw1,cw2,cw3,cw87,cw4,cw5,cw76,cw6],[768,776,804]),
(9,[cw215,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[832,770,814]),
(7,[cw1,cw2,cw3,cw4,cw226,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw13,cw5,cw76,cw6],[838])]
def t420 := insertBatch 400 t400 b400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb400 : checkBatch cCtx 400 t400 b400 = true := by decide +kernel
theorem vt420 : ValidTree targetRest t420 := extendValidTree_raw targetRest 0 [] 400 t400 b400 restValid_nil fc vt400 cb400
def b420 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw14,cw4,cw5,cw76,cw6],[764,840]),
(9,[cw59,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw227,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw76,cw6,cw61],[846]),
(9,[cw1,cw2,cw3,cw4,cw5,cw216,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw76,cw228,cw6],[822]),
(9,[cw1,cw2,cw3,cw4,cw5,cw216,cw76,cw6],[772,852,806]),
(9,[cw218,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw218,cw1,cw2,cw3,cw4,cw5,cw76,cw6],[812,778]),
(8,[cw229,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw229,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw230,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw231],[860,862,864]),
(10,[cw1,cw2,cw3,cw4,cw5,cw76,cw6],[222,276,300,366,406,766,774,90,780,490,512,648,664,784,786,788,792,796,798,800,808,810,816,570,818,820,830,832,834,674,836,842,844,848,850,854,856,858,866]),
(9,[cw129,cw1,cw90,cw3,cw4,cw5,cw6],[]),
(9,[cw129,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw232,cw1,cw90,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw89,cw4,cw5,cw6],[226,782]),
(8,[cw1,cw2,cw3,cw89,cw4,cw5,cw233,cw6],[]),
(9,[cw1,cw90,cw2,cw3,cw89,cw4,cw5,cw6],[878])]
def t440 := insertBatch 420 t420 b420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb420 : checkBatch cCtx 420 t420 b420 = true := by decide +kernel
theorem vt440 : ValidTree targetRest t440 := extendValidTree_raw targetRest 0 [] 420 t420 b420 restValid_nil fc vt420 cb420
def b440 : List (Nat × List Nat × List Nat) := [(9,[cw234,cw1,cw90,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw233,cw6,cw10],[]),
(8,[cw1,cw2,cw3,cw40,cw4,cw233,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw233,cw6],[884,886]),
(9,[cw1,cw90,cw2,cw3,cw4,cw5,cw233,cw6],[878]),
(9,[cw91,cw1,cw90,cw2,cw3,cw4,cw5],[]),
(9,[cw91,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw235,cw4,cw5,cw6],[]),
(9,[cw1,cw90,cw2,cw32,cw3,cw4,cw5,cw6],[896]),
(8,[cw1,cw2,cw3,cw236,cw4,cw5,cw6],[]),
(9,[cw1,cw90,cw2,cw36,cw3,cw4,cw5,cw6],[900]),
(8,[cw1,cw2,cw237,cw3,cw4,cw5,cw6],[]),
(9,[cw125,cw1,cw90,cw2,cw3,cw4,cw5,cw6],[904]),
(8,[cw238,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw90,cw2,cw3,cw4,cw5,cw6,cw10],[884,908]),
(8,[cw1,cw2,cw3,cw4,cw239,cw5,cw6],[]),
(9,[cw1,cw90,cw2,cw3,cw40,cw4,cw5,cw6],[912,886]),
(9,[cw56,cw1,cw90,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw1,cw90,cw2,cw3,cw4,cw5,cw6],[228,278,370,870,872,874,876,880,882,888,890,892,894,752,784,870,892,898,902,906,910,914,916]),
(9,[cw1,cw2,cw3,cw240,cw4,cw5,cw6],[])]
def t460 := insertBatch 440 t440 b440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb440 : checkBatch cCtx 440 t440 b440 = true := by decide +kernel
theorem vt460 : ValidTree targetRest t460 := extendValidTree_raw targetRest 0 [] 440 t440 b440 restValid_nil fc vt440 cb440
def b460 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw241,cw4,cw5,cw6],[]),
(9,[cw129,cw1,cw2,cw3,cw4,cw242,cw5,cw6],[]),
(8,[cw243,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw244,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw245,cw6],[926,928]),
(9,[cw129,cw1,cw2,cw3,cw4,cw5,cw245,cw6],[]),
(9,[cw129,cw1,cw2,cw3,cw4,cw5,cw246],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw246],[22,640]),
(9,[cw129,cw37,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw129,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[]),
(9,[cw129,cw56,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw129,cw1,cw2,cw3,cw4,cw5,cw6],[870,918,920,922,924,930,932,934,936,408,756,786,870,934,938,940,942]),
(9,[cw247,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw91,cw1,cw3,cw4,cw5,cw6,cw246],[]),
(9,[cw91,cw1,cw248,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw249,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw250,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw251,cw4,cw5,cw6],[952,954]),
(9,[cw91,cw1,cw2,cw3,cw251,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw252,cw6],[])]
def t480 := insertBatch 460 t460 b460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb460 : checkBatch cCtx 460 t460 b460 = true := by decide +kernel
theorem vt480 : ValidTree targetRest t480 := extendValidTree_raw targetRest 0 [] 460 t460 b460 restValid_nil fc vt460 cb460
def b480 : List (Nat × List Nat × List Nat) := [(9,[cw53,cw91,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw148,cw91,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw125,cw91,cw1,cw2,cw3,cw4,cw5,cw6],[908]),
(9,[cw91,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[904]),
(10,[cw91,cw1,cw2,cw3,cw4,cw5,cw6],[946,948,936,950,956,958,960,892,918,230,280,892,948,962,964,966,968]),
(9,[cw16,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw16,cw1,cw2,cw3,cw185,cw4,cw5,cw6],[]),
(9,[cw16,cw1,cw2,cw3,cw4,cw5,cw6,cw246],[974]),
(9,[cw253,cw1,cw2,cw3,cw4,cw5,cw6,cw246],[972]),
(9,[cw254,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw185,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw185,cw4,cw5,cw6,cw246],[974]),
(9,[cw255,cw1,cw2,cw3,cw4,cw5,cw6,cw246],[982]),
(9,[cw256,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw1,cw2,cw3,cw4,cw5,cw6,cw246],[972,976,94,978,934,948,970,948,980,580,982,984,680,986,988,866,944,934]),
(8,[cw257,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[]),
(9,[cw257,cw1,cw2,cw3,cw4,cw5,cw6],[992]),
(8,[cw257,cw258,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw257,cw1,cw2,cw32,cw3,cw4,cw5,cw6],[996]),
(8,[cw1,cw2,cw3,cw259,cw4,cw5,cw6,cw260],[])]
def t500 := insertBatch 480 t480 b480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb480 : checkBatch cCtx 480 t480 b480 = true := by decide +kernel
theorem vt500 : ValidTree targetRest t500 := extendValidTree_raw targetRest 0 [] 480 t480 b480 restValid_nil fc vt480 cb480
def b500 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw32,cw3,cw259,cw4,cw5,cw6],[1000]),
(8,[cw1,cw2,cw3,cw31,cw4,cw5,cw6,cw10],[]),
(9,[cw1,cw2,cw3,cw31,cw4,cw5,cw6],[50,1004]),
(9,[cw33,cw1,cw2,cw32,cw3,cw5,cw6],[]),
(9,[cw33,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw40,cw4,cw261,cw6],[]),
(8,[cw1,cw2,cw3,cw262,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw14,cw4,cw5,cw261,cw6],[]),
(8,[cw59,cw1,cw2,cw3,cw4,cw5,cw261,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw261,cw6],[1012,1014,1016,1018]),
(9,[cw258,cw1,cw2,cw32,cw3,cw4,cw5,cw6],[996]),
(7,[cw263,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw40,cw4,cw5,cw6,cw260],[1024]),
(8,[cw1,cw2,cw3,cw14,cw4,cw5,cw260],[]),
(8,[cw1,cw2,cw3,cw38,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw260],[1026,1028,1030]),
(9,[cw1,cw2,cw32,cw3,cw4,cw5,cw6,cw260],[1000]),
(8,[cw1,cw2,cw3,cw4,cw264,cw5,cw6],[]),
(9,[cw126,cw1,cw2,cw32,cw3,cw4,cw5,cw6],[1036]),
(9,[cw1,cw2,cw32,cw3,cw4,cw5,cw6,cw10],[1004])]
def t520 := insertBatch 500 t500 b500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb500 : checkBatch cCtx 500 t500 b500 = true := by decide +kernel
theorem vt520 : ValidTree targetRest t520 := extendValidTree_raw targetRest 0 [] 500 t500 b500 restValid_nil fc vt500 cb500
def b520 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw32,cw3,cw40,cw4,cw5,cw6],[1014,1012,1026]),
(9,[cw1,cw2,cw32,cw3,cw14,cw4,cw5,cw6],[992,1030,1016,1028]),
(9,[cw59,cw1,cw2,cw32,cw3,cw4,cw5,cw6],[1018]),
(10,[cw1,cw2,cw32,cw3,cw4,cw5,cw6],[52,994,998,1002,374,460,1006,898,1008,1010,1020,1022,1032,1034,1008,1038,1040,1042,1044,1046]),
(9,[cw1,cw2,cw265,cw3,cw4,cw5,cw6],[]),
(9,[cw53,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[1036]),
(10,[cw53,cw1,cw2,cw3,cw4,cw5,cw6],[1050,1048,110,500,962,1052]),
(9,[cw1,cw266,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw267,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw268,cw1,cw2,cw3,cw4,cw5,cw6],[1058,1014]),
(9,[cw1,cw2,cw3,cw4,cw5,cw269,cw6],[]),
(8,[cw270,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw271,cw1,cw2,cw3,cw4,cw5,cw6],[1064,1030]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw272],[]),
(9,[cw33,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[]),
(9,[cw56,cw33,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw59,cw33,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw33,cw1,cw2,cw3,cw4,cw5,cw6],[1056,1008,1048,1060,1062,1066,1068,54,390,492,724,758,788,1008,1070,1072,1074]),
(9,[cw1,cw273,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw1,cw2,cw3,cw4,cw55,cw5,cw6],[114,1078,792,1076])]
def t540 := insertBatch 520 t520 b520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb520 : checkBatch cCtx 520 t520 b520 = true := by decide +kernel
theorem vt540 : ValidTree targetRest t540 := extendValidTree_raw targetRest 0 [] 520 t520 b520 restValid_nil fc vt520 cb520
def b540 : List (Nat × List Nat × List Nat) := [(9,[cw274,cw1,cw2,cw36,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw35,cw4,cw5,cw6,cw10],[]),
(9,[cw1,cw2,cw3,cw35,cw4,cw5,cw6],[58,1084]),
(8,[cw1,cw2,cw3,cw35,cw4,cw5,cw6,cw220],[]),
(9,[cw1,cw2,cw36,cw3,cw35,cw4,cw5,cw6],[1088]),
(9,[cw148,cw1,cw2,cw36,cw4,cw5,cw6],[]),
(9,[cw148,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw37,cw1,cw2,cw36,cw3,cw4,cw6],[]),
(9,[cw37,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw275,cw1,cw2,cw36,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw14,cw4,cw5,cw220],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw220],[794,1102]),
(9,[cw1,cw2,cw36,cw3,cw4,cw5,cw6,cw220],[1088]),
(8,[cw1,cw2,cw3,cw4,cw5,cw276,cw6],[]),
(9,[cw126,cw1,cw2,cw36,cw3,cw4,cw5,cw6],[1108]),
(8,[cw277,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw36,cw3,cw4,cw5,cw6,cw10],[1084,1112]),
(8,[cw1,cw2,cw3,cw4,cw278,cw5,cw6],[]),
(9,[cw1,cw2,cw36,cw3,cw14,cw4,cw5,cw6],[1116,1102]),
(9,[cw59,cw1,cw2,cw36,cw3,cw4,cw5,cw6],[])]
def t560 := insertBatch 540 t540 b540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb540 : checkBatch cCtx 540 t540 b540 = true := by decide +kernel
theorem vt560 : ValidTree targetRest t560 := extendValidTree_raw targetRest 0 [] 540 t540 b540 restValid_nil fc vt540 cb540
def b560 : List (Nat × List Nat × List Nat) := [(10,[cw1,cw2,cw36,cw3,cw4,cw5,cw6],[60,116,464,1082,1086,1090,652,728,796,902,1092,1094,1096,1098,1100,1104,1106,1092,1096,1110,1114,1118,1120]),
(9,[cw1,cw2,cw279,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw280,cw4,cw5,cw6],[]),
(9,[cw148,cw1,cw2,cw3,cw4,cw281,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw281,cw6],[174,1014]),
(9,[cw148,cw1,cw2,cw3,cw4,cw5,cw282,cw6],[]),
(8,[cw283,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw284,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw285],[1134,1136]),
(9,[cw148,cw1,cw2,cw3,cw4,cw5,cw6,cw285],[]),
(9,[cw148,cw126,cw1,cw2,cw3,cw4,cw5,cw6],[1112]),
(9,[cw148,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[1108]),
(9,[cw148,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[]),
(9,[cw59,cw148,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw148,cw1,cw2,cw3,cw4,cw5,cw6],[1124,1092,1122,1126,1128,1130,1132,1138,1140,502,964,1092,1128,1142,1144,1146,1148]),
(9,[cw286,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw37,cw1,cw287,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw288,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw289,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw290,cw3,cw4,cw5,cw6],[1156,1158])]
def t580 := insertBatch 560 t560 b560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb560 : checkBatch cCtx 560 t560 b560 = true := by decide +kernel
theorem vt580 : ValidTree targetRest t580 := extendValidTree_raw targetRest 0 [] 560 t560 b560 restValid_nil fc vt560 cb560
def b580 : List (Nat × List Nat × List Nat) := [(9,[cw37,cw1,cw2,cw290,cw3,cw4,cw5,cw6],[]),
(9,[cw37,cw1,cw2,cw4,cw5,cw281,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw291],[]),
(10,[cw37,cw1,cw2,cw3,cw4,cw5,cw6],[1152,1154,1160,1162,1164,1130,1096,1122,1166,62,118,666,732,798,938,1096,1164]),
(9,[cw72,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw72,cw1,cw2,cw3,cw262,cw4,cw5,cw6],[]),
(9,[cw72,cw1,cw2,cw3,cw4,cw5,cw281,cw6],[1172]),
(9,[cw292,cw1,cw2,cw3,cw4,cw5,cw281,cw6],[1170]),
(9,[cw293,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw262,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw262,cw4,cw5,cw281,cw6],[1172]),
(9,[cw294,cw1,cw2,cw3,cw4,cw5,cw281,cw6],[1180]),
(9,[cw295,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw296,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw296,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw297,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw298],[1188,1190,1192]),
(10,[cw1,cw2,cw3,cw4,cw5,cw281,cw6],[1170,1174,254,1176,1178,570,1128,1164,1168,1164,1180,1182,1060,1184,1150,1128,1186,1194]),
(9,[cw299,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw300,cw4,cw5,cw6],[])]
def t600 := insertBatch 580 t580 b580
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb580 : checkBatch cCtx 580 t580 b580 = true := by decide +kernel
theorem vt600 : ValidTree targetRest t600 := extendValidTree_raw targetRest 0 [] 580 t580 b580 restValid_nil fc vt580 cb580
def b600 : List (Nat × List Nat × List Nat) := [(9,[cw1,cw2,cw3,cw4,cw301,cw5,cw6],[]),
(8,[cw302,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw303,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw304,cw6],[1204,1206]),
(9,[cw1,cw2,cw3,cw4,cw5,cw6,cw10],[178,830,1030]),
(10,[cw125,cw1,cw2,cw3,cw4,cw5,cw6],[1198,1200,1202,1208,1210,392,468,684,818,906,966]),
(9,[cw305,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw306,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw307,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw308,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw309,cw3,cw4,cw5,cw6],[1218,1220]),
(9,[cw1,cw2,cw310,cw3,cw4,cw5,cw6],[]),
(10,[cw126,cw1,cw2,cw3,cw4,cw5,cw6],[1214,1216,1222,1210,1224,394,686,820,1038,1110,1142]),
(8,[cw74,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[]),
(9,[cw74,cw1,cw2,cw3,cw4,cw5,cw6],[1228]),
(8,[cw74,cw1,cw2,cw3,cw38,cw4,cw5,cw6],[]),
(8,[cw311,cw74,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw74,cw1,cw2,cw3,cw4,cw312,cw5,cw6],[]),
(9,[cw74,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[1232,1234,1236]),
(8,[cw313,cw1,cw2,cw3,cw38,cw4,cw5,cw6],[])]
def t620 := insertBatch 600 t600 b600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb600 : checkBatch cCtx 600 t600 b600 = true := by decide +kernel
theorem vt620 : ValidTree targetRest t620 := extendValidTree_raw targetRest 0 [] 600 t600 b600 restValid_nil fc vt600 cb600
def b620 : List (Nat × List Nat × List Nat) := [(8,[cw314,cw313,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw313,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[1230,1240,1242]),
(9,[cw1,cw315,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw316,cw6,cw10],[822]),
(8,[cw1,cw315,cw2,cw3,cw38,cw4,cw5,cw6],[]),
(8,[cw1,cw315,cw2,cw3,cw4,cw312,cw5,cw6],[822]),
(9,[cw1,cw315,cw2,cw3,cw4,cw5,cw6,cw10],[1248,1250,1252]),
(9,[cw317,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw311,cw317,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw317,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[828,1258]),
(7,[cw1,cw2,cw3,cw4,cw318,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw4,cw79,cw5,cw6,cw10],[1262]),
(9,[cw1,cw2,cw3,cw40,cw4,cw5,cw6,cw10],[1228,1264]),
(9,[cw56,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[]),
(8,[cw1,cw2,cw3,cw4,cw5,cw319,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw58,cw6,cw10],[1270]),
(9,[cw1,cw2,cw3,cw38,cw4,cw5,cw6],[64]),
(9,[cw1,cw2,cw3,cw38,cw4,cw5,cw6,cw10],[1232,1240,1250]),
(9,[cw311,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[1274,1234,1258]),
(9,[cw1,cw2,cw3,cw4,cw312,cw5,cw6],[])]
def t640 := insertBatch 620 t620 b620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb620 : checkBatch cCtx 620 t620 b620 = true := by decide +kernel
theorem vt640 : ValidTree targetRest t640 := extendValidTree_raw targetRest 0 [] 620 t620 b620 restValid_nil fc vt620 cb620
def b640 : List (Nat × List Nat × List Nat) := [(8,[cw1,cw2,cw3,cw4,cw5,cw320,cw6,cw10],[822]),
(9,[cw1,cw2,cw3,cw4,cw312,cw5,cw6,cw10],[1236,1282,1252]),
(9,[cw314,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw314,cw1,cw2,cw3,cw4,cw5,cw6,cw10],[828,1242]),
(10,[cw1,cw2,cw3,cw4,cw5,cw6,cw10],[66,120,152,396,416,470,504,1230,1238,260,1244,688,702,734,760,830,910,968,1246,1254,1256,1260,580,1040,1052,1114,1144,1266,1268,1272,1274,1276,1066,1278,1280,1284,1286,1288,1194]),
(9,[cw321,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw322,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw79,cw5,cw6],[234,1294,1264,832]),
(9,[cw323,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw324,cw5,cw6],[1180]),
(9,[cw1,cw2,cw3,cw40,cw14,cw4,cw5,cw6],[]),
(9,[cw59,cw1,cw2,cw3,cw40,cw4,cw5,cw6],[]),
(10,[cw1,cw2,cw3,cw40,cw4,cw5,cw6],[70,236,1292,474,494,544,1296,654,914,940,1298,1300,1042,1070,1266,1302,1304]),
(9,[cw325,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw326,cw4,cw5,cw6],[]),
(9,[cw56,cw1,cw2,cw3,cw14,cw4,cw5,cw6],[]),
(9,[cw59,cw56,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw56,cw1,cw2,cw3,cw4,cw5,cw6],[1308,674,1060,1310,122,154,282,316,506,516,582,656,690,916,942,1072,1268,1312,1314]),
(9,[cw327,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw57,cw3,cw4,cw5,cw6],[124,156])]
def t660 := insertBatch 640 t640 b640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb640 : checkBatch cCtx 640 t640 b640 = true := by decide +kernel
theorem vt660 : ValidTree targetRest t660 := extendValidTree_raw targetRest 0 [] 640 t640 b640 restValid_nil fc vt640 cb640
def b660 : List (Nat × List Nat × List Nat) := [(10,[cw1,cw2,cw3,cw4,cw5,cw58,cw6],[126,158,286,586,1318,1320,1272]),
(9,[cw328,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw329,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw330,cw5,cw6],[982]),
(8,[cw331,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw13,cw5,cw6],[74,1330,840,1274]),
(10,[cw1,cw2,cw3,cw14,cw4,cw5,cw6],[76,240,1324,378,398,548,1326,1328,658,692,842,1332,1044,1118,1146,1302,1312]),
(9,[cw332,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw333,cw3,cw4,cw5,cw6],[]),
(10,[cw59,cw1,cw2,cw3,cw4,cw5,cw6],[1336,680,1338,1066,128,162,288,318,410,420,588,694,844,1046,1074,1120,1148,1304,1314]),
(9,[cw1,cw105,cw2,cw3,cw4,cw5,cw6],[290,320]),
(9,[cw334,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(10,[cw1,cw2,cw3,cw4,cw5,cw6,cw61],[132,292,322,592,848,1342,1344]),
(9,[cw335,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw336,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw337,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw338,cw6],[1350,1352]),
(8,[cw339,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(8,[cw1,cw2,cw3,cw340,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw4,cw5,cw341,cw6],[1356,1358])]
def t680 := insertBatch 660 t660 b660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb660 : checkBatch cCtx 660 t660 b660 = true := by decide +kernel
theorem vt680 : ValidTree targetRest t680 := extendValidTree_raw targetRest 0 [] 660 t660 b660 restValid_nil fc vt660 cb660
def b680 : List (Nat × List Nat × List Nat) := [(9,[cw43,cw1,cw2,cw3,cw4,cw5,cw6],[80,244]),
(10,[cw1,cw2,cw3,cw4,cw44,cw5,cw6],[82,246,1348,1354,1360,1362]),
(9,[cw166,cw1,cw2,cw3,cw4,cw5,cw6],[594]),
(9,[cw342,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw343,cw1,cw2,cw3,cw4,cw5,cw6],[]),
(9,[cw1,cw2,cw3,cw344,cw4,cw5,cw6],[]),
(10,[cw1,cw2,cw3,cw4,cw5,cw6,cw62],[134,166,294,326,1366,596,1368,866,1370,1194,1372]),
(11,[cw1,cw2,cw3,cw4,cw5,cw6],[84,136,168,248,296,328,380,400,412,424,476,496,508,520,550,598,660,668,696,704,736,762,868,918,944,970,990,1048,1054,1076,1080,1122,1150,1168,1196,1212,1226,1290,1306,1316,1322,1334,1340,1346,1364,1374])]
def t688 := insertBatch 680 t680 b680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cb680 : checkBatch cCtx 680 t680 b680 = true := by decide +kernel
theorem vt688 : ValidTree targetRest t688 := extendValidTree_raw targetRest 0 [] 680 t680 b680 restValid_nil fc vt680 cb680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finiteRest : RestValid targetRest := packTopo_raw targetRest 0 [] t688 [1376] restValid_nil fc vt688 (by decide +kernel)
end Joint98981Topo12
open Joint98981Topo12 in
theorem Joint98981Topo12.control : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (35878710988996479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403832151735296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  apply rowFromExclusion
  intro k bound plan
  have subset : raw.toFinset ⊆ (0 :: toWList targetRest.base).toFinset := by decide
  exact finiteRest.2.2.2.2.2.2.2 k (by change k < 12; omega) (supplyLarger subset (planSupply plan))
