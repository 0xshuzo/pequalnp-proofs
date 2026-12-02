import PEqualNP.Defs

-- Live-state and read-once rectangle lemmas adapted from L_meta_122270.
namespace Bare48504
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩ 
  all_goals simp_all [flipOp,allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]

abbrev Row := Fin 64
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬ Live u T k S
def kwDir (u p n : Bool) : Prop := p≠n ∧ (u=false → p=true)
structure PolarRooms (u : Bool) (S : Finset Sig) (T : Sig) where
  owns : Sig → Row → Row → Prop
  total : ∀ p n, bit p T=true → bit n T=false → ∃ v, owns v p n
  valid : ∀ {v p n}, owns v p n → v∈S ∧ kwDir u (bit p v) (bit n v)
  unique : ∀ {v w p n}, owns v p n → owns w p n → v=w
  rect : ∀ {v p n p' n'}, owns v p n' → owns v p' n → owns v p n

def polarLeaf (u : Bool) (T : Sig) : PolarRooms u {T} T where
  owns v p n := v=T ∧ bit p T=true ∧ bit n T=false
  total p n hp hn := ⟨T,rfl,hp,hn⟩
  valid := by rintro v p n ⟨rfl,hp,hn⟩; exact ⟨by simp,by simp [kwDir,hp,hn]⟩
  unique := by rintro v w p n ⟨rfl,_,_⟩ ⟨eq,_,_⟩; exact eq.symm
  rect := by rintro v p n p' n' ⟨e,hp,_⟩ ⟨_,_,hn⟩; exact ⟨e,hp,hn⟩

def kwBoolGate (d : Nat) (x y : Bool) : Bool :=
  if d=0 then x && y else if d=1 then x || y else if d=2 then x && !y else !x && y
def kwTurn (d : Nat) (a : Bool) :=
  (if d=3 then !a else a) == decide (d=1)
def kwTurnGate (d : Nat) (p n value : Bool) :=
  if value=decide (d=1) then kwTurn d p else kwTurn d n
theorem kwGateTable : ∀ (u : Bool) (d : Fin 4) (pa pb na nb : Bool),
    allowed u d.val → kwDir u (kwBoolGate d.val pa pb) (kwBoolGate d.val na nb) →
      kwDir u (if kwTurnGate d.val pa na (kwBoolGate d.val pa pb) then pa else pb)
        (if kwTurnGate d.val pa na (kwBoolGate d.val pa pb) then na else nb) := by
  unfold kwDir allowed
  decide +kernel

def polarFork {u : Bool} {U : Finset Sig} {T a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : a∉U) (hb : b∉U) (hz : bin d a b∉U)
    (H : PolarRooms u (insert (bin d a b) U) T) : PolarRooms u (insert a (insert b U)) T := by
  let z := bin d a b
  let branch := fun r : Row => if kwTurn d (bit r a) then a else b
  let sel := fun p n : Row => if bit p z=decide (d=1) then branch p else branch n
  have pick (p n) : sel p n=a ∨ sel p n=b := by
    dsimp only [sel,branch]; split <;> split <;> simp
  have outside (p n) : sel p n ∉ U := by
    rcases pick p n with eq | eq
    · simpa only [eq] using ha
    · simpa only [eq] using hb
  have separates (p n) (h : kwDir u (bit p z) (bit n z)) :
      kwDir u (bit p (sel p n)) (bit n (sel p n)) := by
    have lt : d<4 := by rcases hd with h | ⟨_,h⟩ <;> omega
    have gate (r : Row) : bit r z = kwBoolGate d (bit r a) (bit r b) := by
      dsimp only [z,kwBoolGate,bin]; split_ifs <;> simp [bit,r.isLt]
    have ok := kwGateTable u ⟨d,lt⟩ (bit p a) (bit p b) (bit n a) (bit n b) hd
      (by simpa only [←gate] using h)
    change kwDir u (if kwTurnGate d (bit p a) (bit n a) (kwBoolGate d (bit p a) (bit p b)) then _ else _)
      (if kwTurnGate d (bit p a) (bit n a) (kwBoolGate d (bit p a) (bit p b)) then _ else _) at ok
    rw [←gate] at ok
    by_cases side : bit p z=decide (d=1)
    · cases ha : kwTurn d (bit p a) <;> simpa only [sel,side,ite_true,branch,kwTurnGate,ha,
        Bool.false_eq_true,ite_false] using ok
    · cases ha : kwTurn d (bit n a) <;> simpa only [sel,side,ite_false,branch,kwTurnGate,ha,
        Bool.false_eq_true,ite_true] using ok
  refine { owns := fun v p n => (v∈U ∧ H.owns v p n) ∨ (v=sel p n ∧ H.owns z p n)
           total := ?_
           valid := ?_
           unique := ?_
           rect := ?_ }
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with eq | mem
    · have vz : v=z := eq
      refine ⟨sel p n,Or.inr ⟨rfl,?_⟩⟩
      rw [←vz]
      exact hv
    · exact ⟨v,Or.inl ⟨mem,hv⟩⟩
  · intro v p n h
    rcases h with ⟨mem,hv⟩ | ⟨e,hv⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem),(H.valid hv).2⟩
    · subst v
      have inS : sel p n ∈ insert a (insert b U) := by
        rcases pick p n with eq | eq <;> simp [eq]
      exact ⟨inS,separates p n (H.valid hv).2⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨ve,hv⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨we,hw⟩
    · exact H.unique hv hw
    · apply False.elim
      apply hz
      change z∈U
      rw [←H.unique hv hw]
      exact vU
    · apply False.elim
      apply hz
      change z∈U
      rw [←H.unique hw hv]
      exact wU
    · exact ve.trans we.symm
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨ve,hv⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨we,hw⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact False.elim (outside p' n (we ▸ vU))
    · exact False.elim (outside p n' (ve ▸ wU))
    · refine Or.inr ⟨?_,H.rect hv hw⟩
      have e : bit p z = bit p' z := by
        have v1 := (H.valid (H.rect hv hw)).2.1
        have v2 := (H.valid hw).2.1
        cases ep : bit p z <;> cases ep' : bit p' z <;> cases en : bit n z <;> simp_all
      by_cases h : bit p z=decide (d=1)
      · simpa only [sel,h,ite_true] using ve
      · have h' : bit p' z≠decide (d=1) := e ▸ h
        simpa only [sel,h,h',ite_false] using we

theorem kwWidth {u T k S} (h : Live u T k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf tail ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a:=a) (insert b U)
    have h2 := Finset.card_insert_le (a:=b) U
    omega

theorem polarTight {u T k S} (run : Live u T k S) (tight : S.card=k+1) :
    Nonempty (PolarRooms u S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact ⟨polarLeaf u T⟩
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b∉U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := kwWidth tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le (a:=a) (insert b U)
    have le2 := Finset.card_insert_le (a:=b) U
    have ha : a∉U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a∈insert b U)] at tight
      omega
    have hb : b∉U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    exact ⟨polarFork hd ha hb fresh H⟩

def polarOnly (u : Bool) (S : Finset Sig) (T v : Sig) (p n : Row) :=
  bit p T=true ∧ bit n T=false ∧ ∀ w∈S, kwDir u (bit p w) (bit n w) → w=v

theorem polarOwn {u S T v p n} (H : PolarRooms u S T) (one : polarOnly u S T v p n) : H.owns v p n := by
  obtain ⟨w,hw⟩ := H.total p n one.1 one.2.1
  have eq := one.2.2 w (H.valid hw).1 (H.valid hw).2
  exact eq ▸ hw

theorem polarCross {u S T k a b p n pa pb na nb} (size : k+1=S.card) (different : a≠b)
    (A : polarOnly u S T a p na) (B : polarOnly u S T b p nb)
    (C : polarOnly u S T a pa n) (D : polarOnly u S T b pb n) : Impossible u T k S := by
  intro j hj run
  have lb := kwWidth run
  have tight : S.card=j+1 := by omega
  obtain ⟨H⟩ := polarTight run tight
  exact different (H.unique (H.rect (polarOwn H A) (polarOwn H C)) (H.rect (polarOwn H B) (polarOwn H D)))
def kwProbe (xs q : Nat) : Row := Fin.ofNat 64 ((xs >>> (9*q)) &&& 511)
def polarCell (ws : List Sig) (T v : Sig) (p n : Row) :=
  bit p T && !bit n T && ws.all (fun w => (bit p w==bit n w) || w==v)
theorem polarCell_sound {ws T v p n} (h : polarCell ws T v p n=true) :
    polarOnly true ws.toFinset T v p n := by
  simp only [polarCell,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro w hw sep
  have e : (bit p w==bit n w)=false := beq_eq_false_iff_ne.mpr sep.1
  simpa only [e,Bool.false_or,beq_iff_eq] using h.2 w (List.mem_toFinset.mp hw)
def polarWord (T : Sig) (ws : List Sig) (k v : Nat) :=
  let a := ws.getD (v &&& 15) zero
  let b := ws.getD ((v >>> 4) &&& 15) zero
  let pos := kwProbe (v >>> 8)
  let negs := kwProbe (v >>> 35)
  decide (k+1=ws.toFinset.card) && decide (a≠b) &&
    polarCell ws T a (pos 0) (negs 1) && polarCell ws T b (pos 0) (negs 2) &&
    polarCell ws T a (pos 1) (negs 0) && polarCell ws T b (pos 2) (negs 0)
theorem polarWord_sound {T ws k v} (h : polarWord T ws k v=true) : Impossible true T k ws.toFinset := by
  simp only [polarWord,Bool.and_eq_true,decide_eq_true_eq] at h
  exact polarCross h.1.1.1.1.1 h.1.1.1.1.2 (polarCell_sound h.1.1.1.2)
    (polarCell_sound h.1.1.2) (polarCell_sound h.1.2) (polarCell_sound h.2)

def goal : Sig := 0xfee8eac8eae8c880
def bank0 : List Sig := [0xaaaaaaaaaaaaaaaa,0x5555555555555555,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000,0xffff000000000000,0xffffffffffff0000]
theorem reject0 : Impossible true goal 7 bank0.toFinset := polarWord_sound (v:=0xc0a0682c0e0e32) (by decide +kernel)
def bank1 : List Sig := [0xaaaaaaaaaaaaaaaa,0x3333333333333333,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000,0xffff000000000000,0xffffffffffff0000]
theorem reject1 : Impossible true goal 7 bank1.toFinset := polarWord_sound (v:=0x606150b8560720) (by decide +kernel)
def bank2 : List Sig := [0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xffffff00ffffff00,0xff00ff0000000000,0xffffffffffff0000]
theorem reject2 : Impossible true goal 7 bank2.toFinset := polarWord_sound (v:=0xa06160b85a0720) (by decide +kernel)
def bank3 : List Sig := [0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000,0xffff000000000000,0xffffffffffff0000]
theorem reject3 : Impossible true goal 7 bank3.toFinset := polarWord_sound (v:=0x1a06160985a0720) (by decide +kernel)
def bank4 : List Sig := [0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000,0xffff000000000000,0xffffffffffff0000]
theorem reject4 : Impossible true goal 7 bank4.toFinset := polarWord_sound (v:=0x606150b8560720) (by decide +kernel)
def bank5 : List Sig := [0xaaaaaaaaaaaaaaaa,0xffff0000ffff,0xfafafafafafafafa,0xcccc0000cccc0000,0xffffccccffffcccc,0xfff0fff0fff0fff0,0xff00ff0000000000,0xffffffffff00ff00]
theorem reject5 : Impossible true goal 7 bank5.toFinset := polarWord_sound (v:=0xa06160b85a0740) (by decide +kernel)
def bank6 : List Sig := [0xaaaaaaaaaaaaaaaa,0xffff0000ffff,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000,0xffff000000000000,0xffffffffffff0000]
theorem reject6 : Impossible true goal 7 bank6.toFinset := polarWord_sound (v:=0x1a06150b8560720) (by decide +kernel)
def bank7 : List Sig := [0xaaaaaaaaaaaaaaaa,0xffffffff,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000,0xffff000000000000,0xffffffffffff0000]
theorem reject7 : Impossible true goal 7 bank7.toFinset := polarWord_sound (v:=0x1a06150b8560720) (by decide +kernel)
def bank8 : List Sig := [0xcccccccccccccccc,0x5555555555555555,0xfafafafafafafafa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xfff0fff0fff0fff0,0xff00ff0000000000,0xffffffffff00ff00]
theorem reject8 : Impossible true goal 7 bank8.toFinset := polarWord_sound (v:=0x605188d4660750) (by decide +kernel)
def bank9 : List Sig := [0xcccccccccccccccc,0x3333333333333333,0xfafafafafafafafa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xfff0fff0fff0fff0,0xff00ff0000000000,0xffffffffff00ff00]
theorem reject9 : Impossible true goal 7 bank9.toFinset := polarWord_sound (v:=0x623401858263553) (by decide +kernel)
def bank10 : List Sig := [0xcccccccccccccccc,0xf0f0f0f0f0f0f0f,0xfafafafafafafafa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xfff0fff0fff0fff0,0xff00ff0000000000,0xffffffffff00ff00]
theorem reject10 : Impossible true goal 7 bank10.toFinset := polarWord_sound (v:=0x5438160f05c3a40) (by decide +kernel)
def bank11 : List Sig := [0xcccccccccccccccc,0xf0f0f0f0f0f0f0f,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xff000000ff000000,0xffffff00ffffff00,0xff00ff0000000000,0xffffffffffff0000]
theorem reject11 : Impossible true goal 7 bank11.toFinset := polarWord_sound (v:=0xc05160b45c0720) (by decide +kernel)
def bank12 : List Sig := [0xcccccccccccccccc,0xff00ff00ff00ff,0xfafafafafafafafa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xfff0fff0fff0fff0,0xff00ff0000000000,0xffffffffff00ff00]
theorem reject12 : Impossible true goal 7 bank12.toFinset := polarWord_sound (v:=0x5438160f05c3a40) (by decide +kernel)
def bank13 : List Sig := [0xcccccccccccccccc,0xff00ff00ff00ff,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xc0c0c0c0c0c0c0c0,0xf0f00000f0f00000,0xffff000000000000,0xffffffffffff0000]
theorem reject13 : Impossible true goal 7 bank13.toFinset := polarWord_sound (v:=0x60611098460743) (by decide +kernel)
def bank14 : List Sig := [0xcccccccccccccccc,0xffff0000ffff,0xfafafafafafafafa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xfff0fff0fff0fff0,0xff00ff0000000000,0xffffffffff00ff00]
theorem reject14 : Impossible true goal 7 bank14.toFinset := polarWord_sound (v:=0xc05160b45c0740) (by decide +kernel)
def bank15 : List Sig := [0xcccccccccccccccc,0xffffffff,0xfafafafafafafafa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xfff0fff0fff0fff0,0xff00ff0000000000,0xffffffffff00ff00]
theorem reject15 : Impossible true goal 7 bank15.toFinset := polarWord_sound (v:=0x5438160f05c3a40) (by decide +kernel)
def bank16 : List Sig := [0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xcccc0000cccc0000,0xffffccccffffcccc,0xcccccccc00000000,0xffffffffcccccccc]
theorem reject16 : Impossible true goal 7 bank16.toFinset := polarWord_sound (v:=0x2811190cc6c1530) (by decide +kernel)
def bank17 : List Sig := [0xf0f0f0f0f0f0f0f0,0xffff0000ffff,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xaaaaaaaa00000000,0xffffffffaaaaaaaa,0xcccc0000cccc0000,0xffffccccffffcccc]
theorem reject17 : Impossible true goal 7 bank17.toFinset := polarWord_sound (v:=0x122a1289c5a0b72) (by decide +kernel)
def bank18 : List Sig := [0xff00ff00ff00ff00,0x3333333333333333,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xc0c0c0c0c0c0c0c0,0xf0f00000f0f00000,0xffff000000000000,0xffffffffffff0000]
theorem reject18 : Impossible true goal 7 bank18.toFinset := polarWord_sound (v:=0x606150b8560742) (by decide +kernel)
def bank19 : List Sig := [0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xcccc0000cccc0000,0xffffccccffffcccc,0xcccccccc00000000,0xffffffffcccccccc]
theorem reject19 : Impossible true goal 7 bank19.toFinset := polarWord_sound (v:=0x1a1c160f05a1d52) (by decide +kernel)
def bank20 : List Sig := [0xff00ff00ff00ff00,0xffffffff,0xfafafafafafafafa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xcccccccc00000000,0xffffffffcccccccc,0xfff0fff0fff0fff0]
theorem reject20 : Impossible true goal 7 bank20.toFinset := polarWord_sound (v:=0xc34160f01c1641) (by decide +kernel)
def bank21 : List Sig := [0xffff0000ffff0000,0x5555555555555555,0x8888888888888888,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xfff0fff0fff0fff0,0xff00ff0000000000,0xffffffffff00ff00]
theorem reject21 : Impossible true goal 7 bank21.toFinset := polarWord_sound (v:=0x605188d4660752) (by decide +kernel)
def bank22 : List Sig := [0xffff0000ffff0000,0xf0f0f0f0f0f0f0f,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xaaaaaaaa00000000,0xffffffffaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc]
theorem reject22 : Impossible true goal 7 bank22.toFinset := polarWord_sound (v:=0x540d128b4460b21) (by decide +kernel)
def bank23 : List Sig := [0xffff0000ffff0000,0xffffffff,0xaaaaaaaa00000000,0xffffffffaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000]
theorem reject23 : Impossible true goal 7 bank23.toFinset := polarWord_sound (v:=0x1a060e0583a0743) (by decide +kernel)
def bank24 : List Sig := [0xffffffff00000000,0xff00ff00ff00ff,0xfafafafafafafafa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xfff0fff0fff0fff0]
theorem reject24 : Impossible true goal 7 bank24.toFinset := polarWord_sound (v:=0xc1c160f04c1641) (by decide +kernel)
def bank25 : List Sig := [0xffffffff00000000,0xffff0000ffff,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000]
theorem reject25 : Impossible true goal 7 bank25.toFinset := polarWord_sound (v:=0x1a06150b8560743) (by decide +kernel)
end Bare48504

namespace Front48504
structure Clause where
  mask : Nat
  gates : List Nat
  p : Nat
  n : Nat
deriving DecidableEq
def bits (m : Nat) := (Finset.range 30).filter (fun j => m.testBit j=true)
def zero (m : Nat) (c : Clause) := (m &&& c.mask)==0
def check (rows : List Clause) (ends : List Nat) : Nat → Nat → Bool
  | 0,m => ends.contains m || rows.any (zero m)
  | r+1,m => ends.contains m || match rows.find? (zero m) with
    | none => false
    | some c => c.gates.all (fun i => check rows ends r (m ||| 2^i))
lemma bitPow (j i : Nat) (hj : j<30) (hi : i<30) : (2^j : Nat).testBit i = decide (i=j) := by
  have h : ∀ a b : Fin 30, (2^(a:Nat) : Nat).testBit (b:Nat)=decide (b.val=a.val) := by decide +kernel
  exact h ⟨j,hj⟩ ⟨i,hi⟩
lemma addBit {i m : Nat} (hi : i<30) : bits (m ||| 2^i)=insert i (bits m) := by
  ext j
  by_cases hj : j<30
  · by_cases eq : j=i
    · subst j
      simp [bits,Nat.testBit_or,bitPow i i hi hi,hi]
    · simp [bits,Nat.testBit_or,bitPow i j hi hj,eq,hj]
  · have ne : j≠i := by omega
    simp [bits,hj,ne]
theorem sound {rows : List Clause} {ends : List Nat} {S : Finset Nat}
    (valid : ∀ c∈rows, ∀ j∈c.gates, j<30 ∧ c.mask.testBit j=true)
    (hit : ∀ c∈rows, ∃ j∈c.gates,j∈S)
    (cap : S.card ≤ 6) (size : ∀ e∈ends,(bits e).card=6) (r m : Nat)
    (sub : bits m⊆S) (space : S.card≤(bits m).card+r) (good : check rows ends r m=true) :
    ∃ e∈ends,S=bits e := by
  classical
  have next (m : Nat) (c : Clause) (hc : c∈rows) (cut : zero m c = true) :
      ∃ j∈c.gates, j∈S ∧ j∉bits m ∧ j<30 := by
    obtain ⟨j,hj,hs⟩ := hit c hc
    obtain ⟨bound,on⟩ := valid c hc j hj
    refine ⟨j,hj,hs,?_,bound⟩
    intro used
    have old := (Finset.mem_filter.mp used).2
    have z : m &&& c.mask = 0 := beq_iff_eq.mp cut
    have no := congrArg (fun x : Nat => x.testBit j) z
    simp [Nat.testBit_and,old,on] at no
  induction r generalizing m with
  | zero =>
    by_cases stop : m∈ends
    · exact ⟨m,stop,(Finset.eq_of_subset_of_card_le sub (by rw [size _ stop]; exact cap)).symm⟩
    have failed : ends.contains m=false := by simp [stop]
    simp only [check,failed,Bool.false_or,List.any_eq_true] at good
    obtain ⟨c,hc,miss⟩:=good
    obtain ⟨j,_,hs,none,_⟩:=next m c hc miss
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    exact (none (eq ▸ hs)).elim
  | succ r ih =>
    by_cases stop : m∈ends
    · exact ⟨m,stop,(Finset.eq_of_subset_of_card_le sub (by rw [size _ stop]; exact cap)).symm⟩
    have failed : ends.contains m=false := by simp [stop]
    cases seen : rows.find? (zero m) with
    | none => simp [check,stop,seen] at good
    | some c =>
      have hc := List.mem_of_find?_eq_some seen
      have hz := List.find?_some (p:=zero m) (a:=c) seen
      obtain ⟨j,hj,hs,absent,hlt⟩:=next m c hc hz
      have pass : c.gates.all (fun i => check rows ends r (m ||| 2^i))=true := by
        simpa [check,stop,seen] using good
      have sub' : bits (m ||| 2^j)⊆S := by rw [addBit hlt]; exact Finset.insert_subset hs sub
      have bound : S.card≤(bits (m ||| 2^j)).card+r := by
        rw [addBit hlt,Finset.card_insert_of_notMem absent]
        omega
      exact ih (m ||| 2^j) sub' bound (List.all_eq_true.mp pass _ hj)

def signal (i : Nat) : Bare48504.Sig := ([0x8888888888888888,0xeeeeeeeeeeeeeeee,0xa0a0a0a0a0a0a0a0,0xfafafafafafafafa,0xaa00aa00aa00aa00,0xffaaffaaffaaffaa,0xaaaa0000aaaa0000,0xffffaaaaffffaaaa,0xaaaaaaaa00000000,0xffffffffaaaaaaaa,0xc0c0c0c0c0c0c0c0,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xcccc0000cccc0000,0xffffccccffffcccc,0xcccccccc00000000,0xffffffffcccccccc,0xf000f000f000f000,0xfff0fff0fff0fff0,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xf0f0f0f000000000,0xfffffffff0f0f0f0,0xff000000ff000000,0xffffff00ffffff00,0xff00ff0000000000,0xffffffffff00ff00,0xffff000000000000,0xffffffffffff0000,0x5555555555555555,0x3333333333333333,0xf0f0f0f0f0f0f0f,0xff00ff00ff00ff,0xffff0000ffff,0xffffffff,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000] : List Bare48504.Sig).getD i 0
open Bare48504

def directed (w : Sig) (p n : Nat) : Bool := w.getLsbD p && !(w.getLsbD n)
def words (a b : Nat) (Q : Finset Nat) : Finset Sig := insert (signal (36+a)) (insert (signal (30+b)) (Q.image signal))
def CheckRow (a b : Nat) (c : Clause) : Bool :=
    decide (c.p<64 ∧ c.n<64) && directed goal c.p c.n &&
    !directed (signal (36+a)) c.p c.n && !directed (signal (30+b)) c.p c.n &&
    c.gates.all (fun i => decide (i<30) && c.mask.testBit i) &&
    (List.range 30).all (fun i => !directed (signal i) c.p c.n || c.gates.contains i)
lemma monoBin {d : Nat} {w z : Sig} {p n : Nat} (hd : allowed false d)
    (a : directed w p n=false) (b : directed z p n=false) : directed (bin d w z) p n=false := by
  have two : d=0 ∨ d=1 := by rcases hd with h|⟨h,_⟩ <;> first | omega | contradiction
  rcases two with rfl|rfl <;> simp only [directed,bin,ite_true,ite_false,reduceCtorEq,BitVec.getLsbD_and,BitVec.getLsbD_or] at * <;>
    cases wp : w.getLsbD p <;> cases wn : w.getLsbD n <;> cases zp : z.getLsbD p <;> cases zn : z.getLsbD n <;> simp_all
lemma rise {T : Sig} {p n k S} (run : Live false T k S) (on : directed T p n=true) :
    ∃ w∈S,directed w p n=true := by
  induction k generalizing S with
  | zero => obtain ⟨eq,_⟩:=run; exact ⟨T,eq ▸ (by simp),on⟩
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,_,_,next⟩:=run
    obtain ⟨w,hw,hv⟩:=ih next
    rcases Finset.mem_insert.mp hw with rfl|old
    · by_cases av : directed a p n=true
      · exact ⟨a,by simp,av⟩
      by_cases bv : directed b p n=true
      · exact ⟨b,by simp,bv⟩
      have off:=monoBin hd (Bool.eq_false_iff.mpr av) (Bool.eq_false_iff.mpr bv)
      simp [off] at hv
    · exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem old),hv⟩
lemma allowSigned {T : Sig} {k S} (run : Live false T k S) : Live true T k S := by
  induction k generalizing S with
  | zero => exact run
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,ab,fresh,next⟩:=run
    have dd : d<2 := by rcases hd with h|⟨h,_⟩; exact h; contradiction
    exact Live.binary (Or.inl dd) ha hb ab fresh (ih next)
theorem classify {a b k : Nat} {Q : Finset Nat} {rows : List Clause} {ends : List Nat}
    (run : Live false goal k (words a b Q)) (subQ : Q⊆Finset.range 30) (cap : Q.card≤6)
    (cert : rows.all (CheckRow a b)=true) (size : ∀ e∈ends,(bits e).card=6)
    (chk : check rows ends 6 0=true) : ∃ e∈ends,Q=bits e := by
  have hc (c : Clause) (h : c∈rows) := List.all_eq_true.mp cert c h
  have valid (c : Clause) (h : c∈rows) (i : Nat) (hi : i∈c.gates) : i<30 ∧ c.mask.testBit i=true := by
    have p:=hc c h
    simp only [CheckRow,Bool.and_eq_true] at p
    have z:=List.all_eq_true.mp p.1.2 i hi
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using z
  have hits (c : Clause) (h : c∈rows) : ∃ i∈c.gates,i∈Q := by
    have p:=hc c h
    simp only [CheckRow,Bool.and_eq_true,Bool.not_eq_true'] at p
    obtain ⟨w,hw,hv⟩ := rise run p.1.1.1.1.2
    rcases Finset.mem_insert.mp hw with rfl|rest
    · simp [p.1.1.1.2] at hv
    rcases Finset.mem_insert.mp rest with rfl|other
    · simp [p.1.1.2] at hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp other
    have test:=List.all_eq_true.mp p.2 i (List.mem_range.mpr (Finset.mem_range.mp (subQ hi)))
    exact ⟨i,by simpa [hv] using test,hi⟩
  refine sound valid hits cap size 6 0 ?_ ?_ chk
  · simp [bits]
  · simpa [bits] using cap

def x0y0 : List Clause := [⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩]
def x0y0Ends : List Nat := [806368256]
set_option maxHeartbeats 0 in
theorem x0y0Ok : check x0y0 x0y0Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x0y0Rows : x0y0.all (CheckRow 0 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx0y0 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 0 0 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x0y0Rows (by decide +kernel) x0y0Ok
  simp only [x0y0Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 0 0 (bits 806368256)=Bare48504.bank0.toFinset := by decide +kernel
    exact Bare48504.reject0 k hk (eq ▸ allowSigned run)
def x0y1 : List Clause := [⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩]
def x0y1Ends : List Nat := [806368256]
set_option maxHeartbeats 0 in
theorem x0y1Ok : check x0y1 x0y1Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x0y1Rows : x0y1.all (CheckRow 0 1)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx0y1 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 0 1 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x0y1Rows (by decide +kernel) x0y1Ok
  simp only [x0y1Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 0 1 (bits 806368256)=Bare48504.bank1.toFinset := by decide +kernel
    exact Bare48504.reject1 k hk (eq ▸ allowSigned run)
def x0y2 : List Clause := [⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨169985,[0, 11, 12, 15, 17],11,9⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨100933648,[4, 13, 18, 25, 26],45,37⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨555778112,[6, 15, 21, 24, 29],25,9⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨608305408,[8, 17, 22, 26, 29],45,13⟩,⟨612499712,[8, 17, 23, 26, 29],41,9⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨539150401,[0, 6, 11, 14, 15, 17, 21, 29],19,9⟩,⟨545491201,[0, 8, 11, 15, 16, 17, 23, 29],35,9⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨899930112,[11, 12, 14, 15, 16, 17, 21, 23, 24, 26, 28, 29],58,9⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩,⟨1073479680,[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],60,3⟩]
def x0y2Ends : List Nat := [654314496, 806368256]
set_option maxHeartbeats 0 in
theorem x0y2Ok : check x0y2 x0y2Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x0y2Rows : x0y2.all (CheckRow 0 2)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx0y2 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 0 2 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x0y2Rows (by decide +kernel) x0y2Ok
  simp only [x0y2Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · have eq : words 0 2 (bits 654314496)=Bare48504.bank2.toFinset := by decide +kernel
    exact Bare48504.reject2 k hk (eq ▸ allowSigned run)
  · have eq : words 0 2 (bits 806368256)=Bare48504.bank3.toFinset := by decide +kernel
    exact Bare48504.reject3 k hk (eq ▸ allowSigned run)
def x0y3 : List Clause := [⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩,⟨1073479680,[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],60,3⟩]
def x0y3Ends : List Nat := [806368256]
set_option maxHeartbeats 0 in
theorem x0y3Ok : check x0y3 x0y3Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x0y3Rows : x0y3.all (CheckRow 0 3)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx0y3 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 0 3 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x0y3Rows (by decide +kernel) x0y3Ok
  simp only [x0y3Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 0 3 (bits 806368256)=Bare48504.bank4.toFinset := by decide +kernel
    exact Bare48504.reject4 k hk (eq ▸ allowSigned run)
def x0y4 : List Clause := [⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩,⟨1073479680,[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],60,3⟩]
def x0y4Ends : List Nat := [201900040, 806368256]
set_option maxHeartbeats 0 in
theorem x0y4Ok : check x0y4 x0y4Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x0y4Rows : x0y4.all (CheckRow 0 4)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx0y4 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 0 4 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x0y4Rows (by decide +kernel) x0y4Ok
  simp only [x0y4Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · have eq : words 0 4 (bits 201900040)=Bare48504.bank5.toFinset := by decide +kernel
    exact Bare48504.reject5 k hk (eq ▸ allowSigned run)
  · have eq : words 0 4 (bits 806368256)=Bare48504.bank6.toFinset := by decide +kernel
    exact Bare48504.reject6 k hk (eq ▸ allowSigned run)
def x0y5 : List Clause := [⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨157697,[0, 11, 13, 14, 17],19,17⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨5769220,[2, 11, 19, 20, 22],53,49⟩,⟨9963524,[2, 11, 19, 20, 23],21,17⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨151527440,[4, 13, 19, 24, 27],25,17⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨303071296,[6, 15, 20, 25, 28],53,37⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨9055237,[0, 2, 10, 11, 13, 17, 19, 23],7,17⟩,⟨10120192,[10, 11, 13, 14, 17, 19, 20, 23],22,17⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨134887441,[0, 4, 11, 12, 13, 17, 19, 27],11,17⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨143539200,[10, 11, 12, 13, 17, 18, 19, 23, 27],14,17⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩,⟨1073479680,[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],60,3⟩]
def x0y5Ends : List Nat := [806368256]
set_option maxHeartbeats 0 in
theorem x0y5Ok : check x0y5 x0y5Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x0y5Rows : x0y5.all (CheckRow 0 5)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx0y5 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 0 5 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x0y5Rows (by decide +kernel) x0y5Ok
  simp only [x0y5Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 0 5 (bits 806368256)=Bare48504.bank7.toFinset := by decide +kernel
    exact Bare48504.reject7 k hk (eq ▸ allowSigned run)
def x1y0 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩]
def x1y0Ends : List Nat := [201851080]
set_option maxHeartbeats 0 in
theorem x1y0Ok : check x1y0 x1y0Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x1y0Rows : x1y0.all (CheckRow 1 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx1y0 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 1 0 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x1y0Rows (by decide +kernel) x1y0Ok
  simp only [x1y0Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 1 0 (bits 201851080)=Bare48504.bank8.toFinset := by decide +kernel
    exact Bare48504.reject8 k hk (eq ▸ allowSigned run)
def x1y1 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩]
def x1y1Ends : List Nat := [201851080]
set_option maxHeartbeats 0 in
theorem x1y1Ok : check x1y1 x1y1Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x1y1Rows : x1y1.all (CheckRow 1 1)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx1y1 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 1 1 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x1y1Rows (by decide +kernel) x1y1Ok
  simp only [x1y1Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 1 1 (bits 201851080)=Bare48504.bank9.toFinset := by decide +kernel
    exact Bare48504.reject9 k hk (eq ▸ allowSigned run)
def x1y2 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨406,[1, 2, 4, 7, 8],45,44⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨100933648,[4, 13, 18, 25, 26],45,37⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨555778112,[6, 15, 21, 24, 29],25,9⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨608305408,[8, 17, 22, 26, 29],45,13⟩,⟨612499712,[8, 17, 23, 26, 29],41,9⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨67379510,[1, 2, 4, 5, 8, 13, 18, 26],45,52⟩,⟨71435030,[1, 2, 4, 8, 9, 17, 22, 26],45,28⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨776209332,[2, 4, 5, 7, 8, 9, 18, 22, 25, 26, 27, 29],45,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩,⟨1073479680,[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],60,3⟩]
def x1y2Ends : List Nat := [201851080, 654311436]
set_option maxHeartbeats 0 in
theorem x1y2Ok : check x1y2 x1y2Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x1y2Rows : x1y2.all (CheckRow 1 2)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx1y2 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 1 2 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x1y2Rows (by decide +kernel) x1y2Ok
  simp only [x1y2Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · have eq : words 1 2 (bits 201851080)=Bare48504.bank10.toFinset := by decide +kernel
    exact Bare48504.reject10 k hk (eq ▸ allowSigned run)
  · have eq : words 1 2 (bits 654311436)=Bare48504.bank11.toFinset := by decide +kernel
    exact Bare48504.reject11 k hk (eq ▸ allowSigned run)
def x1y3 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩,⟨1073479680,[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],60,3⟩]
def x1y3Ends : List Nat := [201851080, 806356016]
set_option maxHeartbeats 0 in
theorem x1y3Ok : check x1y3 x1y3Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x1y3Rows : x1y3.all (CheckRow 1 3)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx1y3 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 1 3 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x1y3Rows (by decide +kernel) x1y3Ok
  simp only [x1y3Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · have eq : words 1 3 (bits 201851080)=Bare48504.bank12.toFinset := by decide +kernel
    exact Bare48504.reject12 k hk (eq ▸ allowSigned run)
  · have eq : words 1 3 (bits 806356016)=Bare48504.bank13.toFinset := by decide +kernel
    exact Bare48504.reject13 k hk (eq ▸ allowSigned run)
def x1y4 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩,⟨1073479680,[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],60,3⟩]
def x1y4Ends : List Nat := [201851080]
set_option maxHeartbeats 0 in
theorem x1y4Ok : check x1y4 x1y4Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x1y4Rows : x1y4.all (CheckRow 1 4)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx1y4 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 1 4 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x1y4Rows (by decide +kernel) x1y4Ok
  simp only [x1y4Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 1 4 (bits 201851080)=Bare48504.bank14.toFinset := by decide +kernel
    exact Bare48504.reject14 k hk (eq ▸ allowSigned run)
def x1y5 : List Clause := [⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨358,[1, 2, 5, 6, 8],53,52⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨5769220,[2, 11, 19, 20, 22],53,49⟩,⟨9963524,[2, 11, 19, 20, 23],21,17⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨151527440,[4, 13, 19, 24, 27],25,17⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨303071296,[6, 15, 20, 25, 28],53,37⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨5245262,[1, 2, 3, 6, 8, 11, 20, 22],53,56⟩,⟨5767532,[2, 3, 5, 6, 8, 19, 20, 22],53,50⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨269517254,[1, 2, 6, 7, 8, 15, 20, 28],53,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨275775948,[2, 3, 6, 7, 8, 20, 21, 22, 28],53,42⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩,⟨1073479680,[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],60,3⟩]
def x1y5Ends : List Nat := [201851080]
set_option maxHeartbeats 0 in
theorem x1y5Ok : check x1y5 x1y5Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x1y5Rows : x1y5.all (CheckRow 1 5)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx1y5 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 1 5 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x1y5Rows (by decide +kernel) x1y5Ok
  simp only [x1y5Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 1 5 (bits 201851080)=Bare48504.bank15.toFinset := by decide +kernel
    exact Bare48504.reject15 k hk (eq ▸ allowSigned run)
def x2y0 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩]
def x2y0Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x2y0Ok : check x2y0 x2y0Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x2y0Rows : x2y0.all (CheckRow 2 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx2y0 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 2 0 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x2y0Rows (by decide +kernel) x2y0Ok
  simpa [x2y0Ends] using he
def x2y1 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩]
def x2y1Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x2y1Ok : check x2y1 x2y1Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x2y1Rows : x2y1.all (CheckRow 2 1)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx2y1 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 2 1 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x2y1Rows (by decide +kernel) x2y1Ok
  simpa [x2y1Ends] using he
def x2y2 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨406,[1, 2, 4, 7, 8],45,44⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨169985,[0, 11, 12, 15, 17],11,9⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨100933648,[4, 13, 18, 25, 26],45,37⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨555778112,[6, 15, 21, 24, 29],25,9⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨608305408,[8, 17, 22, 26, 29],45,13⟩,⟨612499712,[8, 17, 23, 26, 29],41,9⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨67379510,[1, 2, 4, 5, 8, 13, 18, 26],45,52⟩,⟨71435030,[1, 2, 4, 8, 9, 17, 22, 26],45,28⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨539150401,[0, 6, 11, 14, 15, 17, 21, 29],19,9⟩,⟨545491201,[0, 8, 11, 15, 16, 17, 23, 29],35,9⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨776209332,[2, 4, 5, 7, 8, 9, 18, 22, 25, 26, 27, 29],45,6⟩,⟨899930112,[11, 12, 14, 15, 16, 17, 21, 23, 24, 26, 28, 29],58,9⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩]
def x2y2Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x2y2Ok : check x2y2 x2y2Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x2y2Rows : x2y2.all (CheckRow 2 2)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx2y2 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 2 2 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x2y2Rows (by decide +kernel) x2y2Ok
  simpa [x2y2Ends] using he
def x2y3 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩]
def x2y3Ends : List Nat := [245808]
set_option maxHeartbeats 0 in
theorem x2y3Ok : check x2y3 x2y3Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x2y3Rows : x2y3.all (CheckRow 2 3)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx2y3 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 2 3 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x2y3Rows (by decide +kernel) x2y3Ok
  simp only [x2y3Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 2 3 (bits 245808)=Bare48504.bank16.toFinset := by decide +kernel
    exact Bare48504.reject16 k hk (eq ▸ allowSigned run)
def x2y4 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩]
def x2y4Ends : List Nat := [49968]
set_option maxHeartbeats 0 in
theorem x2y4Ok : check x2y4 x2y4Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x2y4Rows : x2y4.all (CheckRow 2 4)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx2y4 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 2 4 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x2y4Rows (by decide +kernel) x2y4Ok
  simp only [x2y4Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 2 4 (bits 49968)=Bare48504.bank17.toFinset := by decide +kernel
    exact Bare48504.reject17 k hk (eq ▸ allowSigned run)
def x2y5 : List Clause := [⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨358,[1, 2, 5, 6, 8],53,52⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨157697,[0, 11, 13, 14, 17],19,17⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨151527440,[4, 13, 19, 24, 27],25,17⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨303071296,[6, 15, 20, 25, 28],53,37⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨134887441,[0, 4, 11, 12, 13, 17, 19, 27],11,17⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨269517254,[1, 2, 6, 7, 8, 15, 20, 28],53,44⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩,⟨1057051296,[5, 7, 9, 12, 14, 16, 24, 25, 26, 27, 28, 29],58,6⟩,⟨1062470304,[5, 7, 9, 18, 20, 22, 24, 25, 26, 27, 28, 29],60,6⟩,⟨1068060672,[12, 14, 16, 19, 21, 23, 24, 25, 26, 27, 28, 29],58,3⟩]
def x2y5Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x2y5Ok : check x2y5 x2y5Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x2y5Rows : x2y5.all (CheckRow 2 5)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx2y5 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 2 5 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x2y5Rows (by decide +kernel) x2y5Ok
  simpa [x2y5Ends] using he
def x3y0 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩]
def x3y0Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x3y0Ok : check x3y0 x3y0Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x3y0Rows : x3y0.all (CheckRow 3 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx3y0 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 3 0 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x3y0Rows (by decide +kernel) x3y0Ok
  simpa [x3y0Ends] using he
def x3y1 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩]
def x3y1Ends : List Nat := [806355971]
set_option maxHeartbeats 0 in
theorem x3y1Ok : check x3y1 x3y1Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x3y1Rows : x3y1.all (CheckRow 3 1)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx3y1 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 3 1 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x3y1Rows (by decide +kernel) x3y1Ok
  simp only [x3y1Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 3 1 (bits 806355971)=Bare48504.bank18.toFinset := by decide +kernel
    exact Bare48504.reject18 k hk (eq ▸ allowSigned run)
def x3y2 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨406,[1, 2, 4, 7, 8],45,44⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨169985,[0, 11, 12, 15, 17],11,9⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨555778112,[6, 15, 21, 24, 29],25,9⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨608305408,[8, 17, 22, 26, 29],45,13⟩,⟨612499712,[8, 17, 23, 26, 29],41,9⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨71435030,[1, 2, 4, 8, 9, 17, 22, 26],45,28⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨539150401,[0, 6, 11, 14, 15, 17, 21, 29],19,9⟩,⟨545491201,[0, 8, 11, 15, 16, 17, 23, 29],35,9⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨899930112,[11, 12, 14, 15, 16, 17, 21, 23, 24, 26, 28, 29],58,9⟩]
def x3y2Ends : List Nat := [245772]
set_option maxHeartbeats 0 in
theorem x3y2Ok : check x3y2 x3y2Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x3y2Rows : x3y2.all (CheckRow 3 2)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx3y2 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 3 2 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x3y2Rows (by decide +kernel) x3y2Ok
  simp only [x3y2Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 3 2 (bits 245772)=Bare48504.bank19.toFinset := by decide +kernel
    exact Bare48504.reject19 k hk (eq ▸ allowSigned run)
def x3y3 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩]
def x3y3Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x3y3Ok : check x3y3 x3y3Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x3y3Rows : x3y3.all (CheckRow 3 3)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx3y3 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 3 3 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x3y3Rows (by decide +kernel) x3y3Ok
  simpa [x3y3Ends] using he
def x3y4 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩]
def x3y4Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x3y4Ok : check x3y4 x3y4Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x3y4Rows : x3y4.all (CheckRow 3 4)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx3y4 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 3 4 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x3y4Rows (by decide +kernel) x3y4Ok
  simpa [x3y4Ends] using he
def x3y5 : List Clause := [⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨358,[1, 2, 5, 6, 8],53,52⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨157697,[0, 11, 13, 14, 17],19,17⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨5769220,[2, 11, 19, 20, 22],53,49⟩,⟨9963524,[2, 11, 19, 20, 23],21,17⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨303071296,[6, 15, 20, 25, 28],53,37⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨5245262,[1, 2, 3, 6, 8, 11, 20, 22],53,56⟩,⟨5767532,[2, 3, 5, 6, 8, 19, 20, 22],53,50⟩,⟨9055237,[0, 2, 10, 11, 13, 17, 19, 23],7,17⟩,⟨10120192,[10, 11, 13, 14, 17, 19, 20, 23],22,17⟩,⟨269517254,[1, 2, 6, 7, 8, 15, 20, 28],53,44⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨894599168,[15, 17, 20, 22, 24, 26, 28, 29],60,13⟩,⟨275775948,[2, 3, 6, 7, 8, 20, 21, 22, 28],53,42⟩,⟨889442304,[12, 14, 15, 16, 17, 24, 26, 28, 29],58,13⟩]
def x3y5Ends : List Nat := [721096]
set_option maxHeartbeats 0 in
theorem x3y5Ok : check x3y5 x3y5Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x3y5Rows : x3y5.all (CheckRow 3 5)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx3y5 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 3 5 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x3y5Rows (by decide +kernel) x3y5Ok
  simp only [x3y5Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 3 5 (bits 721096)=Bare48504.bank20.toFinset := by decide +kernel
    exact Bare48504.reject20 k hk (eq ▸ allowSigned run)
def x4y0 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩]
def x4y0Ends : List Nat := [201850891]
set_option maxHeartbeats 0 in
theorem x4y0Ok : check x4y0 x4y0Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x4y0Rows : x4y0.all (CheckRow 4 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx4y0 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 4 0 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x4y0Rows (by decide +kernel) x4y0Ok
  simp only [x4y0Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 4 0 (bits 201850891)=Bare48504.bank21.toFinset := by decide +kernel
    exact Bare48504.reject21 k hk (eq ▸ allowSigned run)
def x4y1 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩]
def x4y1Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x4y1Ok : check x4y1 x4y1Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x4y1Rows : x4y1.all (CheckRow 4 1)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx4y1 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 4 1 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x4y1Rows (by decide +kernel) x4y1Ok
  simpa [x4y1Ends] using he
def x4y2 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨406,[1, 2, 4, 7, 8],45,44⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨169985,[0, 11, 12, 15, 17],11,9⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨100933648,[4, 13, 18, 25, 26],45,37⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨608305408,[8, 17, 22, 26, 29],45,13⟩,⟨612499712,[8, 17, 23, 26, 29],41,9⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨67379510,[1, 2, 4, 5, 8, 13, 18, 26],45,52⟩,⟨71435030,[1, 2, 4, 8, 9, 17, 22, 26],45,28⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨545491201,[0, 8, 11, 15, 16, 17, 23, 29],35,9⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨776209332,[2, 4, 5, 7, 8, 9, 18, 22, 25, 26, 27, 29],45,6⟩]
def x4y2Ends : List Nat := [3888]
set_option maxHeartbeats 0 in
theorem x4y2Ok : check x4y2 x4y2Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x4y2Rows : x4y2.all (CheckRow 4 2)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx4y2 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 4 2 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x4y2Rows (by decide +kernel) x4y2Ok
  simp only [x4y2Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 4 2 (bits 3888)=Bare48504.bank22.toFinset := by decide +kernel
    exact Bare48504.reject22 k hk (eq ▸ allowSigned run)
def x4y3 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩]
def x4y3Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x4y3Ok : check x4y3 x4y3Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x4y3Rows : x4y3.all (CheckRow 4 3)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx4y3 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 4 3 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x4y3Rows (by decide +kernel) x4y3Ok
  simpa [x4y3Ends] using he
def x4y4 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩]
def x4y4Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x4y4Ok : check x4y4 x4y4Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x4y4Rows : x4y4.all (CheckRow 4 4)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx4y4 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 4 4 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x4y4Rows (by decide +kernel) x4y4Ok
  simpa [x4y4Ends] using he
def x4y5 : List Clause := [⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨604111104,[8, 17, 26, 29],41,13⟩,⟨358,[1, 2, 5, 6, 8],53,52⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨157697,[0, 11, 13, 14, 17],19,17⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨5769220,[2, 11, 19, 20, 22],53,49⟩,⟨9963524,[2, 11, 19, 20, 23],21,17⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨151527440,[4, 13, 19, 24, 27],25,17⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨339870208,[9, 17, 22, 26, 28],60,28⟩,⟨343998976,[9, 16, 23, 26, 28],58,26⟩,⟨675348992,[9, 16, 22, 27, 29],38,6⟩,⟨679543040,[8, 16, 23, 27, 29],35,3⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨197379,[0, 1, 8, 9, 16, 17],35,28⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4392450,[1, 9, 10, 16, 17, 22],38,28⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨8454921,[0, 3, 8, 9, 16, 23],35,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨12649992,[3, 9, 10, 16, 22, 23],38,26⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67240722,[1, 4, 8, 9, 17, 26],41,28⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨75498264,[3, 4, 8, 9, 23, 26],41,26⟩,⟨537100545,[0, 8, 15, 16, 17, 29],35,13⟩,⟨541295616,[10, 15, 16, 17, 22, 29],38,13⟩,⟨5245262,[1, 2, 3, 6, 8, 11, 20, 22],53,56⟩,⟨5767532,[2, 3, 5, 6, 8, 19, 20, 22],53,50⟩,⟨9055237,[0, 2, 10, 11, 13, 17, 19, 23],7,17⟩,⟨10120192,[10, 11, 13, 14, 17, 19, 20, 23],22,17⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨134887441,[0, 4, 11, 12, 13, 17, 19, 27],11,17⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨335761922,[1, 9, 12, 14, 16, 17, 26, 28],58,28⟩,⟨349438472,[3, 9, 18, 20, 22, 23, 26, 28],60,26⟩,⟨671155105,[0, 5, 7, 8, 9, 16, 27, 29],35,6⟩,⟨686359552,[10, 16, 19, 21, 22, 23, 27, 29],38,3⟩,⟨780665104,[4, 8, 19, 23, 25, 26, 27, 29],41,3⟩,⟨143539200,[10, 11, 12, 13, 17, 18, 19, 23, 27],14,17⟩,⟨771752880,[4, 5, 7, 8, 9, 25, 26, 27, 29],41,6⟩]
def x4y5Ends : List Nat := [1062656]
set_option maxHeartbeats 0 in
theorem x4y5Ok : check x4y5 x4y5Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x4y5Rows : x4y5.all (CheckRow 4 5)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx4y5 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 4 5 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x4y5Rows (by decide +kernel) x4y5Ok
  simp only [x4y5Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 4 5 (bits 1062656)=Bare48504.bank23.toFinset := by decide +kernel
    exact Bare48504.reject23 k hk (eq ▸ allowSigned run)
def x5y0 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩]
def x5y0Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x5y0Ok : check x5y0 x5y0Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x5y0Rows : x5y0.all (CheckRow 5 0)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx5y0 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 5 0 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x5y0Rows (by decide +kernel) x5y0Ok
  simpa [x5y0Ends] using he
def x5y1 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩]
def x5y1Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x5y1Ok : check x5y1 x5y1Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x5y1Rows : x5y1.all (CheckRow 5 1)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx5y1 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 5 1 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x5y1Rows (by decide +kernel) x5y1Ok
  simpa [x5y1Ends] using he
def x5y2 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨406,[1, 2, 4, 7, 8],45,44⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨169985,[0, 11, 12, 15, 17],11,9⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨100933648,[4, 13, 18, 25, 26],45,37⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨555778112,[6, 15, 21, 24, 29],25,9⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨3087,[0, 1, 2, 3, 10, 11],7,56⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨67379510,[1, 2, 4, 5, 8, 13, 18, 26],45,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨539150401,[0, 6, 11, 14, 15, 17, 21, 29],19,9⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩]
def x5y2Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x5y2Ok : check x5y2 x5y2Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x5y2Rows : x5y2.all (CheckRow 5 2)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx5y2 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 5 2 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x5y2Rows (by decide +kernel) x5y2Ok
  simpa [x5y2Ends] using he
def x5y3 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨6171,[0, 1, 3, 4, 11, 12],11,56⟩,⟨9255,[0, 1, 2, 5, 10, 13],7,52⟩,⟨12339,[0, 1, 4, 5, 12, 13],11,52⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨269322,[1, 3, 10, 11, 12, 18],14,56⟩,⟨275490,[1, 5, 10, 12, 13, 18],14,52⟩,⟨525357,[0, 2, 3, 5, 10, 19],7,50⟩,⟨528441,[0, 3, 4, 5, 12, 19],11,50⟩,⟨535557,[0, 2, 10, 11, 13, 19],7,49⟩,⟨538641,[0, 4, 11, 12, 13, 19],11,49⟩,⟨791592,[3, 5, 10, 12, 18, 19],14,50⟩,⟨801792,[10, 11, 12, 13, 18, 19],14,49⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩]
def x5y3Ends : List Nat := [536776]
set_option maxHeartbeats 0 in
theorem x5y3Ok : check x5y3 x5y3Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x5y3Rows : x5y3.all (CheckRow 5 3)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx5y3 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 5 3 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x5y3Rows (by decide +kernel) x5y3Ok
  simp only [x5y3Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 5 3 (bits 536776)=Bare48504.bank24.toFinset := by decide +kernel
    exact Bare48504.reject24 k hk (eq ▸ allowSigned run)
def x5y4 : List Clause := [⟨90,[1, 3, 4, 6],25,56⟩,⟨102,[1, 2, 5, 6],21,52⟩,⟨105,[0, 3, 5, 6],19,50⟩,⟨153,[0, 3, 4, 7],11,42⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨25602,[1, 10, 13, 14],22,52⟩,⟨26625,[0, 11, 13, 14],19,49⟩,⟨37890,[1, 10, 12, 15],14,44⟩,⟨41985,[0, 10, 13, 15],7,37⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨1573896,[3, 10, 19, 20],22,50⟩,⟨1574916,[2, 11, 19, 20],21,49⟩,⟨2360328,[3, 10, 18, 21],14,42⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨17309712,[4, 13, 19, 24],25,49⟩,⟨34635840,[6, 15, 20, 25],21,37⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨18507,[0, 1, 3, 6, 11, 14],19,56⟩,⟨24675,[0, 1, 5, 6, 13, 14],19,52⟩,⟨33927,[0, 1, 2, 7, 10, 15],7,44⟩,⟨37011,[0, 1, 4, 7, 12, 15],11,44⟩,⟨49347,[0, 1, 6, 7, 14, 15],19,44⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨1050702,[1, 2, 3, 6, 11, 20],21,56⟩,⟨1068042,[1, 3, 10, 11, 14, 20],22,56⟩,⟨1081542,[1, 2, 6, 7, 15, 20],21,44⟩,⟨1098882,[1, 7, 10, 14, 15, 20],22,44⟩,⟨1572972,[2, 3, 5, 6, 19, 20],21,50⟩,⟨1600512,[10, 11, 13, 14, 19, 20],22,49⟩,⟨2098317,[0, 2, 3, 7, 10, 21],7,42⟩,⟨2113737,[0, 3, 6, 7, 14, 21],19,42⟩,⟨3145932,[2, 3, 6, 7, 20, 21],21,42⟩,⟨3163272,[3, 7, 10, 14, 20, 21],22,42⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨16785522,[1, 4, 5, 6, 13, 24],25,52⟩,⟨16810194,[1, 4, 6, 7, 15, 24],25,44⟩,⟨17301624,[3, 4, 5, 6, 19, 24],25,50⟩,⟨18874584,[3, 4, 6, 7, 21, 24],25,42⟩,⟨33599505,[0, 4, 12, 13, 15, 25],11,37⟩,⟨33611841,[0, 6, 13, 14, 15, 25],19,37⟩,⟨33862656,[10, 12, 13, 15, 18, 25],14,37⟩,⟨34661376,[10, 13, 14, 15, 20, 25],22,37⟩,⟨50372688,[4, 6, 13, 15, 24, 25],25,37⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩]
def x5y4Ends : List Nat := [1062080]
set_option maxHeartbeats 0 in
theorem x5y4Ok : check x5y4 x5y4Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x5y4Rows : x5y4.all (CheckRow 5 4)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx5y4 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 5 4 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x5y4Rows (by decide +kernel) x5y4Ok
  simp only [x5y4Ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl
  · have eq : words 5 4 (bits 1062080)=Bare48504.bank25.toFinset := by decide +kernel
    exact Bare48504.reject25 k hk (eq ▸ allowSigned run)
def x5y5 : List Clause := [⟨282,[1, 3, 4, 8],41,56⟩,⟨297,[0, 3, 5, 8],35,50⟩,⟨393,[0, 3, 7, 8],35,42⟩,⟨402,[1, 4, 7, 8],41,44⟩,⟨408,[3, 4, 7, 8],41,42⟩,⟨537,[0, 3, 4, 9],11,26⟩,⟨582,[1, 2, 6, 9],21,28⟩,⟨585,[0, 3, 6, 9],19,26⟩,⟨594,[1, 4, 6, 9],25,28⟩,⟨600,[3, 4, 6, 9],25,26⟩,⟨74754,[1, 10, 13, 16],38,52⟩,⟨75777,[0, 11, 13, 16],35,49⟩,⟨99330,[1, 10, 15, 16],38,44⟩,⟨106497,[0, 13, 15, 16],35,37⟩,⟨107520,[10, 13, 15, 16],38,37⟩,⟨136194,[1, 10, 12, 17],14,28⟩,⟨148482,[1, 10, 14, 17],22,28⟩,⟨164865,[0, 10, 15, 17],7,13⟩,⟨167937,[0, 12, 15, 17],11,13⟩,⟨168960,[10, 12, 15, 17],14,13⟩,⟨4719624,[3, 10, 19, 22],38,50⟩,⟨6292488,[3, 10, 21, 22],38,42⟩,⟨8651784,[3, 10, 18, 23],14,26⟩,⟨9438216,[3, 10, 20, 23],22,26⟩,⟨67641360,[4, 13, 19, 26],41,49⟩,⟨100671504,[4, 13, 25, 26],41,37⟩,⟨537952320,[6, 15, 20, 29],21,13⟩,⟨553680960,[6, 15, 24, 29],25,13⟩,⟨358,[1, 2, 5, 6, 8],53,52⟩,⟨677,[0, 2, 5, 7, 9],7,6⟩,⟨88066,[1, 11, 12, 14, 16],58,56⟩,⟨157697,[0, 11, 13, 14, 17],19,17⟩,⟨5507080,[3, 11, 18, 20, 22],60,56⟩,⟨5769220,[2, 11, 19, 20, 22],53,49⟩,⟨9963524,[2, 11, 19, 20, 23],21,17⟩,⟨11011076,[2, 10, 19, 21, 23],7,3⟩,⟨84156448,[5, 13, 18, 24, 26],60,52⟩,⟨84414496,[5, 12, 19, 24, 26],58,50⟩,⟨151527440,[4, 13, 19, 24, 27],25,17⟩,⟨168038432,[5, 12, 18, 25, 27],14,6⟩,⟨168300560,[4, 12, 19, 25, 27],11,3⟩,⟨286294144,[7, 15, 20, 24, 28],60,44⟩,⟨287326336,[7, 14, 21, 24, 28],58,42⟩,⟨303071296,[6, 15, 20, 25, 28],53,37⟩,⟨571490432,[7, 14, 20, 25, 29],22,6⟩,⟨572538944,[6, 14, 21, 25, 29],19,3⟩,⟨67851,[0, 1, 3, 8, 11, 16],35,56⟩,⟨74019,[0, 1, 5, 8, 13, 16],35,52⟩,⟨98691,[0, 1, 7, 8, 15, 16],35,44⟩,⟨132615,[0, 1, 2, 9, 10, 17],7,28⟩,⟨135699,[0, 1, 4, 9, 12, 17],11,28⟩,⟨148035,[0, 1, 6, 9, 14, 17],19,28⟩,⟨4262922,[1, 3, 10, 11, 16, 22],38,56⟩,⟨4795392,[10, 11, 13, 16, 19, 22],38,49⟩,⟨8390157,[0, 2, 3, 9, 10, 23],7,26⟩,⟨9437772,[2, 3, 6, 9, 20, 23],21,26⟩,⟨67117362,[1, 4, 5, 8, 13, 26],41,52⟩,⟨67633464,[3, 4, 5, 8, 19, 26],41,50⟩,⟨537051201,[0, 6, 14, 15, 17, 29],19,13⟩,⟨538100736,[10, 14, 15, 17, 20, 29],22,13⟩,⟨5245262,[1, 2, 3, 6, 8, 11, 20, 22],53,56⟩,⟨5767532,[2, 3, 5, 6, 8, 19, 20, 22],53,50⟩,⟨9055237,[0, 2, 10, 11, 13, 17, 19, 23],7,17⟩,⟨10120192,[10, 11, 13, 14, 17, 19, 20, 23],22,17⟩,⟨83980322,[1, 5, 12, 13, 14, 16, 24, 26],58,52⟩,⟨84506624,[11, 12, 13, 14, 16, 19, 24, 26],58,49⟩,⟨89915432,[3, 5, 18, 19, 20, 22, 24, 26],60,50⟩,⟨89925632,[11, 13, 18, 19, 20, 22, 24, 26],60,49⟩,⟨134887441,[0, 4, 11, 12, 13, 17, 19, 27],11,17⟩,⟨167776945,[0, 4, 5, 7, 9, 12, 25, 27],11,6⟩,⟨179049472,[10, 12, 18, 19, 21, 23, 25, 27],14,3⟩,⟨269517254,[1, 2, 6, 7, 8, 15, 20, 28],53,44⟩,⟨285331586,[1, 7, 12, 14, 15, 16, 24, 28],58,44⟩,⟨292814984,[3, 7, 18, 20, 21, 22, 24, 28],60,42⟩,⟨387227648,[13, 15, 18, 20, 24, 25, 26, 28],60,37⟩,⟨570442465,[0, 5, 6, 7, 9, 14, 25, 29],19,6⟩,⟨571474660,[2, 5, 6, 7, 9, 20, 25, 29],21,6⟩,⟨582484036,[2, 6, 19, 20, 21, 23, 25, 29],21,3⟩,⟨582501376,[10, 14, 19, 20, 21, 23, 25, 29],22,3⟩,⟨724041808,[4, 6, 19, 21, 24, 25, 27, 29],25,3⟩,⟨143539200,[10, 11, 12, 13, 17, 18, 19, 23, 27],14,17⟩,⟨275775948,[2, 3, 6, 7, 8, 20, 21, 22, 28],53,42⟩,⟨386002944,[12, 13, 14, 15, 16, 24, 25, 26, 28],58,37⟩,⟨721421040,[4, 5, 6, 7, 9, 24, 25, 27, 29],25,6⟩]
def x5y5Ends : List Nat := []
set_option maxHeartbeats 0 in
theorem x5y5Ok : check x5y5 x5y5Ends 6 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem x5y5Rows : x5y5.all (CheckRow 5 5)=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rejectx5y5 {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Bare48504.Impossible false Bare48504.goal 7 (words 5 5 Q) := by
  intro k hk run
  obtain ⟨e,he,rfl⟩:=classify run sub cap x5y5Rows (by decide +kernel) x5y5Ok
  simpa [x5y5Ends] using he

set_option maxHeartbeats 0 in
theorem oneBypass (a b : Fin 6) {Q : Finset Nat} (sub : Q⊆Finset.range 30) (cap : Q.card≤6) :
    Bare48504.Impossible false Bare48504.goal 7 (words a.val b.val Q) := by
  fin_cases a <;> fin_cases b
  · exact rejectx0y0 sub cap
  · exact rejectx0y1 sub cap
  · exact rejectx0y2 sub cap
  · exact rejectx0y3 sub cap
  · exact rejectx0y4 sub cap
  · exact rejectx0y5 sub cap
  · exact rejectx1y0 sub cap
  · exact rejectx1y1 sub cap
  · exact rejectx1y2 sub cap
  · exact rejectx1y3 sub cap
  · exact rejectx1y4 sub cap
  · exact rejectx1y5 sub cap
  · exact rejectx2y0 sub cap
  · exact rejectx2y1 sub cap
  · exact rejectx2y2 sub cap
  · exact rejectx2y3 sub cap
  · exact rejectx2y4 sub cap
  · exact rejectx2y5 sub cap
  · exact rejectx3y0 sub cap
  · exact rejectx3y1 sub cap
  · exact rejectx3y2 sub cap
  · exact rejectx3y3 sub cap
  · exact rejectx3y4 sub cap
  · exact rejectx3y5 sub cap
  · exact rejectx4y0 sub cap
  · exact rejectx4y1 sub cap
  · exact rejectx4y2 sub cap
  · exact rejectx4y3 sub cap
  · exact rejectx4y4 sub cap
  · exact rejectx4y5 sub cap
  · exact rejectx5y0 sub cap
  · exact rejectx5y1 sub cap
  · exact rejectx5y2 sub cap
  · exact rejectx5y3 sub cap
  · exact rejectx5y4 sub cap
  · exact rejectx5y5 sub cap

set_option maxHeartbeats 0 in
private theorem inj42 : ∀ i j : Fin 42,signal i.val=signal j.val → i=j := by decide +kernel
private theorem sigInj {i j : Nat} (hi : i<42) (hj : j<42) (eq : signal i=signal j) : i=j :=
  congrArg Fin.val (inj42 ⟨i,hi⟩ ⟨j,hj⟩ eq)
lemma bankCard (a b : Fin 6) {Q : Finset Nat} (sub : Q⊆Finset.range 30) :
    (words a.val b.val Q).card=Q.card+2 := by
  have ha:=a.isLt
  have hb:=b.isLt
  have bnd {i} (h : i∈Q) : i<30 := Finset.mem_range.mp (sub h)
  have injury : Set.InjOn signal (Q : Set Nat) := by
    intro i hi j hj common
    have ai:=bnd hi
    have aj:=bnd hj
    exact sigInj (by omega) (by omega) common
  have outside {i : Nat} (big : 30 ≤ i) (small : i < 42) : signal i∉Q.image signal := by
    intro member
    obtain ⟨j,hj,same⟩:=Finset.mem_image.mp member
    have bound:=bnd hj
    have := sigInj (by omega) small same
    omega
  have an := outside (i:=36+a.val) (by omega) (by omega)
  have bn := outside (i:=30+b.val) (by omega) (by omega)
  have diff : signal (36+a.val)≠signal (30+b.val) := by
    intro bad
    have h := sigInj (by omega) (by omega) bad
    omega
  have outer : signal (36+a.val)∉insert (signal (30+b.val)) (Q.image signal) := by
    simpa only [Finset.mem_insert,not_or] using And.intro diff an
  unfold words
  rw [Finset.card_insert_of_notMem outer,Finset.card_insert_of_notMem bn,Finset.card_image_of_injOn injury]
lemma classCard {a b k : Nat} {Q : Finset Nat} {rows : List Clause} {ends : List Nat}
    (run : Bare48504.Live false Bare48504.goal k (words a b Q)) (subQ : Q⊆Finset.range 30) (cap : Q.card≤6)
    (cert : rows.all (CheckRow a b)=true) (size : ∀ e∈ends,(bits e).card=6)
    (chk : check rows ends 6 0=true) : Q.card=6 := by
  obtain ⟨e,he,rfl⟩:=classify run subQ cap cert size chk
  exact size e he
set_option maxHeartbeats 0 in
theorem sixPaid (a b : Fin 6) {Q : Finset Nat} {k : Nat}
    (run : Bare48504.Live false Bare48504.goal k (words a.val b.val Q))
    (sub : Q⊆Finset.range 30) (cap : Q.card≤6) : Q.card=6 := by
  fin_cases a <;> fin_cases b
  · exact classCard run sub cap x0y0Rows (by decide +kernel) x0y0Ok
  · exact classCard run sub cap x0y1Rows (by decide +kernel) x0y1Ok
  · exact classCard run sub cap x0y2Rows (by decide +kernel) x0y2Ok
  · exact classCard run sub cap x0y3Rows (by decide +kernel) x0y3Ok
  · exact classCard run sub cap x0y4Rows (by decide +kernel) x0y4Ok
  · exact classCard run sub cap x0y5Rows (by decide +kernel) x0y5Ok
  · exact classCard run sub cap x1y0Rows (by decide +kernel) x1y0Ok
  · exact classCard run sub cap x1y1Rows (by decide +kernel) x1y1Ok
  · exact classCard run sub cap x1y2Rows (by decide +kernel) x1y2Ok
  · exact classCard run sub cap x1y3Rows (by decide +kernel) x1y3Ok
  · exact classCard run sub cap x1y4Rows (by decide +kernel) x1y4Ok
  · exact classCard run sub cap x1y5Rows (by decide +kernel) x1y5Ok
  · exact classCard run sub cap x2y0Rows (by decide +kernel) x2y0Ok
  · exact classCard run sub cap x2y1Rows (by decide +kernel) x2y1Ok
  · exact classCard run sub cap x2y2Rows (by decide +kernel) x2y2Ok
  · exact classCard run sub cap x2y3Rows (by decide +kernel) x2y3Ok
  · exact classCard run sub cap x2y4Rows (by decide +kernel) x2y4Ok
  · exact classCard run sub cap x2y5Rows (by decide +kernel) x2y5Ok
  · exact classCard run sub cap x3y0Rows (by decide +kernel) x3y0Ok
  · exact classCard run sub cap x3y1Rows (by decide +kernel) x3y1Ok
  · exact classCard run sub cap x3y2Rows (by decide +kernel) x3y2Ok
  · exact classCard run sub cap x3y3Rows (by decide +kernel) x3y3Ok
  · exact classCard run sub cap x3y4Rows (by decide +kernel) x3y4Ok
  · exact classCard run sub cap x3y5Rows (by decide +kernel) x3y5Ok
  · exact classCard run sub cap x4y0Rows (by decide +kernel) x4y0Ok
  · exact classCard run sub cap x4y1Rows (by decide +kernel) x4y1Ok
  · exact classCard run sub cap x4y2Rows (by decide +kernel) x4y2Ok
  · exact classCard run sub cap x4y3Rows (by decide +kernel) x4y3Ok
  · exact classCard run sub cap x4y4Rows (by decide +kernel) x4y4Ok
  · exact classCard run sub cap x4y5Rows (by decide +kernel) x4y5Ok
  · exact classCard run sub cap x5y0Rows (by decide +kernel) x5y0Ok
  · exact classCard run sub cap x5y1Rows (by decide +kernel) x5y1Ok
  · exact classCard run sub cap x5y2Rows (by decide +kernel) x5y2Ok
  · exact classCard run sub cap x5y3Rows (by decide +kernel) x5y3Ok
  · exact classCard run sub cap x5y4Rows (by decide +kernel) x5y4Ok
  · exact classCard run sub cap x5y5Rows (by decide +kernel) x5y5Ok

theorem paidFront (a b : Fin 6) {Q : Finset Nat} {k : Nat}
    (run : Bare48504.Live false Bare48504.goal k (words a.val b.val Q))
    (sub : Q⊆Finset.range 30) : 15 ≤ Q.card+1+k := by
  by_contra! h
  have wide := Bare48504.kwWidth run
  rw [bankCard a b sub] at wide
  have cap : Q.card≤6 := by omega
  have six := sixPaid a b run sub cap
  exact oneBypass a b sub cap k (by omega) run
end Front48504
