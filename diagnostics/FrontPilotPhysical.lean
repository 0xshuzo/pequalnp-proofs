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
    | none => simp [check,failed,seen] at good
    | some c =>
      have hc := List.mem_of_find?_eq_some seen
      have hz := List.find?_some (p:=zero m) (a:=c) seen
      obtain ⟨j,hj,hs,absent,hlt⟩:=next m c hc hz
      have pass : c.gates.all (fun i => check rows ends r (m ||| 2^i))=true := by
        simpa [check,failed,seen] using good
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
    cases w.getLsbD p <;> cases w.getLsbD n <;> cases z.getLsbD p <;> cases z.getLsbD n <;> simp_all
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

end Front48504
