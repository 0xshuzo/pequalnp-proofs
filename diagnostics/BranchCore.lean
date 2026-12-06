import PEqualNP.Defs
namespace PEqualNP.Outside.L_clb_709_aux.Replay
abbrev I := Fin 330
abbrev Pt := I × I
def num (p : Pt) : Nat := 512*p.1.val+p.2.val
def row (n : Nat) := n / 512
def col (n : Nat) := n % 512
def bit (z k : Nat) : Prop := z.testBit k = true
def inside (X Y : Nat) (p : Pt) : Prop := bit X p.1.val ∧ bit Y p.2.val
def has (a : Array Nat) (i j : Nat) : Bool := (a[i]?.getD 0).testBit j
def Valid (dis forb : Array Nat) (s : Finset Pt) : Prop :=
 (∀ p ∈ s, has dis p.1 p.2 = true) ∧
 (∀ p ∈ s, ∀ q ∈ s, has forb p.1 q.2 = false)
def Cap (dis forb : Array Nat) (X Y : Nat) : Prop :=
 ∀ s : Finset Pt, Valid dis forb s → (∀ p ∈ s, inside X Y p) → s.card ≤ 150
def conflict (forb : Array Nat) (u v : Nat) : Bool :=
 has forb (row u) (col v) || has forb (row v) (col u)
def clique (forb : Array Nat) : List Nat → Bool
 | [] => true
 | u::us => (us.all (conflict forb u)) && clique forb us
def pack (ls : List Nat) : Nat := ls.foldl (fun acc k => acc ||| (2^k)) 0
def covered (dis : Array Nat) (X Y bank : Nat) : Bool :=
 (List.range 330).all fun i => !(X.testBit i) ||
   let r := (dis[i]?.getD 0) &&& Y
   ((bank >>> (512*i)) &&& r == r)
def leaf (dis forb : Array Nat) (X Y : Nat) (cs : List (List Nat)) : Bool :=
 decide (cs.length ≤ 150) && cs.all (clique forb) && covered dis X Y (pack cs.flatten)
end PEqualNP.Outside.L_clb_709_aux.Replay
namespace PEqualNP.Outside.L_clb_709_aux.Replay

def tableMap (m : Array (Array Nat)) (s : Nat) (i : I) : I :=
 ⟨(((m[s]?.getD #[])[i.val]?.getD i.val) % 330), Nat.mod_lt _ (by decide)⟩
def runMap (m : Array (Array Nat)) (ls : List Nat) (i : I) : I :=
 ls.foldl (fun j k => tableMap m k j) i
structure Law (dis forb : Array Nat) (f : I→I) : Prop where
 inj : Function.Injective f
 disj : ∀ i j, has dis (f i) (f j) = has dis i j
 forbid : ∀ i j, has forb (f i) (f j) = has forb i j
theorem runLaw {dis forb : Array Nat} {m : Array (Array Nat)}
 (h : ∀ k, k < m.size → Law dis forb (tableMap m k))
 (l : List Nat) (hl : ∀ k ∈ l, k < m.size) : Law dis forb (runMap m l) := by
 induction l with
 | nil => exact ⟨fun _ _ e => e,fun _ _ => rfl,fun _ _ => rfl⟩
 | cons a l ih =>
   have ha := h a (hl a (by simp))
   have hb := ih (fun k hk => hl k (by simp [hk]))
   exact ⟨fun _ _ e => ha.inj (hb.inj e),
     fun i j => (hb.disj _ _).trans (ha.disj i j),
     fun i j => (hb.forbid _ _).trans (ha.forbid i j)⟩
def ren (f : I→I) (p : Pt) : Pt := (f p.1,f p.2)
theorem ren_inj {f : I→I} (h : Function.Injective f) : Function.Injective (ren f) := by
 intro p q e
 exact Prod.ext (h (congrArg Prod.fst e)) (h (congrArg Prod.snd e))
theorem image_valid {dis forb : Array Nat} {s : Finset Pt} {f : I → I}
 (law : Law dis forb f) (hs : Valid dis forb s) : Valid dis forb (s.image (ren f)) := by
 constructor
 · intro p hp
   obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
   exact (law.disj _ _).trans (hs.1 q hq)
 · intro p hp q hq
   obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
   obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
   exact (law.forbid _ _).trans (hs.2 a ha b hb)
def side (s : Bool) (p : Pt) : I := if s then p.2 else p.1
def WBox (X Y : Nat) (f : I → I) := ∀ i : I,
 (bit X i → bit X (f i)) ∧ (bit Y i → bit Y (f i))
def perms (paths : Array (List Nat)) (i : I) : List Nat := paths[i.val]?.getD []
def routes (m : Array (Array Nat)) (paths : Array (List Nat)) (X Y G : Nat) (r : I) :=
 ∀ i : I, bit G i →
 (∀k∈perms paths i, k < m.size) ∧
 runMap m (perms paths i) i = r ∧ WBox X Y (runMap m (perms paths i))
def incOK (right : Bool) (forb : Array Nat) (r : I) (X Y A B : Nat) :=
 if right then ∀ j:I, (bit X j → has forb j r = false → bit A j) ∧ (bit Y j → bit B j)
 else ∀ j:I, (bit X j → bit A j) ∧ (bit Y j → has forb r j = false → bit B j)
def excOK (right : Bool) (G X Y A B : Nat) :=
 if right then ∀ j:I, (bit X j → bit A j) ∧ (bit Y j → ¬ bit G j → bit B j)
 else ∀ j:I, (bit X j → ¬ bit G j → bit A j) ∧ (bit Y j → bit B j)
theorem splitCap {dis forb : Array Nat} {m : Array (Array Nat)}
 (h : ∀ k, k < m.size → Law dis forb (tableMap m k))
 (right : Bool) (r : I) (paths : Array (List Nat)) (G X Y A B C D : Nat)
 (pathsOK : routes m paths X Y G r)
 (inc : incOK right forb r X Y A B) (exc : excOK right G X Y C D)
 (yes : Cap dis forb A B) (no : Cap dis forb C D) : Cap dis forb X Y := by
 classical
 intro s hs inS
 by_cases hit : ∃ p ∈ s, bit G (side right p)
 · obtain ⟨p,hp,hpG⟩ := hit
   obtain ⟨hl,hr,stable⟩ := pathsOK _ hpG
   let f := runMap m (perms paths (side right p))
   have law : Law dis forb f := runLaw h _ hl
   have ht := image_valid law hs
   have bd := yes (s.image (ren f)) ht (by
     intro a ha
     obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
     have hq' := inS q hq
     have h1 := (stable q.1).1 hq'.1
     have h2 := (stable q.2).2 hq'.2
     have hp' := Finset.mem_image_of_mem (ren f) hp
     have hq'' := Finset.mem_image_of_mem (ren f) hq
     cases right with
     | false =>
       have eq : f p.1 = r := hr
       have z : has forb (f p.1) (f q.2) = false := ht.2 _ hp' _ hq''
       rw [eq] at z
       exact ⟨(inc _).1 h1,(inc _).2 h2 z⟩
     | true =>
       have eq : f p.2 = r := hr
       have z : has forb (f q.1) (f p.2) = false := ht.2 _ hq'' _ hp'
       rw [eq] at z
       exact ⟨(inc _).1 h1 z,(inc _).2 h2⟩)
   rwa [Finset.card_image_of_injective _ (ren_inj law.inj)] at bd
 · apply no s hs
   intro p hp
   obtain ⟨h1,h2⟩ := inS p hp
   have ng : ¬ bit G (side right p) := fun t => hit ⟨p,hp,t⟩
   cases right with
   | false => exact ⟨(exc _).1 h1 ng,(exc _).2 h2⟩
   | true => exact ⟨(exc _).1 h1,(exc _).2 h2 ng⟩
end PEqualNP.Outside.L_clb_709_aux.Replay
