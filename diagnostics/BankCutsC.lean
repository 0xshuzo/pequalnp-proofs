import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_602_aux.BankCuts

inductive Tape (base words : List Nat) : List Nat → Prop
| empty : Tape base words []
| gate {s : List Nat} {a b z : Nat} (prev : Tape base words s)
    (left : a∈base ∨ a∈s) (right : b∈base ∨ b∈s) (allowed : z∈words)
    (op : z=a&&&b ∨ z=a|||b) : Tape base words (z::s)

def valid (base words : List Nat) (out b : Nat) (K : List Nat) : Bool :=
  !(K.contains out) && base.all (fun p=>K.contains p) &&
    K.all (fun a=>K.all fun c=>[a&&&c,a|||c].all fun z=>decide (z∉words ∨ z=b ∨ z∈K))

theorem exclusion {base words : List Nat} {out b : Nat} {K t : List Nat}
    (hv : valid base words out b K=true) (ht : Tape base words t)
    (ho : out∈base ∨ out∈t) : b∈t := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at hv
  obtain ⟨⟨outside,start⟩,closed⟩:=hv
  have bas : ∀ x∈base,x∈K := by
    intro x hx
    simpa using start x hx
  by_contra never
  have keep (u : List Nat) (hu : Tape base words u) : b∉u → ∀ x∈u,x∈K := by
    induction hu with
    | empty => simp
    | @gate s a c z prev ha hc permitted op ih =>
      intro absent x hx
      have nz : z≠b := by intro eq; apply absent; simp [eq]
      have ns : b∉s := fun h=>absent (List.mem_cons_of_mem _ h)
      have prior:=ih ns
      have ac : a∈K := ha.elim (bas a) (prior a)
      have cc : c∈K := hc.elim (bas c) (prior c)
      obtain hEq|hx:=List.mem_cons.mp hx
      · subst x
        have zx : z∈[a&&&c,a|||c] := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using op
        have ch := of_decide_eq_true (closed a ac c cc z zx)
        exact (ch.resolve_left (not_not.mpr permitted)).resolve_left nz
      · exact prior x hx
  have outK := ho.elim (bas out) (keep t ht never out)
  simp [outK] at outside

theorem lower {base words : List Nat} {out : Nat} {cuts : List (Nat × List Nat)}
    (hc : cuts.all (fun q=>valid base words out q.1 q.2)=true)
    {t : List Nat} (ht : Tape base words t) (ho : out∈base ∨ out∈t) :
    (cuts.map Prod.fst).toFinset.card ≤ t.length := by
  have sub : (cuts.map Prod.fst).toFinset ⊆ t.toFinset := by
    intro b hb
    have bh : b∈cuts.map Prod.fst := by simpa using hb
    obtain ⟨q,mem,rfl⟩:=List.mem_map.mp bh
    have need := exclusion (List.all_eq_true.mp hc q mem) ht ho
    simpa using need
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le t)

def W0 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000,0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffccffccff00ff00ffccffccff00ff00ffccffccff00ff00ffccffccff00ff00fcccfcccf000f000fcccfcccf000f000fcccfcccf000f000fcccfcccf000f000,0xfffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0,0xfffffffffffff0f0fffffffffffff0f000000000000000000000000000000000fffffffffffff0f0fffffffffffff0f000000000000000000000000000000000,0xffffffffffffffffffffffff00000000ffffffffffffffffffffffff00000000ffff0000ffff00000000000000000000ffff0000ffff00000000000000000000,0xfffffffffffffffffffffffffffff0f0ffffffffffffffffffffffff00000000fffffffffffff0f0fffffffffffff0f0ffff0000ffff00000000000000000000,0xfffffffffffffffffffffffffffffff0ffffffffffffffffffffffffff00ff00fffffffffffff0f0fffffffffffff0f0fffffcccfffff000fcccfcccf000f000]
def B0 := W0.take 10
def cuts0 : List (Nat × List Nat) := [
  (W0[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] : List Nat).map (fun j=>W0[j]!)),
  (W0[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W0[j]!)),
  (W0[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20] : List Nat).map (fun j=>W0[j]!)),
  (W0[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W0[j]!)),
  (W0[14]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W0[j]!)),
  (W0[15]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19] : List Nat).map (fun j=>W0[j]!)),
  (W0[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] : List Nat).map (fun j=>W0[j]!)),
  (W0[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W0[j]!)),
  (W0[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20] : List Nat).map (fun j=>W0[j]!)),
  (W0[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] : List Nat).map (fun j=>W0[j]!)),
  (W0[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] : List Nat).map (fun j=>W0[j]!)),
  (W0[21]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W0[j]!)),
  (W0[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W0[j]!))]
def out0 := W0[22]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks0 : (cuts0.all (fun q=>valid B0 W0 out0 q.1 q.2)=true) ∧ (cuts0.map Prod.fst).toFinset.card=13 := by decide +kernel
theorem floor0 (t : List Nat) (h : Tape B0 W0 t) (o : out0∈B0 ∨ out0∈t) : 13≤t.length := by
  have bound:=lower checks0.1 h o
  rw [checks0.2] at bound
  exact bound

def W1 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa,0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000,0xffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffffaaaa0000ffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaaaa0000,0xfffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0,0xfffffffffffff0f0fffffffffffff0f000000000000000000000000000000000fffffffffffff0f0fffffffffffff0f000000000000000000000000000000000,0xffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffffaaaa0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000,0xfffffffffffffffffffffffffffff0f0ffffffffffffffffffffffffaaaa0000fffffffffffff0f0fffffffffffff0f0ffff0000ffff0000aaaa0000aaaa0000,0xfffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffaaff00fffffffffffffaf0fffffffffffffaf0fffffa00fffffa00faaafa00faaafa00]
def B1 := W1.take 10
def cuts1 : List (Nat × List Nat) := [
  (W1[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W1[j]!)),
  (W1[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 19, 20] : List Nat).map (fun j=>W1[j]!)),
  (W1[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 19, 20] : List Nat).map (fun j=>W1[j]!)),
  (W1[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16] : List Nat).map (fun j=>W1[j]!)),
  (W1[14]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W1[j]!)),
  (W1[15]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20] : List Nat).map (fun j=>W1[j]!)),
  (W1[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W1[j]!)),
  (W1[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20] : List Nat).map (fun j=>W1[j]!)),
  (W1[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] : List Nat).map (fun j=>W1[j]!)),
  (W1[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] : List Nat).map (fun j=>W1[j]!)),
  (W1[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] : List Nat).map (fun j=>W1[j]!)),
  (W1[21]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W1[j]!)),
  (W1[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W1[j]!)),
  (W1[23]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W1[j]!))]
def out1 := W1[23]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks1 : (cuts1.all (fun q=>valid B1 W1 out1 q.1 q.2)=true) ∧ (cuts1.map Prod.fst).toFinset.card=14 := by decide +kernel
theorem floor1 (t : List Nat) (h : Tape B1 W1 t) (o : out1∈B1 ∨ out1∈t) : 14≤t.length := by
  have bound:=lower checks1.1 h o
  rw [checks1.2] at bound
  exact bound

def W2 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa,0xcccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888,0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000,0xffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffffaaaa0000ffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaaaa0000,0xffccffccff88ff88ffccffccff88ff88ffccffccff88ff88ffccffccff88ff88eecceeccaa88aa88eecceeccaa88aa88eecceeccaa88aa88eecceeccaa88aa88,0xffffffffffff0000ffffffffffff000000000000000000000000000000000000ffffffffffff0000ffffffffffff000000000000000000000000000000000000,0xffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffffaaaa0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000,0xffffffffffffffffffffffffffff0000ffffffffffffffffffffffffaaaa0000ffffffffffff0000ffffffffffff0000ffff0000ffff0000aaaa0000aaaa0000,0xffffffffffffffffffffffffffffff88ffffffffffffffffffffffffffaaff88ffffffffffffaa88ffffffffffffaa88ffffeeccffffaa88eeeeeeccaaaaaa88]
def B2 := W2.take 10
def cuts2 : List (Nat × List Nat) := [
  (W2[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W2[j]!)),
  (W2[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 20] : List Nat).map (fun j=>W2[j]!)),
  (W2[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 16, 20] : List Nat).map (fun j=>W2[j]!)),
  (W2[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22] : List Nat).map (fun j=>W2[j]!)),
  (W2[14]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19] : List Nat).map (fun j=>W2[j]!)),
  (W2[15]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 20] : List Nat).map (fun j=>W2[j]!)),
  (W2[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22] : List Nat).map (fun j=>W2[j]!)),
  (W2[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20] : List Nat).map (fun j=>W2[j]!)),
  (W2[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] : List Nat).map (fun j=>W2[j]!)),
  (W2[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22] : List Nat).map (fun j=>W2[j]!)),
  (W2[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] : List Nat).map (fun j=>W2[j]!)),
  (W2[21]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W2[j]!)),
  (W2[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W2[j]!)),
  (W2[23]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W2[j]!))]
def out2 := W2[23]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks2 : (cuts2.all (fun q=>valid B2 W2 out2 q.1 q.2)=true) ∧ (cuts2.map Prod.fst).toFinset.card=14 := by decide +kernel
theorem floor2 (t : List Nat) (h : Tape B2 W2 t) (o : out2∈B2 ∨ out2∈t) : 14≤t.length := by
  have bound:=lower checks2.1 h o
  rw [checks2.2] at bound
  exact bound

def W3 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa,0xcccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888,0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000,0xffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffffaaaa0000ffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaaaa0000,0xfffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0,0xfffffffffffff0f0fffffffffffff0f000000000000000000000000000000000fffffffffffff0f0fffffffffffff0f000000000000000000000000000000000,0xffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffffaaaa0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000,0xfffffffffffffffffffffffffffff0f0ffffffffffffffffffffffffaaaa0000fffffffffffff0f0fffffffffffff0f0ffff0000ffff0000aaaa0000aaaa0000,0xfffffffffffffffffffffffffffff8f8ffffffffffffffffffffffffaaaa8888fffffffffffff8f8fffffffffffff8f8ffffccccffff8888eeeeccccaaaa8888]
def B3 := W3.take 10
def cuts3 : List (Nat × List Nat) := [
  (W3[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W3[j]!)),
  (W3[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 19, 20] : List Nat).map (fun j=>W3[j]!)),
  (W3[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 19, 20] : List Nat).map (fun j=>W3[j]!)),
  (W3[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W3[j]!)),
  (W3[14]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15] : List Nat).map (fun j=>W3[j]!)),
  (W3[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20] : List Nat).map (fun j=>W3[j]!)),
  (W3[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20] : List Nat).map (fun j=>W3[j]!)),
  (W3[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] : List Nat).map (fun j=>W3[j]!)),
  (W3[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] : List Nat).map (fun j=>W3[j]!)),
  (W3[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] : List Nat).map (fun j=>W3[j]!)),
  (W3[21]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W3[j]!)),
  (W3[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W3[j]!)),
  (W3[23]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W3[j]!))]
def out3 := W3[23]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks3 : (cuts3.all (fun q=>valid B3 W3 out3 q.1 q.2)=true) ∧ (cuts3.map Prod.fst).toFinset.card=13 := by decide +kernel
theorem floor3 (t : List Nat) (h : Tape B3 W3 t) (o : out3∈B3 ∨ out3∈t) : 13≤t.length := by
  have bound:=lower checks3.1 h o
  rw [checks3.2] at bound
  exact bound

def W4 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa,0xcccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000,0xffffffffffffffffffffffff00000000ffffffffffffffffffffffff00000000ffffffffffffffffaaaaaaaa00000000ffffffffffffffffaaaaaaaa00000000,0xffccffccff88ff88ffccffccff88ff88ffccffccff88ff88ffccffccff88ff88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88,0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0,0xfffffffff0f0f0f0fffffffff0f0f0f000000000000000000000000000000000fffffffff0f0f0f0fffffffff0f0f0f000000000000000000000000000000000,0xffffffffffffffffffffffff00000000ffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000,0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffff00000000fffffffff0f0f0f0fffffffff0f0f0f000000000000000000000000000000000,0xfffffffffffffffffffffffffff8fff8ffffffffffffffffffffffffff88ff88fffffffffaf8faf8fffffffffaf8faf8feccfeccfa88fa88feccfeccfa88fa88]
def B4 := W4.take 10
def cuts4 : List (Nat × List Nat) := [
  (W4[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 18, 19] : List Nat).map (fun j=>W4[j]!)),
  (W4[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W4[j]!)),
  (W4[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W4[j]!)),
  (W4[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W4[j]!)),
  (W4[14]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W4[j]!)),
  (W4[15]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19] : List Nat).map (fun j=>W4[j]!)),
  (W4[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] : List Nat).map (fun j=>W4[j]!)),
  (W4[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W4[j]!)),
  (W4[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20] : List Nat).map (fun j=>W4[j]!)),
  (W4[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] : List Nat).map (fun j=>W4[j]!)),
  (W4[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] : List Nat).map (fun j=>W4[j]!)),
  (W4[21]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W4[j]!)),
  (W4[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W4[j]!))]
def out4 := W4[22]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks4 : (cuts4.all (fun q=>valid B4 W4 out4 q.1 q.2)=true) ∧ (cuts4.map Prod.fst).toFinset.card=13 := by decide +kernel
theorem floor4 (t : List Nat) (h : Tape B4 W4 t) (o : out4∈B4 ∨ out4∈t) : 13≤t.length := by
  have bound:=lower checks4.1 h o
  rw [checks4.2] at bound
  exact bound

def W5 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x88888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888888,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa,0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00,0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa0000aaaa0000,0xff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88ff88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88fa88,0xfffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0,0xfffff0f0fffff0f0fffff0f0fffff0f000000000000000000000000000000000fffff0f0fffff0f0fffff0f0fffff0f000000000000000000000000000000000,0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffaaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000,0xfffffffffffffffffffff0f0fffff0f0ffffffffffffffffaaaa0000aaaa0000fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000aaaa0000aaaa0000,0xfffffffffffffffffffffff8fffffff8ffffffffffffffffffaaff88ffaaff88fffffaf8fffffaf8fffffaf8fffffaf8fffffa88fffffa88faaafa88faaafa88]
def B5 := W5.take 10
def cuts5 : List (Nat × List Nat) := [
  (W5[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19] : List Nat).map (fun j=>W5[j]!)),
  (W5[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W5[j]!)),
  (W5[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W5[j]!)),
  (W5[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W5[j]!)),
  (W5[14]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 19] : List Nat).map (fun j=>W5[j]!)),
  (W5[15]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W5[j]!)),
  (W5[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19] : List Nat).map (fun j=>W5[j]!)),
  (W5[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21] : List Nat).map (fun j=>W5[j]!)),
  (W5[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20] : List Nat).map (fun j=>W5[j]!)),
  (W5[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20] : List Nat).map (fun j=>W5[j]!)),
  (W5[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] : List Nat).map (fun j=>W5[j]!)),
  (W5[21]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W5[j]!)),
  (W5[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W5[j]!))]
def out5 := W5[22]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks5 : (cuts5.all (fun q=>valid B5 W5 out5 q.1 q.2)=true) ∧ (cuts5.map Prod.fst).toFinset.card=13 := by decide +kernel
theorem floor5 (t : List Nat) (h : Tape B5 W5 t) (o : out5∈B5 ∨ out5∈t) : 13≤t.length := by
  have bound:=lower checks5.1 h o
  rw [checks5.2] at bound
  exact bound

def W6 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa,0xcccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888,0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000,0xffccffccff88ff88ffccffccff88ff88ffccffccff88ff88ffccffccff88ff88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88,0xfffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0,0xfffffffffffff0f0fffffffffffff0f000000000000000000000000000000000fffffffffffff0f0fffffffffffff0f000000000000000000000000000000000,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000,0xfffffffffffff0f0fffffffffffff0f0ffffffffaaaa0000ffffffffaaaa0000fffffffffffff0f0fffffffffffff0f0aaaa0000aaaa0000aaaa0000aaaa0000,0xfffffffffffffff8fffffffffffffff8ffffffffffaaff88ffffffffffaaff88fffffffffffffaf8fffffffffffffaf8feeefeccfaaafa88feeefeccfaaafa88]
def B6 := W6.take 10
def cuts6 : List (Nat × List Nat) := [
  (W6[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W6[j]!)),
  (W6[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 20, 21] : List Nat).map (fun j=>W6[j]!)),
  (W6[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21] : List Nat).map (fun j=>W6[j]!)),
  (W6[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23] : List Nat).map (fun j=>W6[j]!)),
  (W6[14]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19] : List Nat).map (fun j=>W6[j]!)),
  (W6[15]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20, 21, 22, 23] : List Nat).map (fun j=>W6[j]!)),
  (W6[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21] : List Nat).map (fun j=>W6[j]!)),
  (W6[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23] : List Nat).map (fun j=>W6[j]!)),
  (W6[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21] : List Nat).map (fun j=>W6[j]!)),
  (W6[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23] : List Nat).map (fun j=>W6[j]!)),
  (W6[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22] : List Nat).map (fun j=>W6[j]!)),
  (W6[21]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22] : List Nat).map (fun j=>W6[j]!)),
  (W6[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W6[j]!)),
  (W6[23]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W6[j]!)),
  (W6[24]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] : List Nat).map (fun j=>W6[j]!))]
def out6 := W6[24]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks6 : (cuts6.all (fun q=>valid B6 W6 out6 q.1 q.2)=true) ∧ (cuts6.map Prod.fst).toFinset.card=15 := by decide +kernel
theorem floor6 (t : List Nat) (h : Tape B6 W6 t) (o : out6∈B6 ∨ out6∈t) : 15≤t.length := by
  have bound:=lower checks6.1 h o
  rw [checks6.2] at bound
  exact bound

def W7 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa,0xcccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888,0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000,0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000,0xffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffffaaaa0000ffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaaaa0000,0xffccffccff88ff88ffccffccff88ff88ffccffccff88ff88ffccffccff88ff88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88,0xfffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0,0xffffffffffffffffffffffffaaaa0000ffffffffffffffffffffffffaaaa0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000,0xffffffffffffffffffffffffffaaff88ffffffffffffffffffffffffffaaff88fffffeccfffffa88feeefeccfaaafa88fffffeccfffffa88feeefeccfaaafa88]
def B7 := W7.take 10
def cuts7 : List (Nat × List Nat) := [
  (W7[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W7[j]!)),
  (W7[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 21] : List Nat).map (fun j=>W7[j]!)),
  (W7[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 17, 21] : List Nat).map (fun j=>W7[j]!)),
  (W7[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22] : List Nat).map (fun j=>W7[j]!)),
  (W7[14]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20] : List Nat).map (fun j=>W7[j]!)),
  (W7[15]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 19, 21, 22] : List Nat).map (fun j=>W7[j]!)),
  (W7[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21] : List Nat).map (fun j=>W7[j]!)),
  (W7[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22] : List Nat).map (fun j=>W7[j]!)),
  (W7[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21] : List Nat).map (fun j=>W7[j]!)),
  (W7[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21] : List Nat).map (fun j=>W7[j]!)),
  (W7[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22] : List Nat).map (fun j=>W7[j]!)),
  (W7[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W7[j]!)),
  (W7[23]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W7[j]!))]
def out7 := W7[23]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks7 : (cuts7.all (fun q=>valid B7 W7 out7 q.1 q.2)=true) ∧ (cuts7.map Prod.fst).toFinset.card=13 := by decide +kernel
theorem floor7 (t : List Nat) (h : Tape B7 W7 t) (o : out7∈B7 ∨ out7∈t) : 13≤t.length := by
  have bound:=lower checks7.1 h o
  rw [checks7.2] at bound
  exact bound

def W8 : List Nat := [0x0,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000,0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa,0xcccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888cccccccc88888888,0xffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000,0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa,0xffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaa0000,0xfa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00fa00,0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaa0000,0xffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaaaa0000ffffffffffffffffaaaaaaaaaaaa0000,0xfeccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88feccfeccfa88fa88,0xfffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0,0xfffffffffffff0f0fffffffffffff0f000000000000000000000000000000000fffffffffffff0f0fffffffffffff0f000000000000000000000000000000000,0xffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000aaaa0000aaaa0000,0xfffffffffffff0f0fffffffffffff0f0ffff0000ffff0000aaaa0000aaaa0000fffffffffffff0f0fffffffffffff0f0ffff0000ffff0000aaaa0000aaaa0000,0xfffffffffffffaf8fffffffffffffaf8fffffeccfffffa88feeefeccfaaafa88fffffffffffffaf8fffffffffffffaf8fffffeccfffffa88feeefeccfaaafa88]
def B8 := W8.take 10
def cuts8 : List (Nat × List Nat) := [
  (W8[10]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22] : List Nat).map (fun j=>W8[j]!)),
  (W8[11]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22] : List Nat).map (fun j=>W8[j]!)),
  (W8[12]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 18] : List Nat).map (fun j=>W8[j]!)),
  (W8[13]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22] : List Nat).map (fun j=>W8[j]!)),
  (W8[15]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22] : List Nat).map (fun j=>W8[j]!)),
  (W8[16]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20] : List Nat).map (fun j=>W8[j]!)),
  (W8[17]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20] : List Nat).map (fun j=>W8[j]!)),
  (W8[18]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22] : List Nat).map (fun j=>W8[j]!)),
  (W8[19]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21] : List Nat).map (fun j=>W8[j]!)),
  (W8[20]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21] : List Nat).map (fun j=>W8[j]!)),
  (W8[21]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List Nat).map (fun j=>W8[j]!)),
  (W8[22]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] : List Nat).map (fun j=>W8[j]!)),
  (W8[23]!,([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22] : List Nat).map (fun j=>W8[j]!))]
def out8 := W8[23]!
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks8 : (cuts8.all (fun q=>valid B8 W8 out8 q.1 q.2)=true) ∧ (cuts8.map Prod.fst).toFinset.card=13 := by decide +kernel
theorem floor8 (t : List Nat) (h : Tape B8 W8 t) (o : out8∈B8 ∨ out8∈t) : 13≤t.length := by
  have bound:=lower checks8.1 h o
  rw [checks8.2] at bound
  exact bound

end PEqualNP.Outside.L_meta_602_aux.BankCuts
