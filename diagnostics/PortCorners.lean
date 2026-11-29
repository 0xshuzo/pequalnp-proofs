import PEqualNP.Defs
namespace PortCuts9755
abbrev Row := Fin 1024
def board (x : Row) := let p (j : Nat) := x.val.testBit j
  (p 0 && p 4) || (p 0 && p 5) || (p 1 && p 2) || (p 1 && p 6) || (p 2 && p 3) || (p 2 && p 7) || (p 3 && p 4) || (p 3 && p 8) || (p 4 && p 9) || (p 5 && p 7) || (p 5 && p 8) || (p 6 && p 8) || (p 6 && p 9) || (p 7 && p 9)
def sites : Array (Nat × Nat) := #[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(0,19),(0,20),(0,21),(0,22),(0,23),(0,24),(0,25),(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(1,19),(1,20),(1,21),(1,22),(1,23),(1,24),(1,25),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(2,14),(2,15),(2,16),(2,17),(2,18),(2,19),(2,20),(2,21),(2,22),(2,23),(2,24),(2,25),(3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(3,14),(3,15),(3,16),(3,17),(3,18),(3,19),(3,20),(3,21),(3,22),(3,23),(3,24),(3,25),(4,4),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),(4,14),(4,15),(4,16),(4,17),(4,18),(4,19),(4,20),(4,21),(4,22),(4,23),(4,24),(4,25),(5,5),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(5,13),(5,14),(5,15),(5,16),(5,17),(5,18),(5,19),(5,20),(5,21),(5,22),(5,23),(5,24),(5,25),(6,6),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(6,13),(6,14),(6,15),(6,16),(6,17),(6,18),(6,19),(6,20),(6,21),(6,22),(6,23),(6,24),(6,25),(7,7),(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(7,14),(7,15),(7,16),(7,17),(7,18),(7,19),(7,20),(7,21),(7,22),(7,23),(7,24),(7,25),(8,8),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(8,15),(8,16),(8,17),(8,18),(8,19),(8,20),(8,21),(8,22),(8,23),(8,24),(8,25),(9,9),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(9,19),(9,20),(9,21),(9,22),(9,23),(9,24),(9,25),(10,10),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(10,19),(10,20),(10,21),(10,22),(10,23),(10,24),(10,25),(11,11),(11,12),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(11,19),(11,20),(11,21),(11,22),(11,23),(11,24),(11,25),(12,12),(12,13),(12,14),(12,15),(12,16),(12,17),(12,18),(12,19),(12,20),(12,21),(12,22),(12,23),(12,24),(12,25),(13,13),(13,14),(13,15),(13,16),(13,17),(13,18),(13,19),(13,20),(13,21),(13,22),(13,23),(13,24),(13,25),(14,14),(14,15),(14,16),(14,17),(14,18),(14,19),(14,20),(14,21),(14,22),(14,23),(14,24),(14,25),(15,15),(15,16),(15,17),(15,18),(15,19),(15,20),(15,21),(15,22),(15,23),(15,24),(15,25),(16,16),(16,17),(16,18),(16,19),(16,20),(16,21),(16,22),(16,23),(16,24),(16,25),(17,17),(17,18),(17,19),(17,20),(17,21),(17,22),(17,23),(17,24),(17,25),(18,18),(18,19),(18,20),(18,21),(18,22),(18,23),(18,24),(18,25),(19,19),(19,20),(19,21),(19,22),(19,23),(19,24),(19,25),(20,20),(20,21),(20,22),(20,23),(20,24),(20,25),(21,21),(21,22),(21,23),(21,24),(21,25),(22,22),(22,23),(22,24),(22,25),(23,23),(23,24),(23,25),(24,24),(24,25),(25,25)]
def labels : Array (Array Nat) := #[#[2,3,7,5,4,1,0,6],#[2,1,3,0,6,7,4,5],#[2,1,7,0,6,3,4,5],#[2,1,3,4,6,7,0,5],#[3,2,4,0,1,8,5,6],#[3,2,8,5,1,4,0,6],#[2,3,7,0,8,1,4,5],#[3,2,4,0,7,8,1,5]]
def eval (root : Fin 8) (cut : Fin 351) (x : Row) (bits : Fin 4) : Bool :=
  let pp := sites[cut.val]!
  let pin (j : Nat) := x.val.testBit ((labels[root.val]!)[j]!)
  let atPort (j : Nat) (v : Bool) := if j=pp.1 then bits.val.testBit 0 else if j=pp.2 then bits.val.testBit 1 else v
  let v0 := atPort 0 (pin 0) || atPort 1 (pin 4)
  let v1 := atPort 2 (pin 1) || atPort 3 (pin 5)
  let v2 := atPort 4 (pin 0) || atPort 5 (pin 1)
  let v3 := atPort 6 v1 && atPort 7 v0
  let v4 := atPort 8 v3 || atPort 9 (pin 4)
  let v5 := atPort 10 (pin 5) || atPort 11 v4
  let v6 := atPort 12 v2 && atPort 13 v5
  let v7 := atPort 14 v6 || atPort 15 (pin 0)
  let v8 := atPort 16 (pin 3) || atPort 17 v3
  let v9 := atPort 18 v7 && atPort 19 (pin 2)
  let v10 := atPort 20 (pin 2) || atPort 21 v6
  let v11 := atPort 22 v10 && atPort 23 v8
  let v12 := atPort 24 v11 || atPort 25 v9
  v12
def rows0 : Array Nat := #[17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,138,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,138,42,17,17,33,33,17,17,17,17,17,17,33,17,17,17,17,17,17,17,42,66,66,17,138,42,17,33,33,17,17,17,17,17,17,33,17,17,17,17,17,17,17,42,66,66,17,138,42,17,17,33,17,17,17,17,17,17,17,17,17,33,33,17,33,17,17,17,33,138,42,17,33,17,17,17,17,17,17,17,17,17,33,33,17,33,17,17,17,33,1024,52,17,17,17,17,17,17,33,17,17,17,17,17,17,17,42,66,66,17,138,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,138,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,138,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,138,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,1024,52,17,17,17,17,17,17,17,17,17,17,17,17,17,138,42,17,17,17,17,33,33,17,33,17,17,17,33,1024,146,17,17,17,17,17,17,17,17,17,17,17,1024,146,17,17,17,17,17,42,17,17,17,17,1024,42,17,17,17,17,42,17,17,17,17,138,42,17,17,17,17,138,138,138,17,138,146,17,17,17,42,138,138,17,138,42,17,42,17,17,17,17,1024,42,17,17,17,17,17,1024,42,17,17,17,138,138,42,17,17,138,138,146,17,138,138,1024,17,138,1024,138,1024,42]
def rows1 : Array Nat := #[9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,1024,9,9,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,9,9,17,9,9,9,24,9,24,17,1024,9,9,9,9,9,9,17,9,9,9,24,9,24,17,138,9,9,9,9,9,17,9,9,9,24,9,24,17,1024,9,9,9,9,17,9,9,9,24,9,24,17,1024,9,9,9,17,9,9,9,69,9,160,17,1024,9,9,17,9,9,9,69,9,138,17,138,9,17,17,17,17,138,138,138,17,138,200,9,9,9,69,9,138,17,138,9,9,9,69,9,160,17,1024,9,9,24,9,24,17,1024,9,24,24,24,138,138,69,9,24,138,138,9,24,138,138,1024,17,138,1024,138,1024,9]
def rows2 : Array Nat := #[11,11,11,11,11,17,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,129,138,17,138,11,11,11,11,11,17,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,129,138,17,138,11,11,11,11,17,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,24,24,17,138,11,11,11,17,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,24,24,17,138,11,11,17,11,11,11,11,24,11,17,24,11,11,17,11,11,11,11,24,24,17,138,11,17,17,17,24,24,24,24,17,24,17,17,17,17,17,17,24,24,24,17,1024,69,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,24,24,17,138,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,129,138,17,138,11,11,11,17,11,24,17,11,11,17,11,11,11,11,24,24,17,138,11,11,17,11,24,17,11,11,17,11,11,11,11,24,24,17,138,11,17,17,24,17,17,17,17,17,17,17,24,24,24,17,1024,69,11,24,17,11,11,17,11,11,11,11,24,24,17,138,11,17,24,17,17,17,17,17,17,24,24,24,17,1024,129,17,17,17,17,17,17,17,24,24,24,17,1024,129,11,11,17,11,11,11,11,24,24,17,1024,11,11,17,11,11,11,11,24,24,17,138,11,17,17,17,17,138,138,138,17,138,200,11,11,11,11,129,138,17,138,11,11,11,11,24,24,17,1024,11,11,11,24,24,17,1024,11,11,24,24,138,138,11,24,24,138,138,129,24,138,138,1024,17,138,1024,138,1024,11]
def rows3 : Array Nat := #[17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,33,33,33,17,138,84,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,33,33,33,17,138,84,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,33,33,33,17,138,84,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,33,33,33,17,138,84,17,17,17,17,33,33,33,33,17,33,17,17,17,17,17,17,33,33,33,17,138,146,17,17,17,33,33,33,33,17,33,17,17,17,17,17,17,33,33,33,17,1024,84,17,17,17,17,17,17,17,17,17,17,17,17,17,17,33,33,33,17,138,84,17,17,17,17,17,17,17,17,17,17,17,17,17,33,33,33,17,138,84,17,17,17,17,33,17,17,17,17,17,17,17,33,33,33,17,138,84,17,17,17,33,17,17,17,17,17,17,17,33,33,33,17,138,146,17,17,33,17,17,17,17,17,17,17,33,33,33,17,1024,84,17,33,17,17,17,17,17,17,17,33,33,33,17,138,146,17,33,17,17,17,17,17,17,33,33,33,17,1024,200,17,17,17,17,17,17,17,33,33,33,17,1024,200,17,17,17,17,17,84,33,33,33,17,1024,84,17,17,17,17,84,33,33,33,17,138,84,17,17,17,17,138,138,138,17,138,200,17,17,17,84,138,138,17,138,84,17,84,33,33,33,17,1024,84,17,33,33,33,17,1024,84,33,33,33,138,138,84,33,33,138,138,200,33,138,138,1024,17,138,1024,138,1024,84]
def rows4 : Array Nat := #[11,11,11,11,33,11,11,11,11,33,11,33,33,33,11,11,33,11,11,11,11,66,66,33,276,11,11,11,11,33,11,11,11,11,33,11,33,33,33,11,11,33,11,11,11,11,66,66,33,276,11,11,11,33,11,11,11,11,33,11,33,33,33,11,11,33,11,11,11,11,132,132,33,276,11,11,33,11,11,11,11,33,11,33,33,33,11,11,33,11,11,11,11,132,132,33,276,11,33,33,33,33,66,66,66,66,33,66,33,33,33,33,33,33,66,66,66,33,276,261,11,11,11,11,66,11,66,33,66,11,11,33,11,11,11,11,66,66,33,1024,11,11,11,11,33,11,33,33,33,11,11,33,11,11,11,11,132,132,33,276,11,11,11,33,11,33,33,33,11,11,33,11,11,11,11,66,66,33,276,11,11,33,11,33,66,33,11,11,33,11,11,11,11,66,66,33,276,11,33,33,33,66,33,33,33,33,33,33,33,66,66,66,33,276,261,11,33,66,33,11,11,33,11,11,11,11,66,66,33,1024,11,33,66,33,33,33,33,33,33,33,66,66,66,33,276,261,33,66,33,33,33,33,33,33,66,66,66,33,1024,274,33,33,33,33,33,33,33,66,66,66,33,1024,274,11,11,33,11,11,11,11,66,66,33,1024,11,11,33,11,11,11,11,66,66,33,276,11,33,33,33,33,276,274,276,33,276,274,11,11,11,11,276,276,33,276,11,11,11,11,66,66,33,1024,11,11,11,66,66,33,1024,11,11,66,66,276,276,11,66,66,276,276,274,66,276,276,1024,33,276,1024,276,1024,11]
def rows5 : Array Nat := #[17,17,17,17,33,33,17,17,17,17,17,17,33,17,17,17,17,17,17,17,42,66,66,17,276,42,17,17,17,33,33,17,17,17,17,17,17,33,17,17,17,17,17,17,17,42,66,66,17,276,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,276,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,276,42,17,17,17,33,17,17,17,17,17,17,17,17,33,33,17,33,17,17,17,33,276,52,17,17,33,17,17,17,17,17,17,17,17,33,33,17,33,17,17,17,33,1024,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,276,42,17,17,17,17,17,33,17,17,17,17,17,17,17,42,66,66,17,276,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,276,42,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,276,52,17,17,17,17,17,17,17,17,17,17,17,17,17,17,1024,42,17,17,17,17,17,17,17,17,17,17,17,17,17,276,52,17,17,17,17,33,33,17,33,17,17,17,33,1024,274,17,17,17,17,17,17,17,17,17,17,17,1024,274,17,17,17,17,17,42,17,17,17,17,1024,42,17,17,17,17,42,17,17,17,17,276,42,17,17,17,17,276,274,276,17,276,274,17,17,17,42,276,276,17,276,42,17,42,17,17,17,17,1024,42,17,17,17,17,17,1024,42,17,17,17,276,276,42,17,17,276,276,274,17,276,276,1024,17,276,1024,276,1024,42]
def rows6 : Array Nat := #[11,11,11,11,11,17,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,129,138,17,138,11,11,11,11,11,17,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,129,138,17,138,11,11,11,11,17,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,24,24,17,138,11,11,11,17,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,24,24,17,138,11,11,17,11,11,11,11,24,11,17,24,11,11,17,11,11,11,11,24,24,17,138,11,17,17,17,24,24,24,24,17,24,17,17,17,17,17,17,24,24,24,17,1024,129,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,24,24,17,138,11,11,11,11,17,11,17,17,11,11,17,11,11,11,11,129,138,17,138,11,11,11,17,11,24,17,11,11,17,11,11,11,11,24,24,17,138,11,11,17,11,24,17,11,11,17,11,11,11,11,24,24,17,138,11,17,17,24,17,17,17,17,17,17,17,24,24,24,17,1024,129,11,24,17,11,11,17,11,11,11,11,24,24,17,138,11,17,24,17,17,17,17,17,17,24,24,24,17,1024,129,17,17,17,17,17,17,17,24,24,24,17,1024,129,11,11,17,11,11,11,11,24,24,17,1024,11,11,17,11,11,11,11,24,24,17,138,11,17,17,17,17,138,138,138,17,138,386,11,11,11,11,129,138,17,138,11,11,11,11,24,24,17,1024,11,11,11,24,24,17,1024,11,11,24,24,138,138,11,24,24,138,138,129,24,138,138,1024,17,138,1024,138,1024,11]
def rows7 : Array Nat := #[33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,66,66,66,33,276,137,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,33,66,66,66,33,276,137,6,6,6,6,6,33,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,276,137,6,6,6,6,33,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,276,137,6,6,6,33,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,276,261,6,6,33,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,1024,137,6,33,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,276,137,33,33,33,33,33,33,33,33,33,33,33,33,33,66,66,66,33,276,137,6,6,6,6,6,6,6,6,33,33,6,33,6,6,6,33,276,137,6,6,6,6,6,6,6,33,33,6,33,6,6,6,33,276,261,6,6,6,6,6,6,33,33,6,33,6,6,6,33,1024,137,6,6,6,6,6,33,33,6,33,6,6,6,33,276,261,6,6,6,6,6,6,6,6,6,6,6,6,1024,400,6,6,6,33,33,6,33,6,6,6,33,1024,400,6,6,6,6,6,137,6,6,6,6,1024,137,6,6,6,6,137,6,6,6,6,276,137,6,6,6,6,276,276,276,6,276,400,6,6,6,137,276,276,6,276,137,6,137,6,6,6,6,1024,137,6,6,6,6,6,1024,137,6,6,6,276,276,137,6,6,276,276,400,6,276,276,1024,6,276,1024,276,1024,137]
def rows (r : Fin 8) : Array Nat := match r.val with
  | 0 => rows0
  | 1 => rows1
  | 2 => rows2
  | 3 => rows3
  | 4 => rows4
  | 5 => rows5
  | 6 => rows6
  | _ => rows7
def test (r : Fin 8) (c : Fin 351) := (rows r)[c.val]!
def ok (r : Fin 8) (c : Fin 351) (t : Fin 4) : Bool :=
  let v := test r c
  (v==1024) || (eval r c (Fin.ofNat 1024 v) t != board (Fin.ofNat 1024 v))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p0 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (0+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p1 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (27+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p2 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (54+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p3 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (81+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p4 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (108+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p5 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (135+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p6 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (162+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p7 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (189+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p8 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (216+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p9 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (243+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p10 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (270+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p11 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (297+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r0p12 : ∀ j : Fin 27, ∀ t : Fin 4, ok 0 (Fin.ofNat 351 (324+j.val)) t = true := by decide +kernel
lemma verify0 (c : Fin 351) (t : Fin 4) : ok 0 c t = true := by
  let j : Fin 27 := ⟨c.val%27,Nat.mod_lt _ (by decide)⟩
  let d : Fin 13 := ⟨c.val/27,by omega⟩
  have blocks (p : Fin 13) : ok 0 (Fin.ofNat 351 (p.val*27+j.val)) t=true := by
    fin_cases p
    · exact r0p0 j t
    · exact r0p1 j t
    · exact r0p2 j t
    · exact r0p3 j t
    · exact r0p4 j t
    · exact r0p5 j t
    · exact r0p6 j t
    · exact r0p7 j t
    · exact r0p8 j t
    · exact r0p9 j t
    · exact r0p10 j t
    · exact r0p11 j t
    · exact r0p12 j t
  have ix : d.val*27+j.val=c.val := by dsimp [d,j]; omega
  have h := blocks d
  rw [ix] at h
  simpa using h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p0 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (0+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p1 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (27+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p2 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (54+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p3 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (81+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p4 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (108+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p5 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (135+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p6 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (162+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p7 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (189+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p8 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (216+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p9 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (243+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p10 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (270+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p11 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (297+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r1p12 : ∀ j : Fin 27, ∀ t : Fin 4, ok 1 (Fin.ofNat 351 (324+j.val)) t = true := by decide +kernel
lemma verify1 (c : Fin 351) (t : Fin 4) : ok 1 c t = true := by
  let j : Fin 27 := ⟨c.val%27,Nat.mod_lt _ (by decide)⟩
  let d : Fin 13 := ⟨c.val/27,by omega⟩
  have blocks (p : Fin 13) : ok 1 (Fin.ofNat 351 (p.val*27+j.val)) t=true := by
    fin_cases p
    · exact r1p0 j t
    · exact r1p1 j t
    · exact r1p2 j t
    · exact r1p3 j t
    · exact r1p4 j t
    · exact r1p5 j t
    · exact r1p6 j t
    · exact r1p7 j t
    · exact r1p8 j t
    · exact r1p9 j t
    · exact r1p10 j t
    · exact r1p11 j t
    · exact r1p12 j t
  have ix : d.val*27+j.val=c.val := by dsimp [d,j]; omega
  have h := blocks d
  rw [ix] at h
  simpa using h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p0 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (0+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p1 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (27+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p2 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (54+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p3 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (81+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p4 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (108+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p5 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (135+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p6 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (162+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p7 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (189+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p8 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (216+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p9 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (243+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p10 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (270+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p11 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (297+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r2p12 : ∀ j : Fin 27, ∀ t : Fin 4, ok 2 (Fin.ofNat 351 (324+j.val)) t = true := by decide +kernel
lemma verify2 (c : Fin 351) (t : Fin 4) : ok 2 c t = true := by
  let j : Fin 27 := ⟨c.val%27,Nat.mod_lt _ (by decide)⟩
  let d : Fin 13 := ⟨c.val/27,by omega⟩
  have blocks (p : Fin 13) : ok 2 (Fin.ofNat 351 (p.val*27+j.val)) t=true := by
    fin_cases p
    · exact r2p0 j t
    · exact r2p1 j t
    · exact r2p2 j t
    · exact r2p3 j t
    · exact r2p4 j t
    · exact r2p5 j t
    · exact r2p6 j t
    · exact r2p7 j t
    · exact r2p8 j t
    · exact r2p9 j t
    · exact r2p10 j t
    · exact r2p11 j t
    · exact r2p12 j t
  have ix : d.val*27+j.val=c.val := by dsimp [d,j]; omega
  have h := blocks d
  rw [ix] at h
  simpa using h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p0 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (0+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p1 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (27+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p2 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (54+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p3 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (81+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p4 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (108+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p5 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (135+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p6 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (162+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p7 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (189+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p8 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (216+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p9 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (243+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p10 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (270+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p11 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (297+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r3p12 : ∀ j : Fin 27, ∀ t : Fin 4, ok 3 (Fin.ofNat 351 (324+j.val)) t = true := by decide +kernel
lemma verify3 (c : Fin 351) (t : Fin 4) : ok 3 c t = true := by
  let j : Fin 27 := ⟨c.val%27,Nat.mod_lt _ (by decide)⟩
  let d : Fin 13 := ⟨c.val/27,by omega⟩
  have blocks (p : Fin 13) : ok 3 (Fin.ofNat 351 (p.val*27+j.val)) t=true := by
    fin_cases p
    · exact r3p0 j t
    · exact r3p1 j t
    · exact r3p2 j t
    · exact r3p3 j t
    · exact r3p4 j t
    · exact r3p5 j t
    · exact r3p6 j t
    · exact r3p7 j t
    · exact r3p8 j t
    · exact r3p9 j t
    · exact r3p10 j t
    · exact r3p11 j t
    · exact r3p12 j t
  have ix : d.val*27+j.val=c.val := by dsimp [d,j]; omega
  have h := blocks d
  rw [ix] at h
  simpa using h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p0 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (0+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p1 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (27+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p2 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (54+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p3 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (81+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p4 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (108+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p5 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (135+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p6 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (162+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p7 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (189+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p8 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (216+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p9 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (243+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p10 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (270+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p11 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (297+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r4p12 : ∀ j : Fin 27, ∀ t : Fin 4, ok 4 (Fin.ofNat 351 (324+j.val)) t = true := by decide +kernel
lemma verify4 (c : Fin 351) (t : Fin 4) : ok 4 c t = true := by
  let j : Fin 27 := ⟨c.val%27,Nat.mod_lt _ (by decide)⟩
  let d : Fin 13 := ⟨c.val/27,by omega⟩
  have blocks (p : Fin 13) : ok 4 (Fin.ofNat 351 (p.val*27+j.val)) t=true := by
    fin_cases p
    · exact r4p0 j t
    · exact r4p1 j t
    · exact r4p2 j t
    · exact r4p3 j t
    · exact r4p4 j t
    · exact r4p5 j t
    · exact r4p6 j t
    · exact r4p7 j t
    · exact r4p8 j t
    · exact r4p9 j t
    · exact r4p10 j t
    · exact r4p11 j t
    · exact r4p12 j t
  have ix : d.val*27+j.val=c.val := by dsimp [d,j]; omega
  have h := blocks d
  rw [ix] at h
  simpa using h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p0 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (0+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p1 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (27+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p2 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (54+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p3 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (81+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p4 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (108+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p5 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (135+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p6 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (162+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p7 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (189+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p8 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (216+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p9 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (243+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p10 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (270+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p11 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (297+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r5p12 : ∀ j : Fin 27, ∀ t : Fin 4, ok 5 (Fin.ofNat 351 (324+j.val)) t = true := by decide +kernel
lemma verify5 (c : Fin 351) (t : Fin 4) : ok 5 c t = true := by
  let j : Fin 27 := ⟨c.val%27,Nat.mod_lt _ (by decide)⟩
  let d : Fin 13 := ⟨c.val/27,by omega⟩
  have blocks (p : Fin 13) : ok 5 (Fin.ofNat 351 (p.val*27+j.val)) t=true := by
    fin_cases p
    · exact r5p0 j t
    · exact r5p1 j t
    · exact r5p2 j t
    · exact r5p3 j t
    · exact r5p4 j t
    · exact r5p5 j t
    · exact r5p6 j t
    · exact r5p7 j t
    · exact r5p8 j t
    · exact r5p9 j t
    · exact r5p10 j t
    · exact r5p11 j t
    · exact r5p12 j t
  have ix : d.val*27+j.val=c.val := by dsimp [d,j]; omega
  have h := blocks d
  rw [ix] at h
  simpa using h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p0 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (0+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p1 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (27+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p2 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (54+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p3 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (81+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p4 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (108+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p5 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (135+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p6 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (162+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p7 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (189+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p8 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (216+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p9 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (243+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p10 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (270+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p11 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (297+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r6p12 : ∀ j : Fin 27, ∀ t : Fin 4, ok 6 (Fin.ofNat 351 (324+j.val)) t = true := by decide +kernel
lemma verify6 (c : Fin 351) (t : Fin 4) : ok 6 c t = true := by
  let j : Fin 27 := ⟨c.val%27,Nat.mod_lt _ (by decide)⟩
  let d : Fin 13 := ⟨c.val/27,by omega⟩
  have blocks (p : Fin 13) : ok 6 (Fin.ofNat 351 (p.val*27+j.val)) t=true := by
    fin_cases p
    · exact r6p0 j t
    · exact r6p1 j t
    · exact r6p2 j t
    · exact r6p3 j t
    · exact r6p4 j t
    · exact r6p5 j t
    · exact r6p6 j t
    · exact r6p7 j t
    · exact r6p8 j t
    · exact r6p9 j t
    · exact r6p10 j t
    · exact r6p11 j t
    · exact r6p12 j t
  have ix : d.val*27+j.val=c.val := by dsimp [d,j]; omega
  have h := blocks d
  rw [ix] at h
  simpa using h
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p0 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (0+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p1 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (27+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p2 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (54+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p3 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (81+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p4 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (108+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p5 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (135+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p6 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (162+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p7 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (189+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p8 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (216+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p9 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (243+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p10 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (270+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p11 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (297+j.val)) t = true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 700000 in
lemma r7p12 : ∀ j : Fin 27, ∀ t : Fin 4, ok 7 (Fin.ofNat 351 (324+j.val)) t = true := by decide +kernel
lemma verify7 (c : Fin 351) (t : Fin 4) : ok 7 c t = true := by
  let j : Fin 27 := ⟨c.val%27,Nat.mod_lt _ (by decide)⟩
  let d : Fin 13 := ⟨c.val/27,by omega⟩
  have blocks (p : Fin 13) : ok 7 (Fin.ofNat 351 (p.val*27+j.val)) t=true := by
    fin_cases p
    · exact r7p0 j t
    · exact r7p1 j t
    · exact r7p2 j t
    · exact r7p3 j t
    · exact r7p4 j t
    · exact r7p5 j t
    · exact r7p6 j t
    · exact r7p7 j t
    · exact r7p8 j t
    · exact r7p9 j t
    · exact r7p10 j t
    · exact r7p11 j t
    · exact r7p12 j t
  have ix : d.val*27+j.val=c.val := by dsimp [d,j]; omega
  have h := blocks d
  rw [ix] at h
  simpa using h
theorem necessary (r : Fin 8) (c : Fin 351) (replacement : Row → Fin 4)
    (good : ∀ x, eval r c x (replacement x) = board x) : test r c = 1024 := by
  let x := Fin.ofNat 1024 (test r c)
  have h : ok r c (replacement x)=true := by
    fin_cases r
    · exact verify0 c _
    · exact verify1 c _
    · exact verify2 c _
    · exact verify3 c _
    · exact verify4 c _
    · exact verify5 c _
    · exact verify6 c _
    · exact verify7 c _
  simpa [ok,x,good] using h

theorem survivors : (rows0.toList.count 1024 = 10) ∧ (rows1.toList.count 1024 = 10) ∧ (rows2.toList.count 1024 = 10) ∧ (rows3.toList.count 1024 = 10) ∧ (rows4.toList.count 1024 = 10) ∧ (rows5.toList.count 1024 = 10) ∧ (rows6.toList.count 1024 = 10) ∧ (rows7.toList.count 1024 = 10) := by decide +kernel
end PortCuts9755
