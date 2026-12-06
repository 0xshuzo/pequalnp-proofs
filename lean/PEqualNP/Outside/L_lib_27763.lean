import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27763_aux

def Cl0 : List (List ℕ) := [[0,2,4],[6,8,10],[2,8,12],[0,14,16],[4,12,18],[2,20,22],[2,24,26],[4,28,30],[10,22,32],[10,26,18],[6,14,34],[6,36,38],[10,40,30],[42,30,34],[42,14,38],[42,36,24],[18,44,34],[18,30,38],[18,14,24],[16,24,10],[44,30,24],[22,12,30],[38,20,12],[38,34,10],[22,40,6],[30,32,8],[26,40,36],[12,28,32],[34,24,22]]

def minCerts : List (List Bool) := [[true, true, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true],
  [true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true],
  [true, true, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true],
  [true, false, false, false, true, false, false, true, true, true, true, true, false, true, true, true, false, true, true, false, false, false, false],
  [false, true, true, true, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true],
  [true, true, false, false, true, true, false, true, false, true, true, true, false, false, true, false, false, false, true, false, true, true, true],
  [false, true, true, true, false, false, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, true, true],
  [false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, false, false, true, false, false, true, true],
  [true, false, true, true, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false, true, false, true, true],
  [false, true, true, true, false, false, true, false, true, false, false, false, true, false, false, false, true, true, false, true, true, true, true],
  [false, true, true, true, false, false, false, true, true, false, true, false, false, true, false, true, true, true, true, false, false, false, true],
  [false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true],
  [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, true, false, false, true, false, true, true],
  [true, false, true, false, true, true, true, true, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true],
  [false, true, true, false, true, false, false, true, true, true, false, true, false, false, true, false, true, false, true, true, true, true, true],
  [false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false, false, true, false, false, true],
  [false, true, true, false, true, false, false, false, true, true, false, true, false, false, true, false, true, true, true, true, true, true, true],
  [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, false, true, true],
  [true, false, true, false, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true],
  [false, true, true, true, false, true, true, false, true, false, false, false, true, false, false, false, true, false, false, true, true, true, true],
  [true, false, false, true, false, true, true, true, false, false, true, false, true, true, true, true, false, false, false, false, false, true, true],
  [true, true, false, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false],
  [true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, false, true, true, false, true, true, true, true],
  [true, false, false, true, true, false, false, false, true, true, true, true, false, true, true, true, false, false, true, false, false, true, true],
  [true, true, false, true, true, false, false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, true, true],
  [true, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, false, false, false, true, true, true, true],
  [false, true, true, false, true, false, false, true, true, false, false, true, false, true, true, false, false, true, true, true, true, false, true],
  [true, true, false, true, false, false, true, false, true, true, false, false, true, false, true, false, true, false, false, true, true, true, true],
  [true, false, true, false, true, false, false, false, true, false, true, true, true, true, true, false, true, true, false, true, true, true, true]]

def splitCerts : List (List (List Bool)) := [[[true, true, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, false], [false, true, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true]],
  [[true, true, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, false], [true, true, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true, false], [true, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, true, true, true], [false, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, true, true, true], [false, true, true, true, false, false, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, true, true, false], [true, false, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true], [true, false, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true, true]],
  [[true, true, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, false], [false, true, true, true, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, false], [true, true, false, true, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, true], [false, true, false, true, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, true], [true, true, false, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true]],
  [[true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, false], [false, true, true, false, true, false, false, false, true, true, false, true, false, false, true, false, true, false, true, true, true, true, true, true], [false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false], [true, true, false, true, true, true, false, false, false, true, false, true, false, false, true, false, false, false, true, true, false, true, true, false], [true, true, false, false, true, false, false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, true], [true, true, false, true, true, false, false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, false], [true, true, false, false, true, true, false, false, false, true, false, true, false, false, true, false, false, false, true, true, false, true, true, true], [false, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, true]],
  [[true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, false], [true, true, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true, false], [true, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, false, false, false, true, true, true, true, true], [true, true, false, false, false, true, true, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true, true], [true, false, false, true, false, true, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, true]],
  [[true, false, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, false], [true, false, true, true, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false, true, false, true, true, false], [false, true, true, true, false, false, true, false, true, false, false, false, true, false, false, false, true, true, false, true, true, true, true, true], [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, true, false, false, true, false, true, true, true], [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, false, true, true, true], [false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, false, true, true, true, false, false, true, true], [true, false, false, false, true, false, false, true, false, true, true, true, false, true, true, true, false, true, true, false, false, false, false, true], [false, false, true, false, true, true, false, true, true, true, true, true, false, true, true, false, false, false, true, false, false, true, true, false], [true, false, false, true, true, false, false, false, true, true, true, true, false, true, true, true, false, false, true, false, false, true, true, true], [true, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, true, false, true, true, false], [false, true, true, true, false, false, true, false, true, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true], [false, false, true, false, true, false, false, true, true, true, true, true, false, true, true, false, false, false, true, false, false, true, true, true], [false, false, true, false, true, true, true, true, true, false, false, true, false, true, false, false, false, true, true, true, false, false, true, false], [true, false, true, true, false, false, true, false, false, false, false, true, true, true, false, false, true, false, false, true, false, true, true, true], [true, false, false, true, true, false, true, false, false, true, true, false, true, false, true, false, false, false, false, false, true, true, true, true]],
  [[true, true, false, false, true, true, true, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true, false], [false, true, true, true, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, false], [true, true, false, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true], [true, true, false, false, true, true, false, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true, true], [true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, false, true, true, false, true, true, true, true, false], [false, true, true, true, false, false, false, false, true, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true], [true, false, true, false, true, true, true, true, false, false, true, true, false, true, false, true, false, false, true, false, false, true, true, false], [true, false, true, false, true, true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, false, true, true, true], [true, false, true, true, true, false, false, false, true, false, true, false, true, true, false, false, true, true, false, true, true, true, true, true], [false, true, true, true, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, true]],
  [[false, true, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true], [false, true, true, false, true, false, false, false, true, true, false, true, false, false, true, false, true, false, true, true, true, true, true, true], [false, true, true, true, false, true, true, true, false, false, false, false, true, false, false, false, true, false, false, true, true, true, true, false], [false, true, true, false, true, false, false, true, true, true, false, true, false, false, true, false, true, false, true, true, true, true, true, false], [true, false, true, false, true, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false], [true, false, true, false, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, true]],
  [[true, false, false, false, true, false, false, true, true, true, true, true, false, true, true, true, false, true, true, false, false, false, false, false], [true, false, false, false, true, false, false, true, false, true, true, true, false, true, true, true, false, true, true, false, false, false, false, true]],
  [[false, true, true, true, false, false, true, false, true, true, false, false, true, false, false, false, true, false, false, true, true, true, true, false], [false, true, true, true, false, false, true, false, true, false, false, false, true, false, false, false, true, true, false, true, true, true, true, true], [true, false, true, true, false, true, true, false, false, true, true, false, true, true, false, false, true, false, false, false, true, true, true, false], [false, false, true, false, true, false, false, false, true, true, false, true, false, true, false, false, true, true, false, true, true, true, true, false], [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, false, true, true, false], [false, true, true, true, false, false, false, false, true, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false], [true, false, true, false, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, true], [false, true, true, true, false, false, false, false, true, false, false, true, false, true, false, true, true, false, false, true, false, true, true, true], [true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, true, false, false, false, true, true, true, true], [false, true, true, true, false, false, true, false, true, false, false, false, true, false, false, false, true, false, false, true, true, true, true, true]],
  [[true, true, false, false, true, true, false, true, false, true, true, true, false, false, true, false, false, false, true, false, true, true, true, false], [true, true, false, false, true, true, false, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true, true]],
  [[true, false, true, true, true, false, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, true, true, true], [true, false, true, true, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false, true, false, true, true, false], [true, true, false, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true], [true, true, false, true, true, false, false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, false], [true, false, true, false, true, false, false, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, true, true], [false, true, false, true, false, true, true, true, true, false, true, false, false, true, true, true, false, false, true, false, false, true, true, true], [true, false, true, false, true, false, false, false, true, false, true, true, true, true, true, false, true, true, false, true, true, true, true, false], [true, true, false, true, true, false, false, false, true, true, true, false, true, false, true, false, true, false, false, true, true, true, true, true], [true, true, false, true, true, false, false, false, true, true, false, false, true, false, true, false, true, false, false, true, true, true, true, true], [false, true, true, false, true, true, false, true, true, true, true, false, false, false, true, false, true, false, true, false, true, true, true, true], [true, false, true, true, false, true, true, false, false, false, false, false, true, true, false, false, true, false, false, true, false, true, true, true]],
  [[false, true, true, true, false, false, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, true, true, false], [false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, false, true, true, false, true, true], [true, false, true, false, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, true], [true, false, false, false, true, false, false, true, false, true, true, true, false, true, true, true, false, true, true, false, false, false, false, true], [true, false, false, false, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, false, true], [false, true, false, true, false, true, true, true, true, true, false, false, false, false, false, true, true, false, true, false, false, true, true, true], [false, true, false, true, false, true, true, true, true, false, false, false, false, true, true, true, false, false, false, false, false, true, true, true], [true, false, true, false, true, false, true, true, false, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false], [true, false, true, false, true, false, false, false, false, true, true, true, true, true, true, false, false, true, false, true, true, true, false, false], [true, true, false, true, false, true, true, true, false, true, false, false, false, false, false, true, true, false, true, false, false, true, true, true], [false, true, false, true, false, true, true, true, false, false, false, false, false, true, true, true, false, false, false, false, false, true, true, true], [false, false, true, false, true, false, true, true, true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false], [true, false, false, false, true, false, true, false, true, true, false, true, true, true, true, false, false, true, false, true, true, true, false, false], [true, false, true, false, true, false, false, false, false, false, true, true, true, true, true, false, false, true, false, true, true, true, true, false], [false, true, true, true, false, false, true, false, true, false, false, false, false, true, false, false, true, true, false, true, true, true, true, true], [true, false, false, false, true, false, false, true, false, true, true, true, true, true, true, true, false, true, true, false, false, false, false, false], [true, false, true, false, true, false, false, false, true, false, true, true, true, true, true, false, false, true, false, true, true, true, true, false]],
  [[false, true, true, true, false, false, true, false, true, false, false, false, true, true, false, false, true, true, false, true, true, true, true, false], [false, true, true, true, false, false, true, false, true, false, false, false, true, false, false, false, true, true, false, true, true, true, true, true], [true, true, false, true, false, true, false, false, false, true, true, false, true, true, true, true, false, false, false, false, false, true, false, false], [true, true, false, true, false, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, true, false, true]],
  [[true, false, true, false, true, true, false, true, false, false, true, true, false, true, true, true, false, false, true, false, false, true, true, false], [true, false, true, false, true, true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, false, true, true, true]],
  [[false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, false, false, true, false, false, true, true, false], [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, true, false, false, true, false, true, true, true], [true, false, true, false, true, true, true, true, false, false, false, true, true, true, false, false, false, false, false, true, false, false, true, true], [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, false, true, true, false], [true, false, true, true, true, false, true, false, true, false, true, false, true, true, false, false, true, true, false, false, true, true, true, true], [false, true, true, false, true, false, false, true, true, true, false, true, false, false, true, false, false, true, true, true, true, false, false, true], [false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, false, true, true, true], [false, true, true, true, false, false, false, false, true, true, true, false, true, false, true, true, true, false, false, true, true, true, true, false], [true, true, false, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true], [true, true, false, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, false, true], [false, true, false, false, false, true, true, true, true, true, false, true, false, false, true, true, false, false, true, false, true, true, true, false], [true, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, false, false, false, true, true, true, true, true], [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, false, true, true, true], [true, true, false, true, true, false, false, false, true, true, true, false, true, false, true, true, true, true, false, true, true, false, false, false], [false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, false, true, false], [false, true, true, false, true, false, false, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, false, false]],
  [[true, false, true, true, false, true, true, false, false, false, false, true, true, true, false, false, true, false, false, true, false, true, true, false], [true, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, false, false, false, true, true, true, true, true], [true, false, true, false, true, true, false, true, false, false, true, true, false, true, false, true, false, false, true, false, false, true, true, true], [true, false, true, true, false, true, true, false, false, false, false, true, true, true, false, false, false, false, false, true, false, true, true, true]],
  [[false, true, true, true, false, false, false, true, true, false, true, false, false, true, false, true, true, true, true, false, false, false, true, false], [false, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, true, false, true, true, true, false, true, true], [false, true, true, true, false, true, false, true, false, false, true, false, true, false, false, true, true, false, true, false, false, false, false, true], [true, false, false, true, true, false, false, false, true, true, true, true, false, true, true, true, false, false, true, false, false, true, true, true], [false, false, true, false, true, false, false, true, true, false, false, true, true, true, true, false, false, false, false, true, true, false, true, true], [false, true, true, true, false, true, true, true, false, false, false, false, true, false, false, false, true, true, false, true, true, false, true, false], [false, true, false, true, false, true, true, true, true, true, false, false, false, false, false, true, true, false, true, false, false, true, true, true], [false, false, true, false, true, false, false, true, true, false, true, true, true, true, false, false, true, true, false, true, true, false, true, false], [false, true, false, true, false, false, false, true, true, true, true, false, false, false, true, true, true, false, true, false, false, false, true, true], [false, true, true, true, false, true, false, true, false, false, true, false, true, false, false, true, true, true, true, false, false, false, false, false]],
  [[false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false], [false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false, false, true, false, false, true, true], [true, true, false, true, false, true, true, false, false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, false], [true, true, false, true, false, true, true, false, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false, true]],
  [[false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false, true, true, false, false, true, false], [false, false, true, false, true, false, false, true, true, true, false, true, false, true, false, false, true, false, false, true, true, true, true, false], [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, true, false, false, false, true, false, true, true, false], [true, true, false, false, true, true, false, true, false, true, false, true, false, false, true, false, false, false, true, false, true, true, true, true], [true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, true, false, true, true, false, false, false, false, true], [true, false, true, true, false, true, true, false, false, false, true, false, true, false, false, false, true, false, false, true, true, true, true, false], [false, true, true, false, true, true, false, true, false, false, false, true, false, false, true, false, false, true, true, false, false, false, true, true], [true, false, false, true, true, false, false, false, true, true, true, true, false, true, true, true, false, false, true, false, false, true, true, true], [false, true, true, false, true, true, false, true, false, false, false, true, false, false, true, false, false, true, true, true, false, false, true, false], [true, false, true, true, false, true, true, false, false, false, true, false, true, false, false, false, true, false, false, false, true, true, true, true], [false, true, true, true, false, false, false, true, true, false, false, true, false, true, false, true, true, false, true, false, false, false, true, true]],
  [[true, true, false, true, true, false, false, false, true, true, false, true, false, true, true, false, true, false, false, true, false, true, true, true], [true, true, false, true, true, false, false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, true, true, false], [true, true, false, true, false, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, true, true, false, false], [true, true, false, true, false, true, false, false, false, true, true, false, true, false, true, true, false, false, false, false, false, true, false, true]],
  [[false, true, false, false, true, true, false, true, true, true, false, true, false, false, true, false, false, false, true, true, false, false, true, true], [false, true, true, false, true, true, false, true, true, true, false, true, false, false, true, false, false, false, true, true, false, true, true, false], [false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, false, true, true, true, true, false], [false, false, true, false, true, false, true, true, true, false, false, true, false, true, false, false, true, true, false, true, true, false, true, true]],
  [[true, false, false, false, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, true, false], [true, false, false, false, true, false, true, false, true, true, false, true, false, true, true, false, false, true, false, true, true, true, false, true]]]

def val (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != (l % 2 == 1)

def naeC (A : ℕ → Bool) (cl : List ℕ) : Prop :=
  ∃ p : ℕ, p < cl.length ∧ ∃ q : ℕ, q < cl.length ∧ val A (cl.getD p 0) ≠ val A (cl.getD q 0)

def naeB (A : ℕ → Bool) (cl : List ℕ) : Bool :=
  cl.any fun a => cl.any fun b => val A a != val A b

def tf (L : List Bool) : ℕ → Bool := fun v => L.getD v false

theorem naeB_spec (A : ℕ → Bool) (cl : List ℕ) (h : naeB A cl = true) : naeC A cl := by
  simp only [naeB, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨a, ha, b, hb, hab⟩ := h
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
  refine ⟨p, hp, q, hq, ?_⟩
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
  exact hab

theorem nae_map (B T : ℕ → Bool) (g : ℕ → ℕ) (cl : List ℕ)
    (hv : ∀ l ∈ cl, val B l = val T (g l)) (h : naeC T (cl.map g)) : naeC B cl := by
  obtain ⟨p, hp, q, hq, h⟩ := h
  rw [List.length_map] at hp hq
  refine ⟨p, hp, q, hq, ?_⟩
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getD_eq_getElem _ _ (by simpa using hq),
    List.getElem_map, List.getElem_map] at h
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq,
    hv _ (List.getElem_mem hp), hv _ (List.getElem_mem hq)]
  exact h

def cw (x : ℕ) : List ℕ := (List.range 29).filter fun d => (Cl0.getD d []).any fun l => l / 2 == x

def rep (x : ℕ) (cl : List ℕ) : List ℕ := cl.map fun l => if l / 2 = x then 46 + l % 2 else l

def chkMin : Bool := (List.range 29).all fun d => minCerts.any fun A =>
  (List.range 29).all fun d' => d' == d || naeB (tf A) (Cl0.getD d' [])

def chkDist : Bool := (List.range 29).all fun d => (List.range 29).all fun d' =>
  !(Cl0.getD d [] == Cl0.getD d' []) || d == d'

def chkSmall : Bool := (List.range 29).all fun d => (Cl0.getD d []).all fun l => l / 2 < 23

def chkVars : Bool := (List.range 29).all fun d => (List.range 3).all fun p => (List.range 3).all fun q =>
  !((Cl0.getD d []).getD p 0 / 2 == (Cl0.getD d []).getD q 0 / 2) || p == q

def chkLen : Bool := (List.range 29).all fun d => (Cl0.getD d []).length == 3

def chkSplit : Bool := (List.range 23).all fun x => (cw x).sublists.all fun D =>
  D.isEmpty || D == cw x || (splitCerts.getD x []).any fun T => (List.range 29).all fun d =>
    naeB (tf T) (if D.contains d then rep x (Cl0.getD d []) else Cl0.getD d [])

theorem chkMin_ok : chkMin = true := by decide
theorem chkDist_ok : chkDist = true := by decide
theorem chkSmall_ok : chkSmall = true := by decide
theorem chkVars_ok : chkVars = true := by decide
theorem chkLen_ok : chkLen = true := by decide
theorem chkSplit_ok : chkSplit = true := by decide

def img (f : ℕ → ℕ) (l : ℕ) : ℕ := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

theorem val_pull (T : ℕ → Bool) (h s : ℕ → ℕ) (l : ℕ) :
    val (fun v => T (h v) != (s v % 2 == 1)) l = val T (2 * h (l / 2) + (s (l / 2) % 2 + l % 2) % 2) := by
  have h1 : (2 * h (l / 2) + (s (l / 2) % 2 + l % 2) % 2) / 2 = h (l / 2) := by omega
  have h2 : (2 * h (l / 2) + (s (l / 2) % 2 + l % 2) % 2) % 2 = (s (l / 2) % 2 + l % 2) % 2 := by omega
  simp only [val, h1, h2]
  rcases Nat.mod_two_eq_zero_or_one (s (l / 2)) with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> simp [ha, hl]

theorem img_div (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by unfold img; omega
theorem img_mod (f : ℕ → ℕ) (l : ℕ) : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold img; omega

theorem min_P : ∀ d < 29, ∃ A : ℕ → Bool, ∀ d' < 29, d' ≠ d → naeC A (Cl0.getD d' []) := by
  intro d hd
  have := chkMin_ok
  simp only [chkMin, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  obtain ⟨A, -, hA⟩ := this d hd
  exact ⟨tf A, fun d' hd' hne => naeB_spec _ _ ((hA d' hd').resolve_left hne)⟩

theorem dist_P : ∀ d < 29, ∀ d' < 29, Cl0.getD d [] = Cl0.getD d' [] → d = d' := by
  intro d hd d' hd' h
  have := chkDist_ok
  simp only [chkDist, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq] at this
  exact (this d hd d' hd').resolve_left (fun h' => h' h)

theorem small_P : ∀ d < 29, ∀ l ∈ Cl0.getD d [], l / 2 < 23 := by
  intro d hd l hl
  have := chkSmall_ok
  simp only [chkSmall, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  exact this d hd l hl

theorem len_P : ∀ d < 29, (Cl0.getD d []).length = 3 := by
  intro d hd
  have := chkLen_ok
  simp only [chkLen, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this d hd

theorem vars_P : ∀ d < 29, ∀ p < 3, ∀ q < 3,
    (Cl0.getD d []).getD p 0 / 2 = (Cl0.getD d []).getD q 0 / 2 → p = q := by
  intro d hd p hp q hq h
  have := chkVars_ok
  simp only [chkVars, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq] at this
  exact (this d hd p hp q hq).resolve_left (fun h' => h' h)

theorem split_P : ∀ x < 23, ∀ D ∈ (cw x).sublists, D ≠ [] → D ≠ cw x →
    ∃ T : ℕ → Bool, ∀ d < 29, naeC T (if D.contains d then rep x (Cl0.getD d []) else Cl0.getD d []) := by
  intro x hx D hD h1 h2
  have := chkSplit_ok
  simp only [chkSplit, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true,
    List.isEmpty_iff, beq_iff_eq] at this
  rcases this x hx D hD with (h | h) | ⟨T, -, hT⟩
  · exact absurd h h1
  · exact absurd h h2
  · exact ⟨tf T, fun d hd => naeB_spec _ _ (hT d hd)⟩

theorem getD_mem' {l : List ℕ} {p : ℕ} (h : p < l.length) : l.getD p 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

theorem main (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (hsq2 : ∀ v < Cp.length, ∃ c < Cp.length, ∃ p < (Cp.getD c []).length, (Cp.getD c []).getD p 0 / 2 = v)
    (hbad : ¬ ∃ B : ℕ → Bool, ∀ c < Cp.length, naeC B (Cp.getD c []))
    (honto : ∀ c < Cp.length, ∃ d < 29, (Cp.getD c []).map (img f) = Cl0.getD d [])
    (hlen : Cp.length ≤ 29) : False := by

  have hit : ∀ d < 29, ∃ c < Cp.length, (Cp.getD c []).map (img f) = Cl0.getD d [] := by
    intro d hd
    by_contra hn
    push Not at hn
    obtain ⟨A, hA⟩ := min_P d hd
    apply hbad
    refine ⟨fun v => A (f v / 2) != (f v % 2 == 1), fun c hc => ?_⟩
    obtain ⟨d', hd', he⟩ := honto c hc
    have hne : d' ≠ d := by rintro rfl; exact hn c hc he
    have := hA d' hd' hne
    rw [← he] at this
    exact nae_map _ _ _ _ (fun l _ => val_pull A (fun v => f v / 2) f l) this
  choose! dsel hdlt hdsel using honto
  choose! cinv hclt hcinv using hit
  have hdc : ∀ d < 29, dsel (cinv d) = d := fun d hd =>
    (dist_P _ (hdlt _ (hclt d hd)) d hd ((hdsel _ (hclt d hd)).symm.trans (hcinv d hd)))

  let F : Fin Cp.length → Fin 29 := fun c => ⟨dsel c, hdlt c c.2⟩
  have hFs : Function.Surjective F := fun d => ⟨⟨cinv d, hclt d d.2⟩, Fin.ext (hdc d d.2)⟩
  have h29 : Cp.length = 29 := by
    have := Fintype.card_le_of_surjective F hFs
    simp at this; omega
  have hFi : Function.Injective F :=
    ((Fintype.bijective_iff_surjective_and_card F).2 ⟨hFs, by simp [h29]⟩).1
  have hcd : ∀ c < Cp.length, cinv (dsel c) = c := by
    intro c hc
    have := @hFi ⟨cinv (dsel c), hclt _ (hdlt c hc)⟩ ⟨c, hc⟩ (Fin.ext (hdc _ (hdlt c hc)))
    simpa using congrArg Fin.val this

  have occ : ∀ c < Cp.length, ∀ p < (Cp.getD c []).length,
      p < 3 ∧ (Cl0.getD (dsel c) []).getD p 0 = img f ((Cp.getD c []).getD p 0) := by
    intro c hc p hp
    have hl : ((Cp.getD c []).map (img f)).length = 3 := by rw [hdsel c hc]; exact len_P _ (hdlt c hc)
    rw [List.length_map] at hl
    refine ⟨hl ▸ hp, ?_⟩
    rw [← hdsel c hc, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
      List.getD_eq_getElem _ _ hp]

  have hG : ∀ v : Fin 29, f v / 2 < 23 := by
    intro v
    obtain ⟨c, hc, p, hp, hv⟩ := hsq2 v (by omega)
    obtain ⟨hp3, he⟩ := occ c hc p hp
    have hmem : (Cl0.getD (dsel c) []).getD p 0 ∈ Cl0.getD (dsel c) [] :=
      getD_mem' (by rw [len_P _ (hdlt c hc)]; exact hp3)
    have := small_P _ (hdlt c hc) _ hmem
    rw [he, img_div, hv] at this
    exact this
  obtain ⟨u, w, huw, hfuw⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v : Fin 29 => (⟨f v / 2, hG v⟩ : Fin 23)) (by simp)
  simp only [Fin.mk.injEq] at hfuw
  have hu29 := u.2; have hw29 := w.2
  set x := f u / 2 with hx
  have hx23 : x < 23 := hG u

  have uniq : ∀ c < Cp.length, ∀ p < (Cp.getD c []).length, ∀ q < (Cp.getD c []).length,
      f ((Cp.getD c []).getD p 0 / 2) / 2 = x → f ((Cp.getD c []).getD q 0 / 2) / 2 = x → p = q := by
    intro c hc p hp q hq h1 h2
    obtain ⟨hp3, hep⟩ := occ c hc p hp
    obtain ⟨hq3, heq⟩ := occ c hc q hq
    apply vars_P _ (hdlt c hc) p hp3 q hq3
    rw [hep, heq, img_div, img_div, h1, h2]
  have incw : ∀ c < Cp.length, ∀ p < (Cp.getD c []).length,
      f ((Cp.getD c []).getD p 0 / 2) / 2 = x → dsel c ∈ cw x := by
    intro c hc p hp h
    obtain ⟨hp3, hep⟩ := occ c hc p hp
    simp only [cw, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
    exact ⟨hdlt c hc, (Cl0.getD (dsel c) []).getD p 0,
      getD_mem' (by rw [len_P _ (hdlt c hc)]; exact hp3), by rw [hep, img_div, h]⟩
  let hasU : ℕ → Bool := fun d => (Cp.getD (cinv d) []).any fun l => l / 2 == (u : ℕ)
  let D := (cw x).filter hasU
  have hDsub : D ∈ (cw x).sublists := List.mem_sublists.2 List.filter_sublist
  have memD : ∀ c < Cp.length, (dsel c ∈ D ↔ dsel c ∈ cw x ∧ ∃ l ∈ Cp.getD c [], l / 2 = u) := by
    intro c hc
    simp only [D, hasU, List.mem_filter, List.any_eq_true, beq_iff_eq, hcd c hc]
  obtain ⟨cu, hcu, pu, hpu, hvu⟩ := hsq2 u (by omega)
  obtain ⟨cw', hcw', pw, hpw, hvw⟩ := hsq2 w (by omega)
  have hD1 : D ≠ [] := by
    intro hD
    have : dsel cu ∈ D := (memD cu hcu).2 ⟨incw cu hcu pu hpu (by rw [hvu]),
      _, getD_mem' hpu, hvu⟩
    rw [hD] at this; simp at this
  have hD2 : D ≠ cw x := by
    intro hD
    have hin : dsel cw' ∈ cw x := incw cw' hcw' pw hpw (by rw [hvw, ← hfuw])
    rw [← hD, memD cw' hcw'] at hin
    obtain ⟨-, l, hl, hlu⟩ := hin
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
    have hpq := uniq cw' hcw' pw hpw q hq (by rw [hvw, ← hfuw])
      (by rw [List.getD_eq_getElem _ _ hq, hlu])
    subst hpq
    apply huw; apply Fin.ext
    rw [← hvw, List.getD_eq_getElem _ _ hq, hlu]
  obtain ⟨T, hT⟩ := split_P x hx23 D hDsub hD1 hD2
  let gv : ℕ → ℕ := fun v => if v = u then 23 else f v / 2
  apply hbad
  refine ⟨fun v => T (gv v) != (f v % 2 == 1), fun c hc => ?_⟩
  have hTc := hT (dsel c) (hdlt c hc)
  have key : (Cp.getD c []).map (fun l => 2 * gv (l / 2) + (f (l / 2) % 2 + l % 2) % 2) =
      (if D.contains (dsel c) then rep x (Cl0.getD (dsel c) []) else Cl0.getD (dsel c) []) := by
    rw [← hdsel c hc]
    by_cases hdD : dsel c ∈ D
    · rw [if_pos (List.contains_iff_mem.2 hdD), rep, List.map_map]
      obtain ⟨-, l0, hl0, hl0u⟩ := (memD c hc).1 hdD
      apply List.map_congr_left
      intro l hl
      simp only [Function.comp, gv]
      by_cases hlu : l / 2 = u
      · rw [if_pos hlu, if_pos (by rw [img_div, hlu]), img_mod, hlu]
      · rw [if_neg hlu, if_neg]
        · rfl
        · rw [img_div]
          intro hx'
          obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
          obtain ⟨q0, hq0, rfl⟩ := List.getElem_of_mem hl0
          have := uniq c hc q hq q0 hq0 (by rw [List.getD_eq_getElem _ _ hq]; exact hx')
            (by rw [List.getD_eq_getElem _ _ hq0, hl0u])
          subst this
          exact hlu hl0u
    · rw [if_neg (fun h => hdD (List.contains_iff_mem.1 h))]
      apply List.map_congr_left
      intro l hl
      simp only [gv]
      have hlu : l / 2 ≠ u := by
        intro hlu
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hl
        exact hdD ((memD c hc).2 ⟨incw c hc q hq (by rw [List.getD_eq_getElem _ _ hq, hlu]),
          _, List.getElem_mem _, hlu⟩)
      rw [if_neg hlu]; rfl
  rw [← key] at hTc
  exact nae_map _ _ _ _ (fun l _ => val_pull T gv f l) hTc

end PEqualNP.Outside.L_lib_27763_aux

theorem PEqualNP.Outside.L_lib_27763 : (
  ¬ (∀ (Cl : List (List ℕ)),
    Cl = [[0, 2, 4], [6, 8, 10], [2, 8, 12], [0, 14, 16], [4, 12, 18], [2, 20, 22], [2, 24, 26], [4, 28, 30], [10, 22, 32], [10, 26, 18], [6, 14, 34], [6, 36, 38], [10, 40, 30], [42, 30, 34], [42, 14, 38], [42, 36, 24], [18, 44, 34], [18, 30, 38], [18, 14, 24], [16, 24, 10], [44, 30, 24], [22, 12, 30], [38, 20, 12], [38, 34, 10], [22, 40, 6], [30, 32, 8], [26, 40, 36], [12, 28, 32], [34, 24, 22]] →
    let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
      ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
        (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
        (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
    let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
    let minl : List (List ℕ) → Prop := fun F =>
      ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
    let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
    let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
      ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
    let sq : List (List ℕ) → Prop := fun F =>
      (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
      (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
    ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 29)
  ) := by
  intro h
  obtain ⟨Cp, f, ⟨⟨_, hsq2⟩, hbad, _, honto⟩, hlen⟩ := h _ rfl
  exact PEqualNP.Outside.L_lib_27763_aux.main Cp f hsq2 hbad honto hlen
