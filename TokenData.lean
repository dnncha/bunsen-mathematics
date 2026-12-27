import Profiles

namespace GirthFourteen

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def bases := [48,80,96]

def tokenPool (a : Nat) := (profiles a).flatMap fun w => [4*w,4*w+1,4*w+2,4*w+3]

def horizontal (t : Nat) := bit t 1

def upright (t : Nat) := bit t 0

def compatible (t u : Nat) := t/4 != u/4 && (List.range 4).all fun i =>
  changes (bit (t/4) i != bit (u/4) i) (horizontal t != horizontal u)
    (vertical (t/4) i != upright t) (vertical (u/4) i != upright u)

def patterns : Nat → List (List Nat)
  | 48 => [[192,253,334,371],
    [192,253,406,427],
    [193,252,335,370],
    [193,252,407,426],
    [194,255,332,369],
    [194,255,404,425],
    [195,254,333,368],
    [195,254,405,424],
    [332,369,407,426],
    [333,368,406,427],
    [334,371,405,424],
    [335,370,404,425]]
  | 80 => [[204,241,322,383],
    [204,241,410,423],
    [205,240,323,382],
    [205,240,411,422],
    [206,243,320,381],
    [206,243,408,421],
    [207,242,321,380],
    [207,242,409,420],
    [320,381,411,422],
    [321,380,410,423],
    [322,383,409,420],
    [323,382,408,421]]
  | 96 => [[212,233,346,359],
    [212,233,386,447],
    [213,232,347,358],
    [213,232,387,446],
    [214,235,344,357],
    [214,235,384,445],
    [215,234,345,356],
    [215,234,385,444],
    [344,357,387,446],
    [345,356,386,447],
    [346,359,385,444],
    [347,358,384,445]]
  | _ => []

def tokenTest (a : Nat) := (tokenPool a).all fun x =>
  let near := (tokenPool a).filter (compatible x)
  near.all fun y =>
    let both := near.filter (compatible y)
    both.all fun z =>
      let last := both.filter (compatible z)
      last.all fun u => last == [u] && (patterns a).any fun l =>
        l.length == 4 && [x,y,z,u].all l.contains

end GirthFourteen
