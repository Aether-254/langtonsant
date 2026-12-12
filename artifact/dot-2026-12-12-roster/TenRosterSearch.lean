import TenRoster
import Std.Data.HashMap

/-!
Generate a column-vector frontier certificate without enumerating individual
first-column boards.  The generator is untrusted.  Its output is checked by
`rosterCheck`; running that checker is *evidence*, not a kernel proof.
-/
namespace LangtonsAnt.WidthTen.RosterSearch

structure Arc where
  guard : Nat
  add : Bool
  shift : Nat
  lane : Nat
  deriving Inhabited

def arc? (d : Direction) (y : Int) (u v : Bool) : Option Arc :=
  let mid := turn u d
  let j := y + dy mid
  let e := turn v mid
  let z := j + dy e
  if j < 0 ∨ 10 < j ∨ z < 0 ∨ 10 < z then none
  else
    let i := y.toNat
    let k := j.toNat
    let delta := (if u then -(2^i : Int) else 2^i) + (if v then -(2^k : Int) else 2^k)
    some ⟨guardBits i u &&& guardBits k v,decide (0 ≤ delta),delta.natAbs,
      if e = .east then z.toNat / 2 else 0⟩

def arcs (d : Direction) (y : Int) : Array Arc :=
  ([(false,false),(false,true),(true,false),(true,true)].filterMap (fun (u,v) =>
    arc? d y u v)).toArray

def westLaunch : Array Arc := (launches.flatMap fun h => (arcs .east h).toList).toArray

def eastReturn : Array (Array Arc) :=
  (List.range 5 |>.map (fun j : Nat => arcs .west (2*(j:Int)))).toArray

structure Frontier where
  /-- Each suffix receives exactly one index; targets are just hints. -/
  dict : Std.HashMap Nat Nat := {}
  z : Array Nat := #[]
  lanes : Array Nat := #[]
  pending : Array Nat := #[]
  target : Array Nat := #[]
  work : Array Nat := #[]
  deriving Inhabited

def intern (q : Frontier) (z : Nat) : Nat × Frontier :=
  match q.dict[z]? with
  | some i => (i,q)
  | none =>
    let i := q.z.size
    let zeros := #[0,0,0,0,0,0]
    (i,{q with dict := q.dict.insert z i, z := q.z.push z, lanes := q.lanes ++ zeros, pending := q.pending ++ zeros, target := q.target ++ zeros})

def enqueue (q : Frontier) (i bits : Nat) : Frontier :=
  let old := q.lanes[i]!
  let new := old ||| bits
  if new = old then q
  else
    let pend := q.pending[i]!
    let added := (old ^^^ new) ||| pend
    {q with lanes := q.lanes.set! i new, pending := q.pending.set! i added, work := if pend = 0 then q.work.push i else q.work}

def spread (q : Frontier) (i bits : Nat) (edges : Array Arc) : Frontier := Id.run do
  let mut q := q
  for e in edges do
    let src := bits &&& e.guard
    if src != 0 then
      let dst := if e.add then src <<< e.shift else src >>> e.shift
      q := enqueue q (i*6+e.lane) dst
  return q

def event (q : Frontier) (k budget : Nat) : Except String Frontier := do
  let i := k/6
  let lane := k%6
  let bits := q.pending[k]!
  let q := {q with pending := q.pending.set! k 0}
  if lane = 0 then return spread q i bits westLaunch
  let z := q.z[i]!
  match go budget z 0 (2*lane : Nat) .east with
  | .timeout => throw s!"suffix {z} timed out at lane {lane}"
  | .seed | .wall => return q
  | .west z' y =>
    if y < 0 || y > 8 || y % 2 != 0 then throw s!"unexpected return height {y}"
    let (j,q) := intern q z'
    let q := {q with target := q.target.set! k j}
    return spread q j bits eastReturn[y.toNat / 2]!

def explore (budget : Nat) : IO Frontier := do
  let (_,q) := intern {} 0
  let mut q := enqueue q 0 1
  let mut iter := 0
  while !q.work.isEmpty do
    let work := q.work
    q := {q with work := #[]}
    for k in work do
      match event q k budget with
      | .error e => throw (IO.userError e)
      | .ok q' => q := q'
    if iter % 20 == 0 then IO.println s!"frontier {iter}: rows={q.z.size} queue={q.work.size}"
    iter := iter + 1
  return q

def rows (q : Frontier) (i : Nat) : Row :=
  let get := fun j => q.lanes[i*6+j]!
  ⟨q.z[i]!,⟨get 0,get 1,get 2,get 3,get 4,get 5⟩⟩

def target (q : Frontier) (i : Nat) (y : Int) : Nat :=
  q.target[i*6+y.toNat/2]!

def exportRows (q : Frontier) (path : String) : IO Unit := do
  let file ← IO.FS.Handle.mk path .write
  for i in [:q.z.size] do
    let r := rows q i
    let t := target q i
    file.putStrLn s!"{r.z} {r.l.w} {r.l.e2} {r.l.e4} {r.l.e6} {r.l.e8} {r.l.e10} {t 2} {t 4} {t 6} {t 8} {t 10}"

def run (args : List String) : IO Unit := do
  let q ← explore 435
  let mut nW := 0
  let mut nE := 0
  for i in [:q.lanes.size] do
    if q.lanes[i]! != 0 then
      if i % 6 = 0 then nW := nW+1 else nE := nE+1
  IO.println s!"rows={q.z.size} left={nW} nonemptyEast={nE}"
  let ok := rosterCheck q.z.size 435 (rows q) (target q)
  IO.println s!"rosterCheck: {ok}"
  if !ok then throw (IO.userError "row certificate rejected")
  match args with
  | [] => pure ()
  | [path] => exportRows q path
  | _ => throw (IO.userError "expected at most one output path")

end LangtonsAnt.WidthTen.RosterSearch

def main (args : List String) : IO Unit :=
  LangtonsAnt.WidthTen.RosterSearch.run args
