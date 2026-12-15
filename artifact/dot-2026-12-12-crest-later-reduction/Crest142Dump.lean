import Crest142Work
open LangtonsAnt.RankPorts Packed Vault.Crest142 Vault.CrestScan
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def key (xs : List Nat) : String := String.intercalate "," (xs.map toString)

partial def dump (path : List Nat) : Nat → Triad.Cursor → IO Unit
  | 0,c => unless terminal c do IO.println s!"FAIL {key path}; cost={c.e},{c.o}; shape={repr (Triad.shape c.f)}"
  | n+1,c => do
    let mut sizes := []
    for (z,i) in (options budget c).zipIdx do
      sizes := (Triad.raw (Triad.pack z)).length :: sizes
      if let some b := jump c z then dump (path ++ [i]) n b
    IO.println s!"T {key path};{key sizes.reverse}"

def main : IO Unit := dump [0] 9 Triad.start
