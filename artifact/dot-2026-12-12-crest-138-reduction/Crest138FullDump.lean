import Crest138FullWork
open LangtonsAnt.RankPorts Packed Vault.Short138.Full14
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def key (xs : List Nat) : String := String.intercalate "," (xs.map toString)

partial def dump (path : List Nat) : Nat → Triad.Cursor → IO Unit
  | 0,_ => throw <| IO.userError s!"unexpected full survivor: {key path}"
  | n+1,c => do
    let mut sizes := []
    for (z,i) in (options c).zipIdx do
      sizes := (Triad.raw (Triad.pack z)).length :: sizes
      if let some b := jump c z then dump (path ++ [i]) n b
    IO.println s!"T {key path};{key sizes.reverse}"

def main : IO Unit := dump [0] 12 Triad.start
