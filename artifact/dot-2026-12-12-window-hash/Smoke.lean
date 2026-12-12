import WindowHash

open LangtonsAnt
open LangtonsAnt.WideWindow

def main : IO Unit := do
  let blank : FiniteState := ⟨[],(0,0),.north⟩
  let t₀ ← IO.monoMsNow
  let a := Online.Hashed.seek blank 13 6 18 15000
  IO.println s!"hashed first window: {a}"
  let t₁ ← IO.monoMsNow
  let b := Online.seek blank 13 6 18 15000
  IO.println s!"list first window: {b}"
  let t₂ ← IO.monoMsNow
  IO.println s!"one smoke run (ms): hashed={t₁-t₀}, list={t₂-t₁}"
  if a != b || a.isNone then throw (IO.userError "detector smoke test failed")
