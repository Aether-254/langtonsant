import Lean.Elab.Term

/-! Untrusted binary data elaboration for large certificate tables.
This introduces no proof, axiom, or evaluator. A byte file is translated
to the same ordinary kernel Nat literal that decimal or hex text denotes. -/
namespace LangtonsAnt.Fourteen.BinaryNat

open Lean Elab Term

/-- Divide-and-conquer conversion avoids repeatedly shifting a full
accumulator by eight bits for every input byte. -/
private partial def decode (bytes : ByteArray) (offset len : Nat) : Nat :=
  if len≤32 then Id.run do
    let mut v := 0
    for i in [:len] do
      v := v ||| (bytes[offset+i]!.toNat <<< (8*i))
    return v
  else
    let low := len/2
    decode bytes offset low ||| (decode bytes (offset+low) (len-low) <<< (8*low))

/-- Read an exact-size little-endian byte file relative to the containing
Lean source. Check a separate manifest before replay if provenance matters. -/
elab "natLE%" file:str " bytes " size:num : term => do
  let here := System.FilePath.mk (← getFileName)
  let parent := here.parent.getD "."
  let path := parent / file.getString
  let bytes : ByteArray ← liftM <| IO.FS.readBinFile path
  let expected := size.getNat
  unless bytes.size = expected do
    throwError "natLE%: {path} has {bytes.size} bytes; expected {expected}"
  return mkRawNatLit (decode bytes 0 bytes.size)

end LangtonsAnt.Fourteen.BinaryNat
