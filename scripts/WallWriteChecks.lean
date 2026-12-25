import WallWriteX

#check @WallWrite.write_once
#check @WallWrite.write_sparse
#check @WallWrite.write_balanced
#check @WallWrite.toggle_tape
#check @WallWrite.rewritable
#check @WallWrite.settled_words
#check @WallWrite.write_erase
#print axioms WallWrite.write_once
#print axioms WallWrite.write_sparse
#print axioms WallWrite.write_balanced
#print axioms WallWrite.toggle_tape
#print axioms WallWrite.rewritable
#print axioms WallWrite.settled_words
#print axioms WallWrite.write_erase
#eval (List.range 5).map WallWrite.writeTime
#eval (List.range 6).map (WallWrite.timeD 1)
#eval (List.range 6).map (WallWrite.timeD 2)
#eval (List.range 3).map fun j => (WallWrite.readD 1 j 0, WallWrite.readD 2 j 0, WallWrite.readD 2 j 1)
#eval (List.range 6).map fun j => (WallWrite.bound 1 j, WallWrite.bound 2 j, WallWrite.bound 3 j)
