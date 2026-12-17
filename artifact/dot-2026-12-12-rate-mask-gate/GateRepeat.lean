import GateTransfer

/-!
# A whole literal turn comparison with no root extraction
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

def turns (n j : Nat) := (List.range n).map (fun i => certifiedColor (j+i))

variable {w : List Bool} {j : Nat}

theorem original (h : shrink w=Rapid.name j) : w=turns w.length j := by
  have hs : w.length=(turns w.length j).length := by simp [turns]
  refine List.ext_getElem hs (fun i hi ht => ?_)
  have hp := Rapid.color j i
  rw [←h,shrink_bits,atBit,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem hi] at hp
  unfold turns at ht ⊢
  rw [List.getElem_map,List.getElem_range]
  exact hp

private theorem repeat_map {n : Nat} {m : List Bool} (hn : 0<n) (hd : m.length∣n)
    (hm : Primitive m) {f : Nat → Bool} (he : atBit m=f) :
    shrink ((List.range n).map f)=m := by
  subst f
  have hs : ((List.range n).map (atBit m)).length=n := by simp
  have hx : 0<((List.range n).map (atBit m)).length := by rwa [hs]
  apply Gauge.literal (shrink_primitive hx) hm
  rw [shrink_bits]
  funext i
  rw [atBit,hs,List.getElem?_map,List.getElem?_range (Nat.mod_lt _ hn)]
  change atBit m (i%n)=atBit m i
  rw [atBit,atBit,Nat.mod_mod_of_dvd _ hd]

theorem repeated {n : Nat} (hn : 0<n) (hd : 104∣n) (j : Nat) :
    shrink (turns n j)=Rapid.name j :=
  repeat_map hn (by rwa [Rapid.width]) (Rapid.named j) (funext (Rapid.color j))

theorem match_iff (h : scan (project w)=some j) :
    shrink w=Rapid.name j ↔ w=turns w.length j := by
  refine ⟨original,fun he => ?_⟩
  have ha := (scan_exact.mp h).2
  have hp := positive ha
  have hd := multiple ha
  rw [size] at hp hd
  exact (congrArg shrink he).trans (repeated hp hd j)

theorem compare (proof : Rapid.Lock) (h : scan (project w)=some j) :
    checkConsistentWord w.length (atBit w)=true ↔ w=turns w.length j :=
  (root_test proof h).trans (match_iff h)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.original
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.repeated
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.match_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Classification.Gate.compare
