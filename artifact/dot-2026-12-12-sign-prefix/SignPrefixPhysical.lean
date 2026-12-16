import SignPrefixCheck
import SignTraceDual

/-!
# Every standard orbit realizes the same full prefix experiment

Rotation and translation do not change the disagreement word relative
to the starting state. No finite-support assumption is needed.
-/

namespace LangtonsAnt.SignTrace.Pulse.Prefix
open LangtonsAnt.Onset (guide guide_reads)
open BlackCountBound.Sluice.HueMarks (cost)
open Decode (Active)

variable {s z : State} {i n t U : Nat} {v : Point}

theorem rotated (r : Direction) (s : State) :
    signal (rotateState r s).board (rotateState r s)=signal s.board s := by
  funext j
  rw [signal,signal,rotate_readColor,rotate_run]
  simp only [rotateState,rotatePoint_inverse]

theorem turn_to (d e : Direction) : ∃ r, rotateDir r d=e := by
  cases d <;> cases e <;>
    first | exact ⟨.north,rfl⟩ | exact ⟨.east,rfl⟩ | exact ⟨.south,rfl⟩ | exact ⟨.west,rfl⟩

theorem same_tape (h : readColor s=readColor z) : signal s.board s=signal z.board z := by
  obtain ⟨r,hr⟩ := turn_to z.dir s.dir
  let w := subPoint s.pos (rotatePoint r z.pos)
  have he : s.pos=(translate w (rotateState r z)).pos := by
    apply Prod.ext <;> simp only [w,translate,addPoint,rotateState,subPoint] <;> omega
  have hc : readColor s=readColor (translate w (rotateState r z)) := by
    funext i
    rw [translate_readColor,rotate_readColor,h]
  rw [Shifts.agreement he hr.symm hc,Shifts.slide,rotated]

theorem origin (i n : Nat) : key (cost (run guide i)) n=word i n := by
  rw [key,observe,word,show digit i=signal (run guide i).board (run guide i) from
    funext (measures i)]

theorem reset (hs : StandardHighwayFrom s U v) (ht : Active s t) :
    signal (run s t).board (run s t)=digit (phase U t) := by
  obtain ⟨p,w,hp,h⟩ := ht
  have he : readColor (run s t)=readColor (run guide (phase U t)) := by
    funext j
    have h₀ : readColor (run s t) j=readColor s (t+j) := by rw [readColor,readColor,run_add]
    have h₁ : readColor (run guide (phase U t)) j=readColor guide (phase U t+j) := by
      rw [readColor,readColor,run_add]
    rw [h₀,h₁,guide_reads,Decode.raw hs h hp]
  rw [same_tape he]
  exact (funext (measures _)).symm

theorem physical (hs : StandardHighwayFrom s U v) (ht : Active s t) (n : Nat) :
    key (cost (run s t)) n=word (phase U t) n := by
  rw [key,observe,reset hs ht,word]

theorem cycle (hs : StandardHighwayFrom s U v) (hi : i<104) (n : Nat) :
    key (cost (run s (U+i))) n=word i n := by
  rw [physical hs (Decode.realizes hs i 0).1,show phase U (U+i)=i by unfold phase;omega]

theorem at_all (hs : StandardHighwayFrom s U v) (ht : Active s t) (j : Nat) :
    cost (run s t) j=cost (run guide (phase U t)) j := by
  apply (exact_counts (n:=j)).mp _ _ (Nat.le_refl _)
  rw [physical hs ht,origin]

end LangtonsAnt.SignTrace.Pulse.Prefix
