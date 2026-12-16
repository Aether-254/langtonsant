import BeamReader
import RecordCode

/-!
# One bounded finite black list per forward read transcript
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

open Span

def tape : Nat → State → List Bool
  | 0,_ => []
  | n+1,s => s.board s.pos :: tape n (step s)

/-- Follow the supplied turn transcript. The first read at each site
determines its initial color, overriding every later read there. -/
def write (p : Point) (d : Direction) : List Bool → List Point
  | [] => []
  | b::l =>
    let e := turn b d
    let rest := (write (move p e) e l).filter fun z => z != p
    if b then p::rest else rest

def trim (s : State) (n : Nat) : FiniteState :=
  ⟨write s.pos s.dir (tape n s),s.pos,s.dir⟩

def start (q r : Nat) : FiniteState :=
  ⟨write (0,0) .east (Code.bits (memory q) r),(0,0),.east⟩

theorem write_length (p : Point) (d : Direction) (l : List Bool) :
    (write p d l).length≤l.length := by
  induction l generalizing p d with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    have hl := Nat.le_trans (List.length_filter_le (fun z => z != p) _)
      (ih (move p (turn b d)) (turn b d))
    rw [write,List.length_cons]
    split
    · rw [List.length_cons];exact Nat.succ_le_succ hl
    exact Nat.le.step hl

theorem start_size (q r : Nat) : (start q r).black.length≤memory q := by
  have h := write_length (0,0) .east (Code.bits (memory q) r)
  rwa [Code.bits_length] at h

theorem tape_index (n : Nat) (s : State) :
    ∃ r<2^n, Code.bits n r=tape n s := by
  induction n generalizing s with
  | zero => exact ⟨0,by decide,rfl⟩
  | succ n ih =>
    obtain ⟨r,hr,he⟩ := ih (step s)
    rw [Nat.pow_succ]
    cases hb : s.board s.pos
    · exact ⟨2*r,by omega,by rw [Code.bits,tape,hb,show 2*r/2=r by omega,he];simp⟩
    exact ⟨2*r+1,by omega,by rw [Code.bits,tape,hb,show (2*r+1)/2=r by omega,he];simp⟩

theorem trim_spec (s : State) (n : Nat) (p : Point) :
    p∈(trim s n).black ↔ s.board p=true ∧ ∃ i<n, (run s i).pos=p := by
  induction n generalizing s with
  | zero => simp [trim,write,tape]
  | succ n ih =>
    change p∈write s.pos s.dir (tape (n+1) s) ↔ _
    rw [tape,write]
    change p∈(if s.board s.pos then s.pos::((trim (step s) n).black.filter fun z => z != s.pos)
      else (trim (step s) n).black.filter fun z => z != s.pos) ↔ _
    by_cases hp : p=s.pos
    · rw [hp]
      have ha : ∃ i<n+1, (run s i).pos=s.pos := ⟨0,by omega,rfl⟩
      cases hb : s.board s.pos <;> simp [ha]
    have hw : (step s).board p=s.board p := by simp [step,flip,hp]
    have hm : (∃ i<n, (run (step s) i).pos=p) ↔ ∃ i<n+1, (run s i).pos=p := by
      have hu (i : Nat) : run (step s) i=run s (i+1) := by
        rw [Nat.add_comm,run_add];rfl
      constructor
      · rintro ⟨i,hi,he⟩
        exact ⟨i+1,by omega,by rwa [hu] at he⟩
      rintro ⟨i,hi,he⟩
      cases i with
      | zero => exact (hp he.symm).elim
      | succ i => exact ⟨i,by omega,by rw [hu];exact he⟩
    split <;> simp [hp,ih,hw,hm]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.write_length
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.start_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.tape_index
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.trim_spec
