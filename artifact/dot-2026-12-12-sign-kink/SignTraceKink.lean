import SignKinkStart

/-!
# Eight exact finite-board realizations of positive cancellation

For offsets r=0,…,7 the state is the finite blank trajectory at
7377+r. The reference coloring is reset at that snapshot.
-/

namespace LangtonsAnt.SignTrace.Kink
open Signature (Certified Profile extract)

def input (r : Nat) : FiniteState := finiteBlank.run (7377+r)

def answer (r : Nat) : Profile :=
  ⟨2600-r,onset r,2600-r,104,(-2,-2),12⟩

theorem input_eq (r : Nat) : (input r).toState=seed r := by
  rw [input,FiniteState.toState_run,finiteBlank_toState,seed]

variable {r : Nat}

theorem affine (hr : r<8) : Affine (seed r) (onset r) 104 12 := by
  obtain ⟨d,hd⟩ := Onset.primitive (clocks hr)
  have ht : onset r≤4703-r := by unfold onset;split <;> omega
  have hz := hd _ ht
  have hb := AffineCheck.blank_step 12080 (Nat.le_refl _)
  have he : (fun i => signal (seed r).board (seed r) (4703-r+i))=
      fun i => signal blank.board blank (12080+i) := by
    funext i
    change observed r (4703-r+i)=signal plain blank _
    rw [after hr (by omega),reads,show 7377+r+(4703-r+i)=12080+i by omega]
  rw [sum,he] at hz
  rw [sum] at hb
  exact (hz.symm.trans hb) ▸ hd

theorem realized (hr : r<8) : Certified (input r) (answer r) := by
  constructor
  · rw [input_eq]
    exact clocks hr
  rw [input_eq]
  exact affine hr

theorem result (hr : r<8) :
    extract (input r) (2600-r) 104 (-2,-2)=some (answer r) := by
  have hc := realized hr
  exact Signature.extract_iff.mpr ⟨by decide,hc.clock.motion.shift,hc⟩

theorem gap (hr : r<8) :
    (answer r).u=(answer r).L ∧
      (answer r).a+(if r<7 then 1 else 4)=(answer r).u := by
  refine ⟨rfl,?_⟩
  by_cases he : r<7 <;> simp only [answer,onset,he,ite_true,ite_false] <;> omega

theorem one : Certified (finiteBlank.run 7377) ⟨2600,2599,2600,104,(-2,-2),12⟩ :=
  realized (r:=0) (by decide)

theorem four : Certified (finiteBlank.run 7384) ⟨2593,2589,2593,104,(-2,-2),12⟩ :=
  realized (r:=7) (by decide)

end LangtonsAnt.SignTrace.Kink
