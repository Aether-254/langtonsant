import SignShiftFork

/-!
# Periodicity of the entire reset profile

After physical entrance, shifting the starting snapshot by one
period preserves the raw and reset-disagreement words. The two
initial boards need not be translates at unused sites.
-/

namespace LangtonsAnt.SignTrace.Shifts
open Signature (Profile Certified)

variable {s z : State} {f : FiniteState} {r : Profile} {t T Q : Nat} {w : Point}

theorem agreement (hp : s.pos=z.pos) (hd : s.dir=z.dir) (hr : readColor s=readColor z) :
    signal s.board s=signal z.board z := by
  funext i
  have hh := (Dormant.query_iff hp hd).mp hr i
  have he := (Dormant.prefix_link (n:=i) hp hd (fun j _ => congrFun hr j)).1
  rw [signal,signal,hr,hh,he]

theorem slide (v : Point) (s : State) :
    signal (translate v s).board (translate v s)=signal s.board s := by
  funext i
  rw [signal,signal,translate_readColor,translate_run]
  simp only [translate,subPoint_addPoint]

theorem reuse (h : HighwayFrom s T Q w) (ht : T≤t) :
    readColor (run s t)=readColor (run s (t+Q)) ∧
    signal (run s t).board (run s t)=signal (run s (t+Q)).board (run s (t+Q)) := by
  have he : readColor (run s t)=readColor (run s (t+Q)) := by
    funext j
    rw [readColor,readColor,←run_add,←run_add,show t+Q+j=t+j+Q by omega]
    exact (h.reads_periodic (n:=t+j) (by omega)).symm
  obtain ⟨hp,hd⟩ := h t ht
  have hx : (translate w (run s t)).pos=(run s (t+Q)).pos := by
    rw [hp]
    apply Prod.ext <;> simp [translate,addPoint,Int.add_comm]
  have hc : readColor (translate w (run s t))=readColor (run s (t+Q)) := by
    rw [←he]
    exact funext (translate_readColor _ _)
  exact ⟨he,(slide w (run s t)).symm.trans (agreement hx hd.symm hc)⟩

theorem contacts (hr : Certified f r) (ht : r.u≤t) :
    (relative f r (t+r.p)).L=(relative f r t).L := by
  obtain ⟨hp,hs⟩ := reuse hr.clock.motion.shift ht
  have h₁ := (reset hr t).clock.joined
  have h₂ := (reset hr (t+r.p)).clock.joined
  rw [FiniteState.toState_run,hp,hs] at h₁
  rw [FiniteState.toState_run] at h₂
  exact Nat.le_antisymm (h₂.first _ h₁.after) (h₁.first _ h₂.after)

theorem normal (hr : Certified f r) (ht : r.u≤t) :
    relative f r t=⟨0,(relative f r t).L,(relative f r t).L,r.p,r.v,r.d⟩ := by
  obtain ⟨hu,ha,_⟩ := translated hr ht
  have hp : (relative f r t).p=r.p := rfl
  have hv : (relative f r t).v=r.v := rfl
  have hd : (relative f r t).d=r.d := rfl
  rw [←hu,←hp,←hv,←hd]
  exact congrArg (fun a => Profile.mk (relative f r t).u a (relative f r t).L
    (relative f r t).p (relative f r t).v (relative f r t).d) ha

theorem periodic (hr : Certified f r) (ht : r.u≤t) :
    relative f r (t+r.p)=relative f r t := by
  rw [normal hr (show r.u≤t+r.p by omega),contacts hr ht]
  exact (normal hr ht).symm

end LangtonsAnt.SignTrace.Shifts
