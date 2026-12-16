import RibbonRewind

/-!
# Causal streaming with one current frame, a phase and two bits
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon

open Paint Paint.Raw

namespace Survey

/-- Elapsed portal phase. Once the test succeeds after the last
departure has been observed, start at 35 and advance modulo 104. -/
def cycle (T N : Nat) : Fin 104 :=
  ⟨(N-T)%104,Nat.mod_lt _ (by decide)⟩

def tick (r : Fin 104) : Fin 104 :=
  ⟨(r.val+1)%104,Nat.mod_lt _ (by decide)⟩

theorem cycle_start (T : Nat) : cycle T (T+35)=35 := by
  apply Fin.ext
  change (T+35-T)%104=35
  omega

theorem cycle_tick {T N : Nat} (h : T≤N) :
    cycle T (N+1)=tick (cycle T N) := by
  apply Fin.ext
  change (N+1-T)%104=((N-T)%104+1)%104
  rw [Nat.mod_add_mod];omega

def online (f : Survey) (r : Fin 104) (saved : Fin 4) := f.rewind r.val saved

end Survey

open Survey

variable {s : State} {a b c d : Int} {t N : Nat} {small : Bool}

theorem EndPanel.streaming (h : EndPanel s a b c d t) (proof : Plans)
    (hs : InkRectangle s a b c d) (hw : Broad s a b c d t) (hn : t+417≤N) :
    let r := cycle (t+417) N
    Forecasts s (N-r.val) ((survey s a b c d N).online r (cache s a b c d N)) := by
  let r := cycle (t+417) N
  let k := (N-(t+417))/104
  let u := t+104*k
  have he : u+417+r.val=N := by
    dsimp only [r,u,k,cycle]
    omega
  have hm : N-r.val=u+417 := by omega
  have hw' : Broad s a b c d u := hw.later (by unfold u;omega)
  have h' := h.repeat proof hs hw k
  have hg := h'.rewind_eq proof hs hw' r.isLt
  rw [he] at hg
  change Forecasts s (N-r.val) ((survey s a b c d N).rewind r.val (cache s a b c d N))
  rw [hm,hg]
  exact h'.survey_forecast proof hs hw'

/-- Causal start: T+35 (after the last queried departure T+34). For
later observations the beacon reconstructs the latest aligned portal,
not necessarily the original one. -/
theorem Survey.stream (proof : Plans) (hs : InkRectangle s a b c d)
    (hh : accepts small s a b c d t) (hn : portal small t+35≤N) :
    let r := cycle (portal small t) N
    Forecasts s (N-r.val) ((survey s a b c d N).online r (cache s a b c d N)) := by
  cases small
  · obtain ⟨hp,hc⟩ := Probe.bare_iff.mp hh
    have hu : t+1874+417≤N := by simp [portal] at hn;omega
    exact ((Probe.recover_broad hs hp.broad).mp hc).streaming proof hs hp.broad hu
  have hu : t+417≤N := by simp [portal] at hn;omega
  exact ((Probe.recover_broad hs hh.1).mp hh.2).streaming proof hs hh.1 hu

theorem Survey.present (proof : Plans) (hs : InkRectangle s a b c d)
    (hh : accepts small s a b c d t) (hn : portal small t+35≤N) (j : Nat) :
    let r := cycle (portal small t) N
    let z := (survey s a b c d N).online r (cache s a b c d N)
    z.forecast (r.val+j)=((run s (N+j)).pos,(run s (N+j)).dir) ∧
    readColor s (N+j)=certifiedColor (95+(r.val+j)) := by
  let r := cycle (portal small t) N
  have h := stream proof hs hh hn
  have hx := h.trajectory (r.val+j)
  have hy := h.colors (r.val+j)
  have he : N-r.val+(r.val+j)=N+j := by dsimp only [r,cycle];omega
  rw [he] at hx hy
  exact ⟨hx,hy⟩

end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.cycle_start
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.cycle_tick
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.EndPanel.streaming
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.stream
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Survey.present
