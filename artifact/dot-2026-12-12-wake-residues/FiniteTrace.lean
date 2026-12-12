import WakeTransport
import FirstContact

namespace LangtonsAnt.Wake

/-- Only initially black cells on the actual query trace matter. The
unqueried part of the initial board may have infinite support. -/
def FiniteInitialTrace (s : State) : Prop :=
  ∃ cells : List Point, ∀ n : Nat,
    s.board (run s n).pos=true → (run s n).pos∈cells

def TraceEq (s t : State) : Prop :=
  ∀ n : Nat, (run s n).pos=(run t n).pos ∧
    (run s n).dir=(run t n).dir ∧ readColor s n=readColor t n

theorem TraceEq.highway {s t : State} (h : TraceEq s t) {T P : Nat} {v : Point}
    (ht : HighwayFrom s T P v) : HighwayFrom t T P v := by
  intro n hn
  simpa only [(h n).1,(h n).2.1,(h (n+P)).1,(h (n+P)).2.1] using ht n hn

theorem TraceEq.initial_reads {s t : State} (h : TraceEq s t)
    (n : Nat) : s.board (run s n).pos=t.board (run s n).pos := by
  have inv (i : Nat) (p : Point) :
      (run s i).board p = (run t i).board p ↔ s.board p=t.board p := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change flip (run s i).board (run s i).pos p = flip (run t i).board (run t i).pos p ↔ _
      rw [←(h i).1]
      by_cases he : p=(run s i).pos
      · subst p
        rw [flip_same,flip_same]
        cases hs : (run s i).board (run s i).pos <;> cases ht : (run t i).board (run s i).pos <;> simp_all
      · rw [flip_other _ he,flip_other _ he,ih]
  apply (inv n (run s n).pos).1
  have hr := (h n).2.2
  unfold readColor at hr
  rwa [←(h n).1] at hr

theorem finite_trace_iff_finite_replay (s : State) :
    FiniteInitialTrace s ↔ ∃ t : State, FiniteSupport t.board ∧ TraceEq s t := by
  constructor
  · rintro ⟨cells,hcells⟩
    let mask : Board := fun p => s.board p && !(decide (p∈cells))
    let t := perturb mask s
    have hoff (n : Nat) : mask (run s n).pos=false := by
      cases hb : s.board (run s n).pos
      · simp [mask,hb]
      · simp [mask,hb,hcells n hb]
    have ht : ∀ p, t.board p=true → p∈cells := by
      intro p hp
      by_cases hmem : p∈cells
      · exact hmem
      · cases hb : s.board p <;> simp [t,perturb,mask,hmem,hb] at hp
    refine ⟨t,⟨cells,ht⟩,?_⟩
    intro n
    have hr : run t n=perturb mask (run s n) :=
      run_perturb_avoids mask s n (fun j _ => hoff j)
    have hc : readColor s n=(perturb mask (run s n)).board (run s n).pos := by
      simp [readColor,perturb,hoff n]
    refine ⟨by rw [hr];rfl,by rw [hr];rfl,?_⟩
    unfold readColor
    rw [hr]
    exact hc
  · rintro ⟨t,⟨cells,hcells⟩,he⟩
    refine ⟨cells,fun n hb => hcells _ ?_⟩
    exact (he.initial_reads n).symm.trans hb

/-- Forward finite support is enough for finite replay of an escaping
trajectory. Only a finite prior can see black cells elsewhere. -/
theorem finite_trace_of_forward_support {s : State} {a b X : Int}
    (hf : ∃ cells : List Point, ∀ p, X<linearForm a b p →
      s.board p=true → p∈cells)
    (he : ∃ t : Nat, ∀ n≥t, X<linearForm a b (run s n).pos) :
    FiniteInitialTrace s := by
  obtain ⟨cells,hcells⟩ := hf
  obtain ⟨t,ht⟩ := he
  let prior := (List.range t).map (fun n => (run s n).pos)
  refine ⟨cells++prior,?_⟩
  intro n hb
  by_cases hn : t≤n
  · exact List.mem_append_left prior (hcells _ (ht n hn) hb)
  · exact List.mem_append_right cells (List.mem_map.2 ⟨n,List.mem_range.2 (by omega),rfl⟩)

/-- In particular, any translating tail with a finite initial forward
background admits an exact finite-seed replay, including its prior. -/
theorem finite_replay_of_forward_support {s : State} {T P : Nat} {v : Point} {a b X : Int}
    (h : HighwayFrom s T P v) (hp : 0<P) (hm : 0<linearForm a b v)
    (hf : ∃ cells : List Point, ∀ p, X<linearForm a b p → s.board p=true → p∈cells) :
    ∃ t : State, FiniteSupport t.board ∧ TraceEq s t := by
  obtain ⟨n,_,he⟩ := forward_escape h hp hm X
  exact (finite_trace_iff_finite_replay s).1 (finite_trace_of_forward_support hf ⟨n,he⟩)

#print axioms TraceEq.highway
#print axioms TraceEq.initial_reads
#print axioms finite_trace_iff_finite_replay
#print axioms finite_trace_of_forward_support
#print axioms finite_replay_of_forward_support

end LangtonsAnt.Wake
