import SealGlow

/-!
# A headless phase pulse on the outer seven layers

An accepted display certifies a standard future if the old state
fits the indicated half-size box. On *every* finite-support orbit,
sufficiently late presentations all produce exactly one pulse per
104 updates if the orbit is standard, and none otherwise. Neither
the cutoff nor a finite negative certificate is supplied.
-/
namespace LangtonsAnt.Pigment.Seal
open Palette
set_option maxHeartbeats 0
variable {s : State} {n : Nat} {ps : List Point}

def pulse (ps : List Point) : Bool :=
  [Direction.north,.east,.south,.west].any fun r =>
    glow (ps.map (rotatePoint r))

theorem pulse_iff :
    pulse ps=true ↔ ∃ r : Direction, glow (ps.map (rotatePoint r))=true := by
  unfold pulse
  rw [List.any_eq_true]
  constructor
  · rintro ⟨r,_,h⟩;exact ⟨r,h⟩
  rintro ⟨r,h⟩
  exact ⟨r,by cases r <;> simp,h⟩

theorem rotate_fits (h : Fits s (extent ps)) (r : Direction) :
    Fits (rotateState r s) (extent (ps.map (rotatePoint r))) := by
  have size : extent (ps.map (rotatePoint r))=extent ps :=
    extent_rotate r (proxy ps)
  rw [size]
  refine ⟨?_,?_⟩
  · change 2*norm (rotatePoint r s.pos)≤_
    rw [norm_rotate];exact h.1
  intro p e
  rw [←norm_rotate (inverseRotation r) p]
  exact h.2 _ e

theorem pulse_hit (h : Shell 7 (run s n).board ps) (small : Fits s (extent ps))
    (e : pulse ps=true) : Hits s n := by
  obtain ⟨r,g⟩ := pulse_iff.mp e
  have v := h.side r
  rw [←rotate_run] at v
  obtain ⟨old,k,_⟩ := glow_pos v (rotate_fits small r) g
  exact ⟨r,_,_,_,old,v.reports,k⟩

theorem pulse_positive (h : Shell 7 (run s n).board ps) (small : Fits s (extent ps))
    (e : pulse ps=true) : EventuallyStandard s := (pulse_hit h small e).standard

theorem late_fit (hf : FiniteSupport s.board) :
    ∃ N, ∀ n≥N, ∀ ps, Shell 7 (run s n).board ps → Fits s (extent ps) := by
  obtain ⟨f,rfl⟩ := finite_form hf
  obtain ⟨N,h⟩ := late_size f (2*radius f)
  refine ⟨N,?_⟩
  intro n j ps show7
  obtain ⟨xs,L⟩ := list_all (finiteSupport_run f.toState f.finiteSupport n)
  rw [show7.extent L]
  exact fits_iff.mpr (Nat.le_of_lt (h n j _ L))

theorem regular (hf : FiniteSupport s.board) (hs : EventuallyStandard s) :
    ∃ T, ∀ k : Nat, ∀ ps, Shell 7 (run s (T+104*k)).board ps →
      Fits s (extent ps) ∧ pulse ps=true := by
  obtain ⟨f,rfl⟩ := finite_form hf
  obtain ⟨N,fit⟩ := late_fit f.finiteSupport
  obtain ⟨r,t,h⟩ := align hs
  have fs : FiniteSupport (run (rotateState r f.toState) t).board := by
    rw [←FiniteState.toState_rotate]
    exact finiteSupport_run _ (f.rotate r).finiteSupport _
  obtain ⟨K,g⟩ := h.outline fs
  refine ⟨t+104*(K+N),?_⟩
  intro k ps h7
  rw [Nat.add_assoc,←Nat.mul_add] at h7
  have short := fit _ (by omega) ps h7
  refine ⟨short,pulse_iff.mpr ⟨r,?_⟩⟩
  have v := h7.side r
  rw [←rotate_run] at v
  apply glow_of_outline v (rotate_fits short r)
  · rw [run_add]
    exact g _ (by omega)
  rw [run_add]
  exact (h.blocks _).1

theorem pulses (hf : FiniteSupport s.board) :
    ∃ (N : Nat) (slot : Fin 104), ∀ n≥N, ∀ ps, Shell 7 (run s n).board ps →
      (pulse ps=true ↔ EventuallyStandard s ∧ n%104=slot.val) := by
  obtain ⟨M,fit⟩ := late_fit hf
  by_cases h : EventuallyStandard s
  · obtain ⟨T,g⟩ := regular hf h
    obtain ⟨xs,L⟩ := list_all (finiteSupport_run s hf (T+104*0))
    have h7 := bordered (d:=7) (by decide) L
    have yes := g 0 _ h7
    have start := pulse_hit h7 yes.1 yes.2
    refine ⟨T+M,⟨T%104,by omega⟩,?_⟩
    intro n j ps seen
    constructor
    · intro e
      have p := (pulse_hit seen (fit n (by omega) ps seen) e).phase start
      exact ⟨h,by simpa using p⟩
    rintro ⟨_,phase⟩
    change n%104=T%104 at phase
    rw [show n=T+104*((n-T)/104) by omega] at seen
    exact (g _ _ seen).2
  refine ⟨M,⟨0,by decide⟩,?_⟩
  intro n j ps seen
  exact ⟨fun e => (h (pulse_positive seen (fit n j _ seen) e)).elim,
    fun e => (h e.1).elim⟩

theorem trimmed (hf : FiniteSupport s.board) :
    ∃ (N : Nat) (slot : Fin 104), ∀ n≥N, ∀ ps, Lists (run s n).board ps →
      (pulse (border 7 ps)=true ↔ EventuallyStandard s ∧ n%104=slot.val) := by
  obtain ⟨N,i,h⟩ := pulses hf
  exact ⟨N,i,fun n j _ l => h _ j _ (bordered (by decide) l)⟩

theorem witness (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ n ps, Shell 7 (run s n).board ps ∧
      Fits s (extent ps) ∧ pulse ps=true := by
  constructor
  · intro h
    obtain ⟨T,g⟩ := regular hf h
    obtain ⟨xs,L⟩ := list_all (finiteSupport_run s hf (T+104*0))
    have h7 := bordered (d:=7) (by decide) L
    exact ⟨_,_,h7,g _ _ h7⟩
  rintro ⟨_,_,seen,old,e⟩
  exact pulse_positive seen old e

#print axioms pulse_hit
#print axioms pulse_positive
#print axioms regular
#print axioms pulses
#print axioms trimmed
#print axioms witness
end LangtonsAnt.Pigment.Seal
