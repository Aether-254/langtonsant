import PigmentStable

/-!
# Exact support presentations and unknown terminal pose

The acceptance test uses only a finite list of black points. At every
sufficiently late time its answer is correct for *every* presentation
of the support, without a no-duplicates requirement. A positive
snapshot of known provenance is a finite certificate if the initial
data fit in the indicated half-size box. A lone negative is not.
-/
namespace LangtonsAnt.Pigment
open Palette
set_option maxHeartbeats 0

variable {s : State} {f : FiniteState} {ps qs : List Point}

def Lists (a : Board) (ps : List Point) : Prop :=
  ∀ p, a p=true ↔ p∈ps

def Fits (s : State) (D : Nat) : Prop :=
  2*norm s.pos≤D ∧ ∀ p, s.board p=true → 2*norm p≤D

def Appears (s : State) (ps : List Point) : Prop :=
  ∃ n, Lists (run s n).board ps

theorem Lists.as_state (h : Lists s.board ps) :
    ∃ t : FiniteState, t.toState=s ∧ t.black=ps := by
  refine ⟨⟨ps,s.pos,s.dir⟩,?_,rfl⟩
  have b : (fun p => decide (p∈ps))=s.board := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (h p).symm
  simp only [FiniteState.toState,b]

theorem finite_form (hf : FiniteSupport s.board) :
    ∃ t : FiniteState, t.toState=s := by
  obtain ⟨l,h⟩ := hf
  have eq : Lists s.board (l.filter s.board) := by
    intro p
    rw [List.mem_filter]
    exact ⟨fun k => ⟨h p k,k⟩,fun k => k.2⟩
  obtain ⟨t,g,_⟩ := eq.as_state
  exact ⟨t,g⟩

theorem fits_iff {D : Nat} :
    Fits f.toState D ↔ 2*radius f≤D := by
  constructor
  · intro small
    have h : radius f≤D/2 := by
      apply radius_le
      intro p hp
      rcases List.mem_cons.mp hp with eq|e
      · rw [eq]
        have k : 2*norm f.pos≤D := small.1
        omega
      have k := small.2 p (by simp [FiniteState.toState,e])
      omega
    omega
  intro bound
  constructor
  · have h := norm_le (s:=f) (p:=f.pos) (by simp [points])
    change 2*norm f.pos≤D
    omega
  intro p hp
  have k : p∈f.black := by simpa [FiniteState.toState] using hp
  have e := norm_le (s:=f) (List.mem_cons_of_mem _ k)
  omega

theorem fits_finite {D : Nat} (small : Fits s D) : FiniteSupport s.board := by
  let axis := (List.range (2*D+1)).map fun i : Nat => (i:Int)-D
  let square := axis.flatMap fun a => axis.map fun b => (a,b)
  refine ⟨square,?_⟩
  intro p hp
  have h := small.2 p hp
  unfold norm at h
  have mem (a : Int) (ha : a.natAbs≤D) : a∈axis :=
    List.mem_map.mpr ⟨(a+D).toNat,List.mem_range.mpr (by omega),by omega⟩
  exact List.mem_flatMap.mpr ⟨p.1,mem _ (by omega),
    List.mem_map.mpr ⟨p.2,mem _ (by omega),rfl⟩⟩

theorem board_positive (rule : RouteRule) (seen : Appears s ps)
    (small : Fits s (extent ps)) (h : flag ps=true) :
    EventuallyStandard s := by
  obtain ⟨f,rfl⟩ := finite_form (fits_finite small)
  obtain ⟨n,hp⟩ := seen
  obtain ⟨t,ht,eq⟩ := hp.as_state
  subst ps
  exact flag_sound rule ⟨n,ht.symm⟩ (fits_iff.mp small) h

theorem extent_mono (h : ps⊆qs) : extent ps≤extent qs := by
  apply radius_le
  intro p hp
  rcases List.mem_cons.mp hp with eq|e
  · rw [eq];simp [proxy,norm]
  exact within (h e)

theorem late_size (f : FiniteState) (D : Nat) :
    ∃ N, ∀ n≥N, ∀ ps, Lists (run f.toState n).board ps → D<extent ps := by
  obtain ⟨N,hn⟩ := extent_grows f D
  refine ⟨N,?_⟩
  intro n h ps listed
  apply Nat.lt_of_lt_of_le (hn n h)
  apply extent_mono
  intro p hp
  apply (listed p).mp
  rw [←f.toState_run]
  simp [FiniteState.toState,hp]

theorem all_presentations {f : FiniteState} (h : EventuallyStandard f.toState) :
    ∃ N, ∀ n≥N, ∀ ps, Lists (run f.toState n).board ps → flag ps=true := by
  obtain ⟨r,B,T,g⟩ := has_coast h
  rw [←FiniteState.toState_rotate] at g
  obtain ⟨N,hN⟩ := g.lookout_late
  refine ⟨N,?_⟩
  intro n hn ps listed
  obtain ⟨t,ht,eq⟩ := listed.as_state
  subst ps
  exact (flag_iff (t:=t)).mpr ⟨r,hN n hn _ (rotate_later ht.symm r)⟩

theorem board_limit (rule : RouteRule) (hf : FiniteSupport s.board) :
    ∃ N, ∀ n≥N, ∀ ps, Lists (run s n).board ps →
      (flag ps=true ↔ EventuallyStandard s) := by
  obtain ⟨f,rfl⟩ := finite_form hf
  by_cases e : EventuallyStandard f.toState
  · obtain ⟨N,yes⟩ := all_presentations e
    exact ⟨N,fun n h ps k => ⟨fun _ => e,fun _ => yes n h ps k⟩⟩
  obtain ⟨N,large⟩ := late_size f (2*radius f)
  refine ⟨N,?_⟩
  intro n h ps k
  exact ⟨board_positive rule ⟨n,k⟩ (fits_iff.mpr (Nat.le_of_lt (large n h ps k))),
    fun g => (e g).elim⟩

theorem board_witness (rule : RouteRule) (hf : FiniteSupport s.board) :
    EventuallyStandard s ↔ ∃ ps : List Point, Appears s ps ∧ Fits s (extent ps) ∧
      flag ps=true := by
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := finite_form hf
    obtain ⟨n,large,yes⟩ := (flag_witness rule f).mp h
    refine ⟨(f.run n).black,⟨n,?_⟩,fits_iff.mpr large,yes⟩
    intro p
    rw [←f.toState_run]
    simp [FiniteState.toState]
  rintro ⟨_,seen,small,k⟩
  exact board_positive rule seen small k

#print axioms board_positive
#print axioms late_size
#print axioms all_presentations
#print axioms board_limit
#print axioms board_witness
end LangtonsAnt.Pigment
