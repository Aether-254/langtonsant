import BeaconUpper
import RelayGap

/-!
# Restricting the hard inputs to a single fixed diagonal lattice

Both the actual and the permanently invisible marks can be
chosen on y=x+26 with x even. All examples have the same heading,
origin and eventual southwest drift.
-/
namespace LangtonsAnt.Pigment.Beacon
open Tiles Ledger Guide Fuse
set_option maxHeartbeats 0
variable {xs : List Bool} {C : Nat}

def Line (p : Point) := p.1%2=0 ∧ p.2=p.1+26

def Input (C : Nat) (f : FiniteState) : Prop :=
  f.black.Nodup ∧ f.black.length=C ∧ f.pos=(0,0) ∧ f.dir=.north ∧
  (∀ p∈f.black, Line p) ∧ ∃ u, StandardHighwayFrom f.toState u (-2,-2)

def upper (xs : List Bool) (i : Nat) : Point :=
  let x := 2*((Relay.time xs:Int)+105+i)
  (x,x+26)

def sample (xs : List Bool) (C : Nat) : FiniteState :=
  {(initial xs) with black := (initial xs).black ++
    (List.range (C-xs.count true)).map (upper xs)}

theorem sample_clean (xs : List Bool) (C : Nat) : (sample xs C).black.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨(markers _).1,?_,?_⟩
  · apply List.nodup_range.map
    intro i j b e
    simp only [upper,Prod.mk.injEq] at e
    exact b (by omega)
  intro p m q a e
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  have b := left m
  rw [e] at b
  simp [upper] at b
  omega

theorem invisible (xs : List Bool) (C : Nat) :
    EqualReads (sample xs C).toState (initial xs).toState := by
  intro k
  have a : Same (sample xs C).toState (initial xs).toState (k+1) := by
    apply (cylinder (s:=(sample xs C).toState) (t:=(initial xs).toState) rfl rfl).mpr
    intro j _
    apply decide_eq_decide.mpr
    rw [sample,List.mem_append]
    refine or_iff_left ?_
    intro m
    obtain ⟨i,_,e⟩ := List.mem_map.mp m
    have b := Relay.prior xs j
    rw [←e] at b
    simp [upper] at b
    omega
  exact a k (Nat.lt_succ_self _)

theorem stationary (xs : List Bool) (C : Nat) :
    StandardHighwayFrom (sample xs C).toState (Relay.time xs) (-2,-2) := by
  have e := invisible xs C
  have q (n : Nat) : (run (sample xs C).toState n).pos=(run (initial xs).toState n).pos ∧
      (run (sample xs C).toState n).dir=(run (initial xs).toState n).dir := by
    obtain ⟨a,b,_⟩ := route (s:=(sample xs C).toState) (t:=(initial xs).toState)
      (n:=n) rfl rfl (fun j _ => e j)
    exact ⟨a,b⟩
  refine ⟨?_,fun j => (e _).trans ((standard checked xs).2 j)⟩
  intro k l
  rw [(q k).1,(q k).2,(q (k+104)).1,(q (k+104)).2]
  exact (standard checked xs).1 k l

theorem input (h : xs.count true≤C) : Input C (sample xs C) := by
  refine ⟨sample_clean _ _,?_,rfl,rfl,?_,_,stationary xs C⟩
  · simp [sample,(markers xs).2];omega
  intro p m
  rcases List.mem_append.mp m with m|m
  · exact ⟨(ray m).2.2,(ray m).2.1⟩
  obtain ⟨i,_,e⟩ := List.mem_map.mp m
  rw [←e]
  simp [Line,upper]

theorem sample_tag (xs : List Bool) (C : Nat) :
    Bit (sample xs C).toState (decide (xs.count true%2=0)) := by
  let t := latency xs.length (xs.count true)
  refine ⟨t%104,⟨t,⟨_,stationary xs C⟩,rfl⟩,?_⟩
  rw [tag,decide_eq_decide]
  unfold t latency
  omega

theorem quiet (xs : List Bool) (k C : Nat) :
    Same (sample (Relay.delayAfter xs k) C).toState (sample xs C).toState k := by
  intro j l
  rw [invisible,invisible]
  exact Relay.agrees xs k j l

#print axioms stationary
#print axioms input
#print axioms sample_tag
#print axioms quiet
end LangtonsAnt.Pigment.Beacon
