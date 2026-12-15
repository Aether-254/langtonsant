import MeterPrefix
import FuseExtremal

/-!
# An extra initial black site can defeat any finite read test

Place one additional black cell beyond both the minimum mask and the
observed part of the reference trajectory. The cell is eventually
queried, spoiling immediate periodicity. Nothing here rules out a
later transient followed by a standard highway.
-/
namespace LangtonsAnt.Pigment.Meter
open Dial Fuse Seal
set_option maxHeartbeats 0
variable {i : Fin 104} {s : State} {n : Nat}

theorem pinned (p : Periodic s) (a : Window s i n) (l : 104≤n) : Signal s i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k<104
    · exact a k (by omega)
    have e := p (k-104)
    rw [show k-104+104=k by omega] at e
    rw [e,ih (k-104) (by omega)]
    unfold hue certifiedColor
    rw [show (i.val+(k-104)+2)%104=(i.val+k+2)%104 by omega]

theorem farther (i : Fin 104) (ps : List Point) :
    ∃ p, Zone i.val p ∧ p∉ps := by
  let x := max 0 (Frame.peak ps)+9
  let p : Point := (x,-x-2)
  refine ⟨p,Or.inr ?_,?_⟩
  · have y : weight p-(-2)=0 := by unfold weight p;simp only;omega
    unfold Fourteen.SeedLive
    rw [y]
    have lim : Fourteen.seedStart (0 : Int).toNat≤6 := puppet_table.2.2 ⟨0,by decide⟩
    simp only [weight,p,x];omega
  intro m
  have k := Frame.le_peak m
  simp only [p,x] at k
  omega

theorem extension (i : Fin 104) (n : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=(mask i).length+1 ∧
      Window f.toState i n ∧ ¬Periodic f.toState := by
  let future := (List.range (n+104)).map fun k => (run (face i) k).pos
  obtain ⟨p,z,m⟩ := farther i (mask i++future)
  have off : p∉mask i := fun e => m (List.mem_append_left _ e)
  let f := shape i (p::mask i)
  have window : Window f.toState i (n+104) := by
    apply (phase_prefix (i:=i) (b:=black (p::mask i)) (n:=n+104)).mpr
    intro k l
    have e : (run (face i) k).pos≠p := by
      intro eq
      exact m (List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_range.mpr l,eq⟩))
    have a := base_color (zone_visited i k)
    rw [←a]
    simp [black,Base,e]
  refine ⟨f,List.nodup_cons.mpr ⟨off,rewind_nodup _⟩,rfl,window.shorten (by omega),?_⟩
  intro period
  obtain ⟨k,_,diff⟩ := from_one_more z off
  exact diff (pinned period window (by omega) k)

theorem twelve (n : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=12 ∧
      Window f.toState 12 n ∧ ¬Periodic f.toState := by
  obtain ⟨f,x,l,w,t⟩ := extension 12 n
  rw [(cardinal 12).2.2.1.mpr (Or.inl rfl)] at l
  exact ⟨f,x,l,w,t⟩

#print axioms pinned
#print axioms farther
#print axioms extension
#print axioms twelve
end LangtonsAnt.Pigment.Meter
