import BilateralWord
import EntranceChecker

/-!
# A 30-cell state with exactly 28 shared reads

At the other end of the common window, applying the exact reversal
recovers the same full board and pose after a half turn about
(3/2,3). Only one future therefore needs a numerical check. After
263 moves it agrees with the certified guide on the entire required
half-plane. The intervening 263 colors are checked directly.
-/
namespace LangtonsAnt.Bilateral
open TimeReversal Onset

def twin : FiniteState :=
  ⟨[(-2,2),(-2,3),(-2,6),(-1,1),(-1,4),(-1,5),(-1,6),(0,2),(0,6),
    (1,-1),(1,1),(1,5),(1,7),(2,-1),(2,2),(2,3),(2,4),(2,5),(2,7),
    (3,0),(3,4),(3,5),(3,6),(4,0),(4,1),(4,2),(4,5),(5,0),(5,3),(5,4)],
    (0,0),.west⟩

def reverseF (r : FiniteState) : FiniteState :=
  ⟨toggleCells r.black r.pos,r.pos,oppositeC (turn (decide (r.pos ∈ r.black)) r.dir)⟩

theorem reverseF_correct (r : FiniteState) :
    (reverseF r).toState=reverseC r.toState := by
  have he : (fun q => decide (q ∈ toggleCells r.black r.pos))=
      flip (fun q => decide (q ∈ r.black)) r.pos := by
    funext q
    exact toggleCells_board _ _ _
  exact congrArg (fun B : Board => State.mk B r.pos
    (oppositeC (turn (decide (r.pos ∈ r.black)) r.dir))) he

def Same (a b : FiniteState) :=
  a.pos=b.pos ∧ a.dir=b.dir ∧ (∀ p ∈ a.black, p ∈ b.black) ∧ (∀ p ∈ b.black, p ∈ a.black)

instance (a b : FiniteState) : Decidable (Same a b) := by unfold Same;infer_instance

theorem same_state {a b : FiniteState} (h : Same a b) : a.toState=b.toState := by
  obtain ⟨hp,hd,hx,hy⟩ := h
  have hc : (fun p => decide (p ∈ a.black))=(fun p => decide (p ∈ b.black)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    exact ⟨hx p,hy p⟩
  unfold FiniteState.toState
  rw [hc,hp,hd]

def crest := (List.range 263).map fun j => certifiedColor (49+j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem closed :
    twin.black.Nodup ∧ twin.black.length=30 ∧
    Same (reverseF (twin.run 27)) ((twin.rotate .south).translate (3,6)) ∧
    checkTrace twin crest=true ∧
    checkAgreement (-3) (twin.run 263) (highwaySeed.translate (-5,2))=true ∧
    (run guide 49).pos=(-1,-8) ∧ (run guide 49).dir=.west := by decide +kernel

theorem reflection :
    reverseC (run twin.toState 27)=pose .south (3,6) twin.toState := by
  have h := same_state closed.2.2.1
  rw [reverseF_correct,FiniteState.toState_run,FiniteState.toState_translate,
    FiniteState.toState_rotate] at h
  exact h

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2500000 in
theorem direct_cycle : Cycle twin.toState 49 := by
  intro k
  by_cases h : k<263
  · have h' : k<crest.length := by simpa [crest] using h
    rw [checkTrace_sound closed.2.2.2.1 k h',List.getElem?_eq_getElem h']
    simp [crest]
  · have ha := checkAgreement_sound closed.2.2.2.2.1
    rw [FiniteState.toState_run,FiniteState.toState_translate] at ha
    rw [show (-3:Int)=0+weight (-5,2) by decide] at ha
    have hr := (highwaySeed_certificate.translate (-5,2)).reads_of_matches ha (k-263)
    rw [read_after,translate_readColor,highwaySeed_exact_reads,show 263+(k-263)=k by omega] at hr
    rw [hr]
    unfold certifiedColor
    rw [show ((k-263)%104)%104=(49+k)%104 by omega]

theorem shared_highway {s r : State} {v : Point}
    (hm : ∀ j, (run s j).pos=(run r j).pos ∧ (run s j).dir=(run r j).dir)
    (h : HighwayFrom r 0 104 v) : HighwayFrom s 0 104 v := by
  intro j _
  rw [(hm (j+104)).1,(hm (j+104)).2,(hm j).1,(hm j).2]
  exact h j (Nat.zero_le _)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2500000 in
theorem direct_highway : HighwayFrom twin.toState 0 104 (-2,-2) := by
  let r := translate (1,8) (run guide 49)
  have hk : HighwayFrom (run guide 49) 0 104 (-2,-2) := by
    intro j _
    simpa only [← run_add,← Nat.add_assoc] using guide_highway (49+j) (Nat.zero_le _)
  have hx : twin.toState.pos=r.pos := by
    change (0,0)=addPoint (1,8) (run guide 49).pos
    rw [closed.2.2.2.2.2.1]
    rfl
  have hd : twin.toState.dir=r.dir := by
    change Direction.west=(run guide 49).dir
    rw [closed.2.2.2.2.2.2]
  have hc : ∀ k, readColor twin.toState k=readColor r k := by
    intro k
    rw [direct_cycle k,show r=translate (1,8) (run guide 49) from rfl,
      translate_readColor,read_after]
    exact (highwaySeed_exact_reads _).symm
  refine shared_highway (r:=r) ?_ (hk.translate (1,8))
  intro j
  have hh := run_coupling hx hd hc j
  exact ⟨hh.1,hh.2.1⟩

theorem reflected_highway :
    HighwayFrom (reverseC (run twin.toState 27)) 0 104 (2,2) ∧
    Cycle (reverseC (run twin.toState 27)) 49 := by
  rw [reflection,pose]
  refine ⟨(direct_highway.rotate .south).translate (3,6),?_⟩
  intro j
  rw [translate_readColor,rotate_readColor,direct_cycle j]

theorem twin_overlap (n : Nat) (h : n≤27) : Overlap twin.toState n := by
  refine ⟨tail_of_cycle direct_highway direct_cycle (by decide),?_⟩
  have hx := run_reverseC_run twin.toState n (27-n)
  rw [show n+(27-n)=27 by omega] at hx
  rw [← hx]
  apply tail_of_cycle (i:=49+(27-n)) (v:=(2,2)) _ _ (by omega)
  · intro j _
    simpa only [← run_add,← Nat.add_assoc] using
      reflected_highway.1 (27-n+j) (Nat.zero_le _)
  · intro k
    rw [read_after,reflected_highway.2, Nat.add_assoc]

/-- n moves and n+1 reads. This is an exact iff for all n. -/
theorem attainable (n : Nat) :
    (∃ s : State, FiniteSupport s.board ∧ Overlap s n) ↔ n≤27 := by
  constructor
  · rintro ⟨_,_,h⟩
    exact upper h
  · exact fun h => ⟨twin.toState,twin.finiteSupport,twin_overlap n h⟩

end LangtonsAnt.Bilateral
