import NotchLargeSound
import NotchLargePhase

/-! ## From a successful launch to the stencil escape lemma -/
namespace LangtonsAnt.LowBlack.WideNotch

def Certified : Prop := ∀ c, Corner c → launch (xi c) (yi c) = true

private def stencil : List Point → Nat
  | [] => 0
  | p::ps => if Inside p then 2^addr p ||| stencil ps else stencil ps

private def sample : FiniteState := (highwaySeed.translate (22,26)).run 832

private theorem chain (s : FiniteState) (m n : Nat) :
    s.run (m+n) = (s.run m).run n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg FiniteState.step ih

private def checkpoint1 : FiniteState :=
  ⟨[(18,21),(19,21),(19,22),(18,22),(17,22),(16,22),(16,21),(18,20),(18,19),
    (19,19),(20,22),(21,22),(21,21),(20,20),(20,19),(20,18),(20,17),(21,17),
    (19,17),(19,16),(20,16),(19,18),(18,17),(17,19),(17,18),(18,23),(17,23),
    (19,23),(21,24),(18,24),(22,24),(23,24),(23,23),(22,20),(22,19),(23,19),
    (22,18),(20,25),(19,25),(21,25),(24,22),(24,20),(25,21),(26,22),(21,27),
    (20,26),(24,21)],(18,22),.north⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem part1 : (highwaySeed.translate (22,26)).run 208 = checkpoint1 := by decide +kernel

private def checkpoint2 : FiniteState :=
  ⟨[(14,17),(15,17),(15,18),(14,18),(13,18),(12,18),(12,17),(14,16),(14,15),
    (15,15),(16,18),(17,18),(17,17),(16,16),(16,15),(16,14),(16,13),(17,13),
    (15,13),(15,12),(16,12),(15,14),(14,13),(13,15),(13,14),(14,19),(13,19),
    (15,19),(17,20),(14,20),(18,20),(19,20),(19,19),(18,16),(18,15),(19,15),
    (18,14),(16,21),(15,21),(17,21),(19,22),(16,22),(20,22),(21,22),(21,21),
    (20,18),(20,17),(21,17),(20,16),(18,23),(17,23),(19,23),(21,24),(18,24),
    (22,24),(23,24),(23,23),(22,20),(22,19),(23,19),(22,18),(20,25),(19,25),
    (21,25),(24,22),(24,20),(25,21),(26,22),(21,27),(20,26),(24,21)],(14,18),.north⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem part2 : checkpoint1.run 208 = checkpoint2 := by decide +kernel

private def checkpoint3 : FiniteState :=
  ⟨[(10,13),(11,13),(11,14),(10,14),(9,14),(8,14),(8,13),(10,12),(10,11),
    (11,11),(12,14),(13,14),(13,13),(12,12),(12,11),(12,10),(12,9),(13,9),
    (11,9),(11,8),(12,8),(11,10),(10,9),(9,11),(9,10),(10,15),(9,15),
    (11,15),(13,16),(10,16),(14,16),(15,16),(15,15),(14,12),(14,11),(15,11),
    (14,10),(12,17),(11,17),(13,17),(15,18),(12,18),(16,18),(17,18),(17,17),
    (16,14),(16,13),(17,13),(16,12),(14,19),(13,19),(15,19),(17,20),(14,20),
    (18,20),(19,20),(19,19),(18,16),(18,15),(19,15),(18,14),(16,21),(15,21),
    (17,21),(19,22),(16,22),(20,22),(21,22),(21,21),(20,18),(20,17),(21,17),
    (20,16),(18,23),(17,23),(19,23),(21,24),(18,24),(22,24),(23,24),(23,23),
    (22,20),(22,19),(23,19),(22,18),(20,25),(19,25),(21,25),(24,22),(24,20),
    (25,21),(26,22),(21,27),(20,26),(24,21)],(10,14),.north⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem part3 : checkpoint2.run 208 = checkpoint3 := by decide +kernel

private def checkpoint4 : FiniteState :=
  ⟨[(6,9),(7,9),(7,10),(6,10),(5,10),(4,10),(4,9),(6,8),(6,7),
    (7,7),(8,10),(9,10),(9,9),(8,8),(8,7),(8,6),(8,5),(9,5),
    (7,5),(7,4),(8,4),(7,6),(6,5),(5,7),(5,6),(6,11),(5,11),
    (7,11),(9,12),(6,12),(10,12),(11,12),(11,11),(10,8),(10,7),(11,7),
    (10,6),(8,13),(7,13),(9,13),(11,14),(8,14),(12,14),(13,14),(13,13),
    (12,10),(12,9),(13,9),(12,8),(10,15),(9,15),(11,15),(13,16),(10,16),
    (14,16),(15,16),(15,15),(14,12),(14,11),(15,11),(14,10),(12,17),(11,17),
    (13,17),(15,18),(12,18),(16,18),(17,18),(17,17),(16,14),(16,13),(17,13),
    (16,12),(14,19),(13,19),(15,19),(17,20),(14,20),(18,20),(19,20),(19,19),
    (18,16),(18,15),(19,15),(18,14),(16,21),(15,21),(17,21),(19,22),(16,22),
    (20,22),(21,22),(21,21),(20,18),(20,17),(21,17),(20,16),(18,23),(17,23),
    (19,23),(21,24),(18,24),(22,24),(23,24),(23,23),(22,20),(22,19),(23,19),
    (22,18),(20,25),(19,25),(21,25),(24,22),(24,20),(25,21),(26,22),(21,27),
    (20,26),(24,21)],(6,10),.north⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem part4 : checkpoint3.run 208 = checkpoint4 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
private theorem stencil_check : stencil sample.black = sampleMask := by
  unfold sample
  rw [show 832 = 208+624 by rfl,chain,part1]
  rw [show 624 = 208+416 by rfl,chain,part2]
  rw [show 416 = 208+208 by rfl,chain,part3]
  rw [part4]
  decide +kernel

private theorem addr_inj {p q : Point} (hp : Inside p) (hq : Inside q)
    (he : addr p = addr q) : p = q := by
  unfold addr xi yi at he
  unfold Inside at hp hq
  apply Prod.ext <;> omega

private theorem stencil_mem (ps : List Point) {p : Point} (hp : Inside p) :
    (stencil ps).testBit (addr p) = true ↔ p ∈ ps := by
  induction ps with
  | nil => simp [stencil]
  | cons q ps ih =>
    rw [stencil,List.mem_cons]
    by_cases hq : Inside q
    · rw [ite_eq_left hq,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
        decide_eq_true_eq,ih]
      constructor
      · rintro (h|h)
        · exact .inl (addr_inj hq hp h).symm
        · exact .inr h
      · rintro (rfl|h)
        · exact .inl rfl
        · exact .inr h
    · have hn : p ≠ q := fun h => hq (h ▸ hp)
      simp only [ite_eq_right hq,ih,hn,false_or]

theorem mask_exit (hc : Certified) {u : State} {c g : Point} (hp : Corner c)
    (hs : u.pos = (6,10)) (hd : u.dir = .north)
    (hu : ∀ p, Inside p → ¬ Possible (xi c) (yi c) (xi g) (yi g) p →
      u.board p = (run (translate (22,26) highwaySeed.toState) 832).board p) :
    ∃ t ≤ 2360, ¬ NorthEast c (run u t).pos := by
  have hv (p : Point) (hi : Inside p) (hn : ¬ Possible (xi c) (yi c) (xi g) (yi g) p) :
      u.board p = sampleMask.testBit (addr p) := by
    rw [hu p hi hn,← FiniteState.toState_translate,← FiniteState.toState_run,← stencil_check]
    change decide (p ∈ sample.black) = _
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,stencil_mem _ hi])
  obtain ⟨i,hi,he⟩ := exit (t := 2360)
    (by unfold xi;unfold Corner at hp;omega) (by unfold yi;unfold Corner at hp;omega)
    hv (by rw [hs,hd];exact hc c hp)
  exact ⟨i,hi,by unfold NorthEast;unfold xi yi at he;omega⟩

end LangtonsAnt.LowBlack.WideNotch
