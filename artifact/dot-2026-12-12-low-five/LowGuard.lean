import LowDirections

/-!
# A black obstacle at a corner of the blank highway cannot be contained

The certified blank turn word supplies the poses and running coordinate
minima for two periods. At each phase in the second period, either that
pose is not a simultaneous southwest record, or taking the black turn
leaves the southwest corner to the outside. Translation then handles all
later times. The final box statement is independent of the initial pose.
-/
namespace LangtonsAnt.LowBlack

def NorthEast (p q : Point) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def blackNext (u : State) : Point := move u.pos (turn true u.dir)

structure Probe where
  pos : Point
  dir : Direction
  low : Point

def probe : Nat → Probe
  | 0 => ⟨(-56,-30),.north,(-56,-30)⟩
  | i+1 =>
    let a := probe i
    let d := turn (certifiedColor i) a.dir
    let p := move a.pos d
    ⟨p,d,(min a.low.1 p.1,min a.low.2 p.2)⟩

theorem probe_correct (i : Nat) :
    (run blank (12080+i)).pos = (probe i).pos ∧
    (run blank (12080+i)).dir = (probe i).dir := by
  induction i with
  | zero => exact ⟨blank_entry.pos,blank_entry.dir⟩
  | succ i ih =>
    have hc := (blank_standard.2 i).trans (standardColor_eq_certifiedColor i)
    rw [← Nat.add_assoc,run_succ]
    unfold readColor at hc
    rw [ih.1] at hc
    simp only [step,probe,hc,ih.1,ih.2,and_self]

theorem probe_min {i : Nat} {p : Point}
    (h : ∀ j ≤ i, NorthEast p (run blank (12080+j)).pos) : NorthEast p (probe i).low := by
  induction i with
  | zero =>
    have ht := h 0 (Nat.le_refl _)
    rw [(probe_correct _).1] at ht
    exact ht
  | succ i ih =>
    have h₀ := ih (fun j hj => h j (by omega))
    have h₁ := h (i+1) (Nat.le_refl _)
    rw [(probe_correct _).1] at h₁
    rw [probe] at h₁ ⊢
    simp only [NorthEast] at h₀ h₁ ⊢
    omega

def Probe.safe (u : Probe) : Bool :=
  let q := move u.pos (turn true u.dir)
  decide (u.low.1 < u.pos.1 ∨ u.low.2 < u.pos.2 ∨ q.1 < u.pos.1 ∨ q.2 < u.pos.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem guard_check : ∀ j : Fin 104, (probe (104+j.val)).safe = true := by
  decide +kernel

theorem guard_base {i : Nat} (hi : 12184 ≤ i) (hu : i < 12288)
    (hm : ∀ j, 12080 ≤ j → j ≤ i → NorthEast (run blank i).pos (run blank j).pos) :
    ¬ NorthEast (run blank i).pos (blackNext (run blank i)) := by
  obtain ⟨a,rfl⟩ : ∃ a, i = 12080 + (104+a) := ⟨i-12184,by omega⟩
  have hc := guard_check ⟨a,by omega⟩
  have hl := probe_min (i := 104+a) (p := (run blank (12080+(104+a))).pos)
    (fun j hj => hm _ (by omega) (by omega))
  obtain ⟨hx,hd⟩ := probe_correct (104+a)
  unfold blackNext
  rw [hx,hd]
  rw [hx] at hl
  simp only [Probe.safe,decide_eq_true_eq] at hc
  unfold NorthEast at hl ⊢
  omega

theorem guard_tail {i : Nat} (hi : 12184 ≤ i)
    (hm : ∀ j, 12080 ≤ j → j ≤ i → NorthEast (run blank i).pos (run blank j).pos) :
    ¬ NorthEast (run blank i).pos (blackNext (run blank i)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hu : i < 12288
    · exact guard_base hi hu hm
    obtain ⟨a,rfl⟩ : ∃ a, i = a+104 := ⟨i-104,by omega⟩
    obtain ⟨hp,hd⟩ := blank_highway a (by omega)
    have ha : ∀ j, 12080 ≤ j → j ≤ a → NorthEast (run blank a).pos (run blank j).pos := by
      intro j hj he
      have ht := hm (j+104) (by omega) (by omega)
      rw [hp,(blank_highway j hj).1] at ht
      simp only [NorthEast] at ht ⊢
      omega
    have hs := ih a (by omega) (by omega) ha
    have he : (run blank (a+104)).pos = addPoint (-2,-2) (run blank a).pos := by
      rw [hp]
      apply Prod.ext <;> simp only [addPoint] <;> omega
    unfold blackNext at hs ⊢
    rw [he,hd,move_addPoint]
    simp only [NorthEast,addPoint] at hs ⊢
    omega

def AxisBox (x y z : Int) : Prop := (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x)

def Box (p q z : Point) : Prop := AxisBox p.1 q.1 z.1 ∧ AxisBox p.2 q.2 z.2

theorem guard_box {i : Nat} (hi : 12184 ≤ i) {q : Point}
    (hb : ∀ j ≤ i, Box (run blank i).pos q (run blank j).pos) :
    ¬ Box (run blank i).pos q (blackNext (run blank i)) := by
  have hp := (blank_highway (i-104) (by omega)).1
  rw [show i-104+104 = i by omega] at hp
  have hx := hb (i-104) (by omega)
  have hn : ∀ z, Box (run blank i).pos q z → NorthEast (run blank i).pos z := by
    intro z hz
    simp only [Box,AxisBox,NorthEast] at hx hz ⊢
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    simp only at h₁ h₂
    omega
  exact fun h => guard_tail hi (fun j _ hj => hn _ (hb j hj)) (hn _ h)

def place (d : Direction) (p z : Point) := addPoint p (rotatePoint d z)

theorem box_place (d : Direction) (p a b z : Point) :
    Box (place d p a) (place d p b) (place d p z) ↔ Box a b z := by
  cases d <;> simp only [Box,AxisBox,place,addPoint,rotatePoint] <;> omega

theorem white_guard (p : Point) (d : Direction) {i : Nat} (hi : 12184 ≤ i) {q : Point}
    (hb : ∀ j ≤ i, Box (run (whiteAt p d) i).pos q (run (whiteAt p d) j).pos) :
    ¬ Box (run (whiteAt p d) i).pos q (blackNext (run (whiteAt p d) i)) := by
  let w := rotatePoint (inverseRotation d) (subPoint q p)
  have hw : place d p w = q := by simp [place,w]
  have he : whiteAt p d = pose d p blank := by
    simp [whiteAt,pose,translate,rotateState,blank]
  have hs (j : Nat) : (run (whiteAt p d) j).pos = place d p (run blank j).pos := by
    rw [he,pose_run];rfl
  have ht : blackNext (run (whiteAt p d) i) = place d p (blackNext (run blank i)) := by
    rw [he,pose_run]
    simp only [blackNext,place,pose,rotateState,translate,rotatePoint_move,rotateDir_turn,
      move_addPoint]
  have hx (j : Nat) (hj : j ≤ i) : Box (run blank i).pos w (run blank j).pos := by
    apply (box_place d p _ _ _).mp
    rw [← hs,hw,← hs]
    exact hb j hj
  rw [hs,← hw,ht,box_place]
  exact guard_box hi hx

end LangtonsAnt.LowBlack
