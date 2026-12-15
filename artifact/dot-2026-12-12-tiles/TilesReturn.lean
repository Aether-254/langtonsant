import TilesCells

/-!
# Physical replay under an arbitrary remaining word

Each marker placed for a *later* tile lies strictly beyond the
entire current tile, even in the long collision case.
-/
namespace LangtonsAnt.Pigment.Tiles
set_option maxHeartbeats 0
variable {xs : List Bool} {b : Bool} {s : State} {n : Nat}

def mask (xs : List Bool) : Board := fun p => decide (p∈cells xs)
def rest (b : Bool) (xs : List Bool) : Board := fun p => mask xs (subPoint p (jump b))

def Ready (xs : List Bool) (s : State) : Prop :=
  AgreesBelow 0 s (perturb (mask xs) highwaySeed.toState)

theorem split (b : Bool) (xs : List Bool) :
    perturb (mask (b::xs)) highwaySeed.toState =
      perturb (rest b xs) (base b).toState := by
  cases b
  · have e : mask (false::xs)=rest false xs := by
      funext p; simp [mask,rest,member]
    rw [e];rfl
  rw [show (base true).toState=flipCell highwaySeed.toState port from
    highwaySeed.toState_flip port]
  have h (t : State) : perturb (mask (true::xs)) t=perturb (rest true xs) (flipCell t port) := by
    have e : (fun p => t.board p ^^ mask (true::xs) p) =
        fun p => flip t.board port p ^^ rest true xs p := by
      funext p
      by_cases q : p=port
      · subst p
        have r : rest true xs port=false := by simp [rest,mask,fresh]
        simp [mask,head,flip_same,r]
      simp [mask,rest,member,q]
    simp only [perturb,flipCell,e]
  exact h _

theorem Ready.prefix (h : Ready (b::xs) s) (d : Facts) (l : n≤delay b) :
    AgreesBelow 0 (run s n) (perturb (rest b xs) (run (base b).toState n)) := by
  unfold Ready at h
  rw [split] at h
  apply h.run_perturb
  · intro j hj
    exact (d.weighted b j (by omega)).2
  intro j hj
  unfold rest mask
  apply decide_eq_false
  intro m
  have a := (tail m).1
  have z := (d.weighted b j (by omega)).1
  omega

theorem Ready.position (h : Ready (b::xs) s) (d : Facts) (l : n≤delay b) :
    (run s n).pos=(run (base b).toState n).pos := (h.prefix d l).pos

theorem Ready.contact (h : Ready (true::xs) s) (d : Facts) :
    (run s 108).pos=port :=
  (h.position d (show 108≤delay true from by decide)).trans d.reached

theorem Ready.resume (h : Ready (b::xs) s) (d : Facts) :
    Ready xs (translate (undo b) (run s (delay b))) := by
  have w : weight (jump b)≤0 := by cases b <;> decide
  have e := ((h.prefix d (Nat.le_refl (delay b))).weaken w).trans
    ((d.entry b).perturb (rest b xs))
  have t := e.translate (undo b)
  have a : addPoint (undo b) (jump b)=(0,0) := by cases b <;> decide
  have m : (fun p => rest b xs (subPoint p (undo b)))=mask xs := by
    funext p
    have q : subPoint (subPoint p (undo b)) (jump b)=p := by
      cases b <;> apply Prod.ext <;> simp [subPoint,jump,undo] <;> omega
    simp only [rest,q]
  rw [perturb_translate,translate_add,a,translate_zero,m,←weight_addPoint] at t
  have zero : addPoint (jump b) (undo b)=(0,0) := by cases b <;> decide
  rw [zero] at t
  exact t

#print axioms Ready.prefix
#print axioms Ready.contact
#print axioms Ready.resume
end LangtonsAnt.Pigment.Tiles
