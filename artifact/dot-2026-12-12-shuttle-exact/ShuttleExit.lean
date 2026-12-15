import ShuttleRail
import ShuttleSeed
import ShuttleGate

/-!
# The terminating shuttle

Columns 0 through 4 carry the shuttle; the lower reserve continues
as the translated phase-80 ray. Outside the five columns the same
lower rows are installed, and all other cells are white. Nothing
outside the five columns is changed before the splice.
-/
namespace LangtonsAnt.Shuttle

def floorY (n : Nat) := -1-(stopRow n+1)

theorem floor_eq (n : Nat) : floorY n = -(2*(n:Int)+5) := by
  unfold floorY stopRow
  omega

def gateRay (n : Nat) : Ray := fun k i =>
  !((gate (floorY n)).board (cell true (stopRow n+1+k) i))

def white : Ray := fun _ => mask 0

def lower (n : Nat) : Ray := invert (mask 4 ▻ live n (gateRay n))

def upper (n : Nat) : Ray := live (n+1) white

def finish (n : Nat) : State :=
  ⟨fun p => if 0 ≤ p.1 ∧ p.1 ≤ 4 then paint (lower n) (upper n) p
            else if p.2 ≤ floorY n then (gate (floorY n)).board p else false,
    (2,0),.north⟩

theorem opening (n : Nat) : Ready 0 n (gateRay n) white (finish n) := by
  change Edge false 0 (lower n) (upper n) true 2 (finish n)
  refine ⟨rfl,rfl,?_,?_⟩
  · intro k i
    have hx : 0 ≤ (i.val:Int) ∧ (i.val:Int) ≤ 4 := by omega
    have hk : ¬ (k:Int) ≤ -1 := by omega
    have he : (-1-(-1-(k:Int))).toNat=k := by omega
    simp [finish,paint,cell,height,hx,hk,he,index_val]
  · intro k i
    have hx : 0 ≤ (i.val:Int) ∧ (i.val:Int) ≤ 4 := by omega
    simp [finish,paint,cell,height,hx,index_val]

theorem Walk.unchanged {s t : State} {n : Nat} (h : Walk s t n)
    {p : Point} (hx : ¬ (0≤p.1 ∧ p.1≤4)) : t.board p=s.board p := by
  have hc : ∀ k, k≤n → (run s k).board p=s.board p := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have h' := h.2 k (by omega)
      have hne : p ≠ (run s k).pos := by
        intro e
        rw [e] at hx
        exact hx h'
      change flip (run s k).board (run s k).pos p = _
      rw [flip_other _ hne]
      exact ih (by omega)
  rw [← h.1]
  exact hc _ (Nat.le_refl _)

theorem predecessor {n : Nat} {s : State} {a : Ray}
    (h : Edge true (stopRow n) a (mask 17 ▻ gateRay n) true 4 s) :
    s.dir=.south ∧ (step s).pos=(3,floorY n+1) ∧ (step s).dir=.west := by
  have hd : s.dir=.south := h.dir
  have hp : s.pos=cell true (stopRow n) 4 := h.pos
  have hb := h.above 0 (4:Port)
  rw [Int.ofNat_zero,Int.add_zero] at hb
  change s.board (cell true (stopRow n) 4) = false at hb
  refine ⟨hd,?_,?_⟩
  · change move s.pos (turn (s.board s.pos) s.dir)=_
    rw [hp,hb,hd]
    change ((4:Int)-1,-1-stopRow n) = (3,floorY n+1)
    apply Prod.ext <;> simp only [floorY] <;> omega
  · change turn (s.board s.pos) s.dir=_
    rw [hp,hb,hd]
    rfl

theorem gate_match {n k : Nat} {t : State} {a : Ray}
    (h : Edge true (stopRow n+1) a (gateRay n) true 3 t)
    (hw : Walk (finish n) t k) : Arrived (floorY n) t := by
  refine ⟨h.pos,h.dir,?_⟩
  intro p hy
  by_cases hx : 0≤p.1 ∧ p.1≤4
  · let i : Port := ⟨p.1.toNat,by omega⟩
    let l := (floorY n-p.2).toNat
    have he : cell true (stopRow n+1+l) i=p := by
      apply Prod.ext
      · change (p.1.toNat:Int)=p.1
        omega
      · change -1-(stopRow n+1+(l:Int))=p.2
        unfold l
        unfold floorY at hy ⊢
        omega
    have hm := h.above l i
    simp only [gateRay,he] at hm
    simpa using hm
  · rw [hw.unchanged hx]
    simp only [finish,ite_eq_right hx,ite_eq_left hy]

theorem enters (n : Nat) : Entry (finish n) (splitTime n) (floorY n) := by
  obtain ⟨s,a,hw,h⟩ := at_exit (opening n)
  obtain ⟨hd,hp,hd'⟩ := predecessor h
  obtain ⟨t,hw',h'⟩ := h.rise (j:=3) (r':=mask 9) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [hw.1,hd]
  · rw [run_succ,hw.1,hp]
  · rw [run_succ,hw.1,hd']
  · have he := hw.join hw'
    rw [he.1]
    exact gate_match h' he

end LangtonsAnt.Shuttle
