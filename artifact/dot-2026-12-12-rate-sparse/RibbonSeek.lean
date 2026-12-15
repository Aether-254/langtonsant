import RibbonSquare

/-!
# Compact exploration up to column two

The exact coordinate origin in the square is (16,16). A visit
to the target column x=2 therefore means the coordinate is 18.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon.Probe
open Entry

def goX (x : Nat) (d : Direction) :=
  match d with
  | .east => Nat.add x 1
  | .west => Nat.sub x 1
  | _ => x

def goY (y : Nat) (d : Direction) :=
  match d with
  | .north => Nat.add y 1
  | .south => Nat.sub y 1
  | _ => y

def seek (x y : Nat) (d : Direction) (v b : Nat) : Nat → Bool
  | 0 => Nat.ble x 17
  | k+1 =>
    bif Nat.ble 18 x then Nat.beq k 15
    else bif Nat.ble (Nat.add x (Nat.div (Nat.add k 2) 2)) 17 then true
    else
      let i := ix x y
      let next := fun c =>
        let e := turn c d
        seek (goX x e) (goY y e) e (paint v i true) (paint b i (!c)) k
      bif (Nat.ble 16 x || bit v i) then next (bit b i) else next false && next true

def audit (l : List Bool) :=
  let t := Trace.origin.walk l
  seek (ux t.p) (uy t.p) t.d (initWord true t.u) (initWord false t.u) 26 &&
    !continuity t (uniqueTen++uniqueTen)

variable {x y k n v b : Nat} {s : State}

theorem xnext (p : Point) (hp : grid p) (d : Direction) :
    goX (ux p) d=ux (move p d) := by
  unfold grid at hp
  cases d <;> simp only [goX,ux,move,Nat.add_eq,Nat.sub_eq] <;> omega

theorem ynext (p : Point) (hp : grid p) (d : Direction) :
    goY (uy p) d=uy (move p d) := by
  unfold grid at hp
  cases d <;> simp only [goY,uy,move,Nat.add_eq,Nat.sub_eq] <;> omega

theorem seek_sound (h : Fits s v b)
    (hg : ∀ i≤n, grid (run s i).pos)
    (hc : seek (ux s.pos) (uy s.pos) s.dir v b k=true)
    (hk : n≤k) (hl : ∀ i<n, (run s i).pos.1≤1) (hn : 1<(run s n).pos.1) :
    k=n+16 := by
  induction k generalizing s n v b with
  | zero =>
    rw [show n=0 by omega,run_zero] at hn
    rw [seek,Nat.ble_eq,ux] at hc
    omega
  | succ k ih =>
    rw [seek] at hc
    have hp : grid s.pos := hg 0 (by omega)
    cases n with
    | zero =>
      rw [run_zero] at hn
      rw [Nat.ble_eq.mpr (by unfold ux;omega : 18≤ux s.pos),Bool.cond_true,Nat.beq_eq] at hc
      omega
    | succ n =>
      have he : Nat.ble 18 (ux s.pos)=false := by
        have hx := hl 0 (by omega)
        rw [run_zero] at hx
        rw [Bool.eq_false_iff,Ne,Nat.ble_eq,ux]
        omega
      have hu : Nat.ble (Nat.add (ux s.pos) (Nat.div (Nat.add k 2) 2)) 17=false := by
        have hx := Entry.travel s (n+1)
        change Nat.ble (ux s.pos+(k+2)/2) 17=false
        rw [Bool.eq_false_iff,Ne,Nat.ble_eq,ux]
        omega
      rw [he,Bool.cond_false,hu,Bool.cond_false] at hc
      let next := fun c => seek (goX (ux s.pos) (turn c s.dir)) (goY (uy s.pos) (turn c s.dir))
        (turn c s.dir) (paint v (index s.pos) true) (paint b (index s.pos) (!c)) k
      change (bif Nat.ble 16 (ux s.pos) || bit v (index s.pos) then
        next (bit b (index s.pos)) else next false && next true)=true at hc
      have ht : next (s.board s.pos)=true := by
        cases hx : Nat.ble 16 (ux s.pos) || bit v (index s.pos)
        · rw [hx,Bool.cond_false,Bool.and_eq_true] at hc
          cases s.board s.pos
          · exact hc.1
          exact hc.2
        rw [hx,Bool.cond_true] at hc
        rw [Bool.or_eq_true,Nat.ble_eq,ux] at hx
        rw [h s.pos hp (hx.imp_left (by intro;omega))]
        exact hc
      unfold next at ht
      rw [xnext _ hp,ynext _ hp] at ht
      rw [Nat.add_comm n 1,run_add] at hn
      have hh := ih (n:=n) (h.step hp) (by
        intro i hi
        change grid (run (run s 1) i).pos
        rw [←run_add]
        exact hg _ (by omega)) ht (by omega) (by
        intro i hi
        change (run (run s 1) i).pos.1≤1
        rw [←run_add]
        exact hl _ (by omega)) hn
      omega

end LangtonsAnt.FinitePassage.Span.Ribbon.Probe

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.xnext
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.ynext
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Probe.seek_sound
