import SignWallMax
import SignWallTickets

/-!
# A finite rectangle controlling all returning intervals

A, B are inclusive coordinate ranges. The counted rectangle
adds P/2 sites on each side, not P on each side. Both endpoints
of the time interval are included in the count.
-/

namespace LangtonsAnt.SignTrace.Wall

structure Rect where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int

def Rect.Has (B : Rect) (p : Point) :=
  B.x0≤p.1 ∧ p.1≤B.x1 ∧ B.y0≤p.2 ∧ p.2≤B.y1

def Rect.Covers (B : Rect) (X : List Point) := ∀ p∈X, B.Has p

def Rect.pad (B : Rect) (P : Nat) : Rect :=
  ⟨B.x0-↑(P/2),B.x1+↑(P/2),B.y0-↑(P/2),B.y1+↑(P/2)⟩

def Rect.width (B : Rect) := (B.x1-B.x0+1).toNat

def Rect.height (B : Rect) := (B.y1-B.y0+1).toNat

def Rect.grid (B : Rect) : List Point :=
  (List.range B.width).flatMap fun i =>
    (List.range B.height).map fun (j : Nat) => (B.x0+(i:Nat),B.y0+j)

def Rect.area (B : Rect) (P : Nat) := (B.width+P)*(B.height+P)

variable {s : State} {X : List Point} {T P a b i : Nat} {B : Rect} {p : Point}

theorem grid_mem (hp : B.Has p) : p∈B.grid := by
  unfold Rect.Has at hp
  refine List.mem_flatMap.mpr ⟨(p.1-B.x0).toNat, List.mem_range.mpr ?_,
    List.mem_map.mpr ⟨(p.2-B.y0).toNat,List.mem_range.mpr ?_,?_⟩⟩
  · unfold Rect.width
    omega
  · unfold Rect.height
    omega
  apply Prod.ext <;> dsimp only <;> omega

theorem grid_length (B : Rect) : B.grid.length=B.width*B.height := by
  suffices hh : ∀ D : List Nat, (D.flatMap fun i =>
      (List.range B.height).map fun (j : Nat) => (B.x0+(i:Nat),B.y0+j)).length=D.length*B.height by
    simpa only [Rect.grid,List.length_range] using hh (List.range B.width)
  intro D
  induction D with
  | nil => simp
  | cons u D ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem size (h : Driven s X T P) (hp : B.Has p) :
    (B.pad P).grid.length=B.area P := by
  have he := parity h
  unfold Rect.Has at hp
  rw [grid_length,Rect.area]
  congr 1
  · simp only [Rect.pad,Rect.width]
    omega
  simp only [Rect.pad,Rect.height]
  omega

theorem control (h : Driven s X T P) (ha : T≤a) (hx : B.Covers X)
    (hl : B.Has (run s a).pos) (hr : B.Has (run s b).pos)
    (hi : a≤i) (hb : i≤b) : (B.pad P).Has (run s i).pos := by
  have west := maximum (x:=true) (plus:=false) (L:=-B.x0) h ha
    (fun p hp => Int.neg_le_neg (hx p hp).1)
    (Int.neg_le_neg hl.1) (Int.neg_le_neg hr.1) hi hb
  have south := maximum (x:=false) (plus:=false) (L:=-B.y0) h ha
    (fun p hp => Int.neg_le_neg (hx p hp).2.2.1)
    (Int.neg_le_neg hl.2.2.1) (Int.neg_le_neg hr.2.2.1) hi hb
  have east := maximum (x:=true) (plus:=true) (L:=B.x1) h ha
    (fun p hp => (hx p hp).2.1) hl.2.1 hr.2.1 hi hb
  have north := maximum (x:=false) (plus:=true) (L:=B.y1) h ha
    (fun p hp => (hx p hp).2.2.2) hl.2.2.2 hr.2.2.2 hi hb
  simp [level,axis] at west south east north
  simp only [Rect.pad,Rect.Has]
  omega

end LangtonsAnt.SignTrace.Wall
