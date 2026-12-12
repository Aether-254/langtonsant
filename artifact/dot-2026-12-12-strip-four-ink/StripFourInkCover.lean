import StripFourInkValue

/-!
# Four-column residence versus initial black cells

The argument counts only cells initially black in the four columns.
A list covering them may overcount or contain arbitrary extra cells.
No support condition elsewhere is needed.
-/

namespace LangtonsAnt.StripFour.Tariff.Ink
open Short (code)
open StripRow (view view_axis view_run point signed tint)

variable {X Y : Int} {s : State} {n H : Nat} {p : Bool} {cells : List Point}

def Cover (p : Bool) (X : Int) (s : State) (cells : List Point) : Prop :=
  ∀ x y : Int, X≤x → x≤X+3 → (p != s.board (x,y))=true → (x,y) ∈ cells

def mass (Y : Int) (cells : List Point) : Nat :=
  (cells.filter (fun q => decide (Y≤q.2))).length

def level (Y : Int) (cells : List Point) : Nat :=
  (cells.filter (fun q => decide (Y=q.2))).length

def reflected (cells : List Point) : List Point :=
  cells.map (fun q => (q.1,-q.2))

private theorem nodup_bound {l k : List Point} (hl : l.Nodup)
    (h : ∀ q, q∈l → q∈k) : l.length≤k.length := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have hm := h a (by simp)
    have hk := ih (k:=k.erase a) hl.2 (by
      intro q hq
      have he : q≠a := by intro e; subst q; exact hl.1 hq
      rw [List.mem_erase_of_ne he]
      exact h _ (by simp [hq]))
    have := List.length_pos_of_mem hm
    rw [List.length_erase_of_mem hm] at hk
    rw [List.length_cons]
    omega

theorem Cover.level_charge (hc : Cover p X s cells) (Y : Int) :
    charge p X Y s ≤ level Y cells := by
  let row : List Point := [(X,Y),(X+1,Y),(X+2,Y),(X+3,Y)]
  let paid := row.filter (fun q => p != s.board q)
  have hn : row.Nodup := by simp [row]; omega
  have hs : paid.Nodup := hn.sublist List.filter_sublist
  have he : paid.length=charge p X Y s := by
    simp only [charge,Row.read,count,paid,row,List.filter_cons,List.filter_nil]
    cases (p != s.board (X,Y)) <;> cases (p != s.board (X+1,Y)) <;>
      cases (p != s.board (X+2,Y)) <;> cases (p != s.board (X+3,Y)) <;> rfl
  rw [←he]
  apply nodup_bound hs
  rintro ⟨x,y⟩ h
  rw [List.mem_filter] at h ⊢
  have hh := h.1
  simp only [row,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at hh
  exact ⟨hc x y (by omega) (by omega) h.2,decide_eq_true (show Y=y by omega)⟩

theorem Cover.reflect (hc : Cover false X s cells) :
    Cover true X (view true true s) (reflected cells) := by
  intro x y h₀ h₁ hd
  have he : (false != s.board (x,-y))=true := by
    simpa [view,point,signed,tint] using hd
  exact List.mem_map.mpr ⟨(x,-y),hc x (-y) h₀ h₁ he,by simp⟩

theorem mass_step (Y : Int) (cells : List Point) :
    mass Y cells=level Y cells+mass (Y+1) cells := by
  induction cells with
  | nil => rfl
  | cons q cells ih =>
    unfold mass level at *
    simp only [List.filter_cons,decide_eq_true_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem mass_split (Y : Int) (cells : List Point) :
    cells.length=mass (1-Y) (reflected cells)+level Y cells+mass (Y+1) cells := by
  induction cells with
  | nil => rfl
  | cons q cells ih =>
    unfold mass level reflected at *
    simp only [List.map_cons,List.filter_cons,decide_eq_true_eq,List.length_cons]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem empty_top (p : Bool) (X Y : Int) (s : State) (n : Nat)
    (h : word X Y s n=[]) : top p X Y s n=42 := by
  unfold top score code
  rw [h]
  split <;> cases p <;> rfl

theorem side_time (hb : Band X s n) (hy : s.pos.2<Y) (hc : Cover p X s cells)
    (ht : ∀ j, j≤n → (run s j).pos.2<Y+(H:Int)) :
    above Y s n + top p X Y s n ≤ 42 + 30*mass Y cells := by
  induction H generalizing Y with
  | zero =>
    have he : ∀ j, j≤n → (run s j).pos.2<Y := by simpa using ht
    obtain ⟨hm,hw⟩ := above_empty X he
    rw [hm,empty_top p X Y s n hw]
    omega
  | succ H ih =>
    have he := ih (Y:=Y+1) (by omega) (fun j hj => by have := ht j hj; omega)
    have hr := row_value p hb hy
    have hc' := hc.level_charge Y
    rw [above_split,mass_step]
    omega

theorem reach (s : State) (i : Nat) : (run s i).pos.2 ≤ s.pos.2+(i:Int) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [run_succ]
    have := move_y (run s i)
    omega

theorem side (hb : Band X s n) (hc : Cover p X s cells) :
    above (s.pos.2+1) s n + top p X (s.pos.2+1) s n ≤ 42 + 30*mass (s.pos.2+1) cells := by
  apply side_time (H:=n) hb (by omega) hc
  intro j hj
  have := reach s j
  omega

theorem moves (hb : Band X s n) (hc : Cover false X s cells) :
    n≤30*cells.length+25 := by
  have hu := side hb hc
  have hl := side hb.flipY hc.reflect
  rw [show (view true true s).pos.2+1=1-s.pos.2 by change -s.pos.2+1=1-s.pos.2; omega,
    show top true X (1-s.pos.2) (view true true s) n=base false X s.pos.2 s n
      from top_opp false X s.pos.2 s n] at hl
  have ht := center_value false hb (Y:=s.pos.2) rfl
  have hm := hc.level_charge s.pos.2
  have hp := partition s.pos.2 s n
  have hs := mass_split s.pos.2 cells
  omega

end LangtonsAnt.StripFour.Tariff.Ink
