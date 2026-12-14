import ReadTimes

/-!
# Disjoint observation charges on rectangles

A list of changed cells can be added to the time bound of any
disjoint high-occupation region, including a restored rectangle.
-/
namespace LangtonsAnt.ReadClock.Quadrant
open DiagonalStrip

def column (x y : Int) (h : Nat) : List Point :=
  (List.range h).map (fun j : Nat => (x,y+j))

def block (p : Point) : Nat → Nat → List Point
  | 0,_ => []
  | w+1,h => column (p.1+w) p.2 h ++ block p w h

theorem column_spec {x y : Int} {h : Nat} {q : Point} :
    q ∈ column x y h → q.1=x ∧ y ≤ q.2 ∧ q.2 < y+h := by
  intro hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rw [List.mem_range] at hj
  exact ⟨rfl,by simp <;> omega⟩

theorem block_spec {p q : Point} {w h : Nat} :
    q ∈ block p w h → p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧
      q.1 < p.1+w ∧ q.2 < p.2+h := by
  induction w with
  | zero => simp [block]
  | succ w ih =>
    rw [block,List.mem_append]
    rintro (hb|hb)
    · have := column_spec hb
      omega
    · have := ih hb
      omega

theorem block_size (p : Point) (w h : Nat) :
    (block p w h).Nodup ∧ (block p w h).length = w*h := by
  induction w with
  | zero => simp [block]
  | succ w ih =>
    rw [block]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨?_,ih.1,?_⟩
      · unfold column
        refine List.Pairwise.map _ ?_ (show List.Pairwise (· ≠ ·) (List.range h) from List.nodup_range)
        intro i j he h
        have hh : (p.2 + i : Int) = p.2 + j := congrArg Prod.snd h
        omega
      · intro a ha b hb he
        subst b
        have := column_spec ha
        have := block_spec hb
        omega
    · simp [column,ih.2,Nat.succ_mul,Nat.add_comm]

theorem changed_visit (s : State) (p : Point) (n : Nat)
    (hc : s.board p ≠ (run s n).board p) :
    1 ≤ (visitTimes s p n).length := by
  induction n with
  | zero => exact False.elim (hc rfl)
  | succ n ih =>
    by_cases he : (run s n).pos = p
    · simp [visitTimes,List.range_succ,he]
    · rw [run_succ] at hc
      change s.board p ≠ flip (run s n).board (run s n).pos p at hc
      rw [flip_other _ (Ne.symm he)] at hc
      simpa [visitTimes,List.range_succ,he] using ih hc

theorem charge_list {s : State} {n : Nat} {ps : List Point} {k : Nat}
    (hp : ∀ q ∈ ps, k ≤ (visitTimes s q n).length) :
    k*ps.length ≤ (ps.map fun q => (visitTimes s q n).length).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hh := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
    have := hp p (by simp)
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

theorem charge_both {s : State} {n : Nat} {ps ys : List Point} {k : Nat}
    (hp : ∀ q ∈ ps, k ≤ (visitTimes s q n).length ∧ s.board q = (run s n).board q)
    (hu : ps.Nodup) (hy : ys.Nodup) (hc : ∀ q ∈ ys, s.board q ≠ (run s n).board q) :
    k*ps.length + ys.length ≤ n := by
  have hd : (ps++ys).Nodup := List.nodup_append.mpr ⟨hu,hy,by
    intro q hq r hr he
    subst r
    exact hc q hr (hp q hq).2⟩
  have h := probe_bound s n hd
  rw [List.map_append,List.sum_append] at h
  have ha := charge_list (s := s) (n := n) (ps := ps) (k := k) (fun q hq => (hp q hq).1)
  have hb := charge_list (s := s) (n := n) (ps := ys) (k := 1)
    (fun q hq => changed_visit s q n (hc q hq))
  omega

end LangtonsAnt.ReadClock.Quadrant
