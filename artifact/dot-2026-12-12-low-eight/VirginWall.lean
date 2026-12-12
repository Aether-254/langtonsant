import VirginPatch

/-!
# The two outermost columns after an excursion into a white half-plane

Endpoint differences confine the trace. Thus, when the penultimate
column is completely restored, the patch certificate applies to the
highest remaining mark on the outer column.
-/
namespace LangtonsAnt.VirginCorner
open BoardTrace TraceHull

structure Wall (s : State) (n : Nat) (X : Int) : Prop where
  start : s.pos.1 < X-1
  stop : (run s n).pos.1 < X-1
  fresh : ∀ q : Point, X-1 ≤ q.1 → s.board q = false
  outer : ∀ q : Point, (run s n).board q = true → q.1 ≤ X
  gap : ∀ q : Point, q.1 = X-1 → (run s n).board q = false

namespace Wall
variable {s : State} {n : Nat} {X Y : Int} (h : Wall s n X)
include h

theorem roof (hy : ∀ p : Point, p.1 = X → (run s n).board p = true → p.2 ≤ Y)
    (i : Nat) (hi : i ≤ n) (hx : X-1 ≤ (run s i).pos.1) :
    (run s i).pos.1 ≤ X ∧ (run s i).pos.2 ≤ Y := by
  obtain ⟨j,_,ha,hb,hm⟩ := northeast s n i hi
  rcases hm with he | he | he
  · rw [he] at ha;have := h.start;omega
  · rw [he] at ha;have := h.stop;omega
  · rw [h.fresh _ (by omega)] at he
    have hh : (run s n).board (run s j).pos = true :=
      by cases hq : (run s n).board (run s j).pos <;> simp [hq] at he ⊢
    have hl := h.outer _ hh
    have hg : (run s j).pos.1 ≠ X-1 := by
      intro he
      rw [h.gap _ he] at hh;contradiction
    have := hy _ (by omega) hh
    omega

theorem top_pair (hp : (run s n).board (X,Y) = true)
    (hy : ∀ p : Point, p.1 = X → (run s n).board p = true → p.2 ≤ Y) :
    (run s n).board (X,Y-2) = true ∧ (run s n).board (X,Y-1) = false := by
  let v : Point := (1-X,2-Y)
  have hl (i : Nat) (hi : i ≤ n) : Legal (run (translate v s) i).pos := by
    rw [translate_run]
    simp only [Legal,translate,addPoint,v]
    by_cases hm : X-1 ≤ (run s i).pos.1
    · have := h.roof hy i hi hm;omega
    · omega
  have hs : (translate v s).pos.1 < 0 := by
    have := h.start
    simp only [translate,addPoint,v];omega
  have ht : (run (translate v s) n).pos.1 < 0 := by
    have := h.stop
    rw [translate_run];simp only [translate,addPoint,v];omega
  have hi (p : Point) (he : Inside p) : (translate v s).board p = false := by
    apply h.fresh
    unfold Inside at he
    simp only [subPoint,v];omega
  have hc (y : Int) (_ : 0 ≤ y) (_ : y ≤ 2) :
      (run (translate v s) n).board (0,y) = false := by
    rw [translate_run];apply h.gap
    simp only [subPoint,v];omega
  have he : (run (translate v s) n).board (1,2) = true := by
    rw [translate_run]
    change (run s n).board (subPoint (1,2) v) = true
    rw [show subPoint (1,2) v = (X,Y) by
      apply Prod.ext <;> simp only [subPoint,v] <;> omega]
    exact hp
  have hb := base_patch _ _ hs ht hi hl hc he
  rw [translate_run] at hb
  simp only [translate] at hb
  rwa [show subPoint (1,0) v = (X,Y-2) by apply Prod.ext <;> simp only [subPoint,v] <;> omega,
    show subPoint (1,1) v = (X,Y-1) by apply Prod.ext <;> simp only [subPoint,v] <;> omega] at hb

theorem column :
    ∃ xs : List Point, xs.Nodup ∧
      (∀ q, q ∈ xs ↔ q.1 = X ∧ (run s n).board q = true) ∧
      (xs.map checkerSign).sum % 4 = 0 := by
  obtain ⟨ys,hd,hc⟩ := run_cover s n
  let keep := fun p : Point => decide (p.1 = X ∧ (run s n).board p = true)
  have eq (zs : List Point) :
      stripe false X s.board (run s n).board zs = ((zs.filter keep).map checkerSign).sum := by
    induction zs with
    | nil => rfl
    | cons q zs ih =>
      change dye false X s.board (run s n).board q + stripe false X s.board (run s n).board zs = _
      rw [ih]
      by_cases hq : q.1 = X
      · have hf := h.fresh q (by omega)
        cases hb : (run s n).board q <;>
          simp [dye,delta,coord,change,keep,hq,hf,hb]
      · simp [dye,delta,coord,keep,hq]
  refine ⟨ys.filter keep,hd.filter _,?_,?_⟩
  · intro q
    simp only [List.mem_filter,keep,decide_eq_true_eq]
    refine ⟨And.right,fun hh => ⟨hc _ ?_,hh⟩⟩
    rw [h.fresh _ (by omega),hh.2];decide
  · have hr := stripe_run false X s n hd hc
    rw [eq] at hr
    have ha := ray_before false X s (show s.pos.1 < X by have := h.start;omega)
    have hb := ray_before false X (run s n)
      (show (run s n).pos.1 < X by have := h.stop;omega)
    omega

end Wall

private theorem peel {xs : List Point} {p : Point} (h : p ∈ xs) :
    (xs.map checkerSign).sum =
      checkerSign p + ((xs.erase p).map checkerSign).sum := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases he : q = p
    · subst q;rw [List.erase_cons_head]
    · rw [List.erase_cons_tail (by simpa using he : ¬ (q == p) = true),
        List.map_cons,List.sum_cons,ih ((List.mem_cons.mp h).resolve_left (Ne.symm he))]
      omega

private theorem signs (xs : List Point) :
    - (xs.length : Int) ≤ (xs.map checkerSign).sum ∧
      (xs.map checkerSign).sum ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons]
    rcases checkerSign_eq_one_or_neg_one p with hp | hp <;> omega

theorem paired_cost {xs : List Point} {p q : Point}
    (hp : p ∈ xs) (hq : q ∈ xs) (hne : q ≠ p) (he : checkerSign q = checkerSign p)
    (h : (xs.map checkerSign).sum % 4 = 0) : 4 ≤ xs.length := by
  have hr := (List.mem_erase_of_ne hne).mpr hq
  rw [peel hp,peel hr,he] at h
  have ht := signs ((xs.erase p).erase q)
  rw [List.length_erase_of_mem hr,List.length_erase_of_mem hp] at ht
  rcases checkerSign_eq_one_or_neg_one p with hs | hs <;> omega

theorem Wall.four {s : State} {n : Nat} {X : Int} (h : Wall s n X)
    (hm : ∃ p : Point, p.1 = X ∧ (run s n).board p = true) :
    ∃ xs : List Point, xs.Nodup ∧ 4 ≤ xs.length ∧
      ∀ q ∈ xs, q.1 = X ∧ (run s n).board q = true := by
  obtain ⟨xs,hd,hx,hs⟩ := h.column
  obtain ⟨p,hp⟩ := hm
  have hn : xs.map Prod.snd ≠ [] :=
    List.ne_nil_of_mem (List.mem_map_of_mem ((hx p).mpr hp))
  obtain ⟨⟨x,y⟩,ht,hy⟩ := List.mem_map.mp (List.max_mem hn)
  obtain ⟨he,hb⟩ := (hx _).mp ht
  change x = X at he
  subst x
  have hl (q : Point) (hq : q.1 = X) (hb : (run s n).board q = true) : q.2 ≤ y := by
    change q.2 ≤ (X,y).2
    rw [hy]
    exact List.le_max_of_mem (List.mem_map_of_mem ((hx q).mpr ⟨hq,hb⟩))
  have hm := h.top_pair hb hl
  have hq : (X,y-2) ∈ xs := (hx _).mpr ⟨rfl,hm.1⟩
  refine ⟨xs,hd,paired_cost ht hq ?_ ?_ hs,fun q hq => (hx q).mp hq⟩
  · intro hne
    have := congrArg Prod.snd hne
    simp only [] at this;omega
  · unfold checkerSign
    simp only []
    split <;> split <;> omega

end LangtonsAnt.VirginCorner
