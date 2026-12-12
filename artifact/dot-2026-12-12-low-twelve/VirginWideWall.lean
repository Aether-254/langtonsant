import VirginWidePatch

/-!
# The top of a fresh three-column wall

If the third-last column is restored, the top of the final two columns
and a second mark of the same checker sign are detected by the
3 × 4 patch. The doubled sign can occur in either column.
-/
namespace LangtonsAnt.VirginCorner.Wide
open BoardTrace TraceHull

structure Wall (s : State) (n : Nat) (X : Int) : Prop where
  start : s.pos.1 < X-2
  stop : (run s n).pos.1 < X-2
  fresh : ∀ q : Point, X-2 ≤ q.1 → s.board q = false
  outer : ∀ q : Point, (run s n).board q = true → q.1 ≤ X
  gap : ∀ q : Point, q.1 = X-2 → (run s n).board q = false

namespace Wall
variable {s : State} {n : Nat} {X Y : Int} (h : Wall s n X)
include h

theorem roof (hy : ∀ p : Point, X-1 ≤ p.1 → (run s n).board p = true → p.2 ≤ Y)
    (i : Nat) (hi : i ≤ n) (hx : X-2 ≤ (run s i).pos.1) :
    (run s i).pos.1 ≤ X ∧ (run s i).pos.2 ≤ Y := by
  obtain ⟨j,_,ha,hb,hm⟩ := northeast s n i hi
  rcases hm with he | he | he
  · rw [he] at ha;have := h.start;omega
  · rw [he] at ha;have := h.stop;omega
  · rw [h.fresh _ (by omega)] at he
    have hh : (run s n).board (run s j).pos = true :=
      by cases hq : (run s n).board (run s j).pos <;> simp [hq] at he ⊢
    have hl := h.outer _ hh
    have hg : (run s j).pos.1 ≠ X-2 := by
      intro he
      rw [h.gap _ he] at hh;contradiction
    have := hy _ (by omega) hh
    omega

theorem top_pair (hp : (run s n).board (X-1,Y) = true ∨ (run s n).board (X,Y) = true)
    (hy : ∀ p : Point, X-1 ≤ p.1 → (run s n).board p = true → p.2 ≤ Y) :
    (run s n).board (X-1,Y) = true ∧ ((run s n).board (X-1,Y-2) = true ∨
      ((run s n).board (X,Y-1) = true ∧ (run s n).board (X,Y-3) = true)) := by
  let v : Point := (2-X,3-Y)
  have hl (i : Nat) (hi : i ≤ n) : Legal (run (translate v s) i).pos := by
    rw [translate_run]
    simp only [Legal,translate,addPoint,v]
    by_cases hm : X-2 ≤ (run s i).pos.1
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
  have hc (y : Int) (_ : 0 ≤ y) (_ : y ≤ 3) :
      (run (translate v s) n).board (0,y) = false := by
    rw [translate_run];apply h.gap
    simp only [subPoint,v];omega
  have he : (run (translate v s) n).board (1,3) = true ∨
      (run (translate v s) n).board (2,3) = true := by
    rw [translate_run]
    simp only [translate]
    rw [show subPoint (1,3) v = (X-1,Y) by apply Prod.ext <;> simp only [subPoint,v] <;> omega,
        show subPoint (2,3) v = (X,Y) by apply Prod.ext <;> simp only [subPoint,v] <;> omega]
    exact hp
  have hb := base_patch _ _ hs ht hi hl hc he
  rw [translate_run] at hb
  simp only [translate] at hb
  rwa [show subPoint (1,3) v = (X-1,Y) by apply Prod.ext <;> simp only [subPoint,v] <;> omega,
    show subPoint (1,1) v = (X-1,Y-2) by apply Prod.ext <;> simp only [subPoint,v] <;> omega,
    show subPoint (2,2) v = (X,Y-1) by apply Prod.ext <;> simp only [subPoint,v] <;> omega,
    show subPoint (2,0) v = (X,Y-3) by apply Prod.ext <;> simp only [subPoint,v] <;> omega] at hb

end Wall

theorem column {s : State} {n : Nat} {X : Int} (hs : s.pos.1 < X)
    (ht : (run s n).pos.1 < X) (hf : ∀ p : Point, p.1 = X → s.board p = false) :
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
      · have hh := hf q hq
        cases hb : (run s n).board q <;>
          simp [dye,delta,coord,change,keep,hq,hh,hb]
      · simp [dye,delta,coord,keep,hq]
  refine ⟨ys.filter keep,hd.filter _,?_,?_⟩
  · intro q
    simp only [List.mem_filter,keep,decide_eq_true_eq]
    refine ⟨And.right,fun hh => ⟨hc _ ?_,hh⟩⟩
    rw [hf _ hh.1,hh.2];decide
  · have hr := stripe_run false X s n hd hc
    rw [eq] at hr
    have ha := ray_before false X s hs
    have hb := ray_before false X (run s n)
      ht
    omega


private theorem two {xs : List Point} {p : Point} (h : p ∈ xs)
    (hs : (xs.map checkerSign).sum % 4 = 0) : 2 ≤ xs.length := by
  cases xs with
  | nil => contradiction
  | cons q xs =>
    cases xs with
    | nil =>
      simp only [List.map_singleton,List.sum_singleton] at hs
      rcases checkerSign_eq_one_or_neg_one q with ht | ht <;> omega
    | cons _ _ => simp

private theorem four {xs : List Point} {X Y Z : Int} (hy : (X,Y) ∈ xs)
    (hz : (X,Z) ∈ xs) (he : Z = Y-2) (hs : (xs.map checkerSign).sum % 4 = 0) :
    4 ≤ xs.length := by
  refine paired_cost hy hz ?_ ?_ hs
  · intro h
    have := congrArg Prod.snd h
    simp only [] at this;omega
  · unfold checkerSign
    simp only []
    split <;> split <;> omega

theorem Wall.six {s : State} {n : Nat} {X : Int} (h : Wall s n X)
    (hm : ∃ p : Point, p.1 = X ∧ (run s n).board p = true) :
    ∃ xs : List Point, xs.Nodup ∧ 6 ≤ xs.length ∧
      ∀ q ∈ xs, X-1 ≤ q.1 ∧ q.1 ≤ X ∧ (run s n).board q = true := by
  have h₀ := h.start
  have h₁ := h.stop
  obtain ⟨xs,hd,hx,hs⟩ := column (s := s) (n := n) (X := X-1)
    (by omega) (by omega) (fun p hp => h.fresh _ (by omega))
  obtain ⟨ys,he,hy,ht⟩ := column (s := s) (n := n) (X := X)
    (by omega) (by omega) (fun p hp => h.fresh _ (by omega))
  have hc (q : Point) : q ∈ xs++ys ↔ X-1 ≤ q.1 ∧ q.1 ≤ X ∧ (run s n).board q = true := by
    rw [List.mem_append,hx,hy]
    constructor
    · rintro (⟨ha,hb⟩|⟨ha,hb⟩) <;> exact ⟨by omega,by omega,hb⟩
    · rintro ⟨ha,hb,hq⟩
      by_cases ha' : q.1 = X
      · exact Or.inr ⟨ha',hq⟩
      · exact Or.inl ⟨by omega,hq⟩
  have hu : (xs++ys).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hd,he,fun a ha b hb hab => ?_⟩
    subst b
    have := ((hx _).mp ha).1
    have := ((hy _).mp hb).1
    omega
  obtain ⟨p,hp⟩ := hm
  have hyy := two ((hy _).mpr hp) ht
  have hn : (xs++ys).map Prod.snd ≠ [] :=
    List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_append.mpr (Or.inr ((hy _).mpr hp))))
  obtain ⟨⟨x,y⟩,ha,hb⟩ := List.mem_map.mp (List.max_mem hn)
  have hl (q : Point) (hq : X-1 ≤ q.1) (hg : (run s n).board q = true) : q.2 ≤ y := by
    change q.2 ≤ (x,y).2
    rw [hb]
    exact List.le_max_of_mem
      (List.mem_map_of_mem ((hc q).mpr ⟨hq,h.outer _ hg,hg⟩))
  obtain ⟨h₁,h₂,h₃⟩ := (hc _).mp ha
  change X-1 ≤ x at h₁
  change x ≤ X at h₂
  have hm : (run s n).board (X-1,y) = true ∨ (run s n).board (X,y) = true := by
    by_cases hv : x = X
    · exact Or.inr (hv ▸ h₃)
    · exact Or.inl ((show x = X-1 by omega) ▸ h₃)
  obtain ⟨hp,hq⟩ := h.top_pair hm hl
  have hx₁ : (X-1,y) ∈ xs := (hx _).mpr ⟨rfl,hp⟩
  have hxx := two hx₁ hs
  refine ⟨xs++ys,hu,?_,fun q hq => (hc _).mp hq⟩
  rw [List.length_append]
  rcases hq with hq | ⟨hq,hr⟩
  · have hx₂ : (X-1,y-2) ∈ xs := (hx _).mpr ⟨rfl,hq⟩
    have := four hx₁ hx₂ rfl hs;omega
  · have hy₁ : (X,y-1) ∈ ys := (hy _).mpr ⟨rfl,hq⟩
    have hy₂ : (X,y-3) ∈ ys := (hy _).mpr ⟨rfl,hr⟩
    have := four hy₁ hy₂ (by omega) ht;omega

end LangtonsAnt.VirginCorner.Wide
