import QuietRankLayer

/-!
# The rank envelope is a finite maximum over actual radii

For each site p let r be the number of selected sites at
least as far as p. If r≥j, it proposes radius(p)+2(r−j)
for the j-th height. Equal radii always use the entire tie.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankArea
open HueArea (Uniform count)
open Tubes (area)

structure Sheet (s : State) (n : Nat) (xs : List Point) : Prop where
  nodup : xs.Nodup
  same : Uniform xs
  changed : ∀ p∈xs, s.board p≠(run s n).board p

def cohort (s : State) (n : Nat) (xs : List Point) (D : Nat) :=
  xs.filter (fun p => decide (D≤radius s n p))

def size (s : State) (n : Nat) (xs : List Point) (D : Nat) :=
  (cohort s n xs D).length

def request (s : State) (n : Nat) (xs : List Point) (j : Nat) (p : Point) :=
  let D := radius s n p
  let r := size s n xs D
  if j≤r then D+2*(r-j) else 0

def peak (f : Point → Nat) (xs : List Point) :=
  xs.foldr (fun p a => max (f p) a) 0

def height (s : State) (n : Nat) (xs : List Point) (j : Nat) :=
  peak (request s n xs j) xs

variable {s : State} {xs ys : List Point} {p : Point} {n D j k : Nat} {f : Point → Nat}

theorem member :
    p∈cohort s n xs D ↔ p∈xs ∧ D≤radius s n p := by
  simp [cohort]

theorem band (h : Sheet s n xs) (hp : p∈xs) :
    Band s n (radius s n p) (cohort s n xs (radius s n p)) := by
  refine ⟨h.nodup.filter _,?_,?_,fun _ hm => (member.mp hm).2,
    ⟨p,member.mpr ⟨hp,Nat.le_refl _⟩,rfl⟩⟩
  · exact fun a ha b hb => h.same a (member.mp ha).1 b (member.mp hb).1
  · exact fun q hq => h.changed q (member.mp hq).1

theorem dominate (hp : p∈xs) (f : Point → Nat) : f p≤peak f xs := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    change f p≤max (f q) (peak f xs)
    rcases List.mem_cons.mp hp with rfl | hm
    · exact Nat.le_max_left _ _
    have := ih hm
    omega

theorem ceiling (h : ∀ p∈xs, 4*f p≤k) : 4*peak f xs≤k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons p xs ih =>
    have := h p (List.mem_cons_self ..)
    have := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change 4*max (f p) (peak f xs)≤k
    omega

theorem rank_bound (h : Sheet s n xs) (hj : 0<j) :
    4*height s n xs j≤area (active (count s xs) j) 0 (2*n+3) := by
  apply ceiling
  intro p hp
  unfold request
  dsimp only
  split
  · rename_i hr
    exact level (band h hp) (fun {_} hm => (member.mp hm).1) hj hr
  exact Nat.zero_le _

theorem least (f : Point → Nat) (he : xs≠[]) :
    ∃ p∈xs, ∀ q∈xs, f p≤f q := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    by_cases hn : xs=[]
    · simp [hn]
    obtain ⟨q,hq,hm⟩ := ih hn
    rcases Nat.le_total (f p) (f q) with hl|hl
    · refine ⟨p,List.mem_cons_self ..,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|hx
      · exact Nat.le_refl _
      exact Nat.le_trans hl (hm _ hx)
    refine ⟨q,List.mem_cons_of_mem _ hq,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hx
    · exact hl
    exact hm _ hx

theorem threshold (hd : xs.Nodup) (hj : 0<j) (hr : j≤size s n xs D) :
    D+2*(size s n xs D-j)≤height s n xs j := by
  have he : cohort s n xs D≠[] := List.length_pos_iff.mp (Nat.lt_of_lt_of_le hj hr)
  obtain ⟨p,hp,hm⟩ := least (radius s n) he
  obtain ⟨hx,hp⟩ := member.mp hp
  have hs : size s n xs D≤size s n xs (radius s n p) := by
    have hu : (cohort s n xs D).Nodup := hd.filter _
    apply hu.length_le_of_subset
    intro q hq
    exact member.mpr ⟨(member.mp hq).1,hm _ hq⟩
  have ht := dominate hx (request s n xs j)
  have hh := Nat.le_trans hr hs
  simp only [request,hh,ite_true] at ht
  unfold height
  omega

end LangtonsAnt.BlackCountBound.Sluice.RankArea
