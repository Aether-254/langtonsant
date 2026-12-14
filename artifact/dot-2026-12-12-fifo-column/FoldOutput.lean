import FoldSegment

/-!
# Complete column output from a normalized launch list

The function output P l uses no drift parameter. Its entries are the
heights at x=1 produced during the preparation runs and during the
first P steps of the terminal launch, including the arrival at P.
The height origin remains the first entry of the previous column.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def output (P : Nat) (l : List Int) : List Int :=
  prior P l 1 ++ visits (seed P l) 1 (P+1)

variable {s u : State} {X Y Z : Int} {v : Point} {a b T P e n : Nat}
  {l : List Nat}

theorem Panel.full_visits (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (ha : Crossing X s a)
    (he : eastEntries X s (e+1+P)=eastEntries X s (a+1)++l)
    (hm : Mirrors 0 (X,Y) u (run s (a+1))) (hZ : 0≤Z) (n : Nat) :
    let ys := l.map (fun j => row s j-Y)
    visits s (Z+X) (e+1+n)=visits s (Z+X) (a+1) ++
      (past P Z u ys ++ visits (rebuild P u ys) Z n).map (·+Y) := by
  dsimp only
  induction l generalizing a u with
  | nil =>
    have hi : a≤e := Nat.le_of_not_lt (fun h' => ha.1 (hl.2 a h'))
    have hj : e∈eastEntries X s (e+1+P) := mem_eastEntries.mpr ⟨by omega,hl.1⟩
    rw [he,List.append_nil,mem_eastEntries] at hj
    have ha' : e=a := by omega
    subst a
    rw [List.map_nil,past,List.nil_append,rebuild]
    have hh := mirror_visits hm (show e+1≤e+1+n by omega)
      (fun j hj _ => hl.2 j (by omega)) Z
    rwa [show e+1+n-(e+1)=n by omega] at hh
  | cons b l ih =>
    have hi : a≤e := Nat.le_of_not_lt (fun h' => ha.1 (hl.2 a h'))
    obtain ⟨hab,_,hb,hz,he'⟩ := next_entry (by omega) he
    have hg := h.relaunch ha hb hab hz hm
    rw [ih hb he' hg,h.visits_between ha hb hab hz hm hZ,List.map_cons,past,rebuild]
    simp only [List.append_assoc,List.map_append]

theorem Panel.all_visits (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (he : eastEntries X s (e+1+P)=a::l) (hZ : 0≤Z) (n : Nat) :
    let ys := l.map (fun j => row s j-row s a)
    visits s (Z+X) (e+1+n)=(prior P ys Z ++ visits (seed P ys) Z n).map (·+row s a) := by
  have he₀ : eastEntries X s (e+1+P)=eastEntries X s 0++a::l := he
  obtain ⟨_,_,ha,hz,he'⟩ := next_entry (Nat.zero_le _) he₀
  have hx (j : Nat) (_ : 0≤j) (hj : j<a+1) : (run s j).pos.1<X :=
    west_in_gap (h.far 0 (Nat.zero_le _)) hz (Nat.zero_le _) (by omega)
  let B : Board := fun _ => false
  have hm₀ : Mirrors 0 (X,row s a) (launch B 0) (run s (a+1)) := by
    have hm₁ : Mirrors 0 (X,row s a) (launch B (row s a-row s a)) (run s (a+1)) := by
      apply mirror_launch ha
      intro p hp
      have hr : X≤(addPoint p (X,row s a)).1 := by simp only [addPoint];omega
      rw [eastern_board_fixed (Nat.zero_le (a+1)) hx hr,run_zero]
      exact hw _ hr
    rwa [Int.sub_self] at hm₁
  have ht (j : Nat) (hj : 0≤j) (hj' : j<a+1) : (run s j).pos.1<Z+X := by
    have := hx j hj hj'
    omega
  have hu := h.full_visits hl ha he' hm₀ hZ n
  dsimp only at hu
  rw [visits_still (Nat.zero_le _) ht,visits,List.nil_append] at hu
  exact hu

theorem Panel.output_eq (h : Panel s T P v X) (hl : LastEastCrossing s X e)
    (hw : ∀ p : Point, X≤p.1 → s.board p=false)
    (he : eastEntries X s (e+1+P)=a::l) :
    (eastEntries (X+1) s (e+1+P)).map (row s)=
      (output P (l.map (fun j => row s j-row s a))).map (·+row s a) := by
  have hh := h.all_visits hl hw he (Z:=1) (by decide) (P+1)
  dsimp only at hh
  have hx : s.pos.1<X := h.far 0 (Nat.zero_le _)
  rw [Int.add_comm 1 X,←Nat.add_assoc,visits_entries,stamp_off (by omega),List.nil_append] at hh
  exact hh

#print axioms Panel.full_visits
#print axioms Panel.all_visits
#print axioms Panel.output_eq

end LangtonsAnt.FreshPieces.Fold
