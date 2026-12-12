import StripMark

/-!
# A bounded return automaton on a single row

When a vertical arrival lands in the middle of the strip, the next
two steps flip that cell and one edge. If the walk returns to the
row, its new incoming direction is forced. Between them, the three
row colors are unchanged. The four-bit row state and the last edge
used in each half-strip therefore bound arrivals without a time cutoff.
-/

namespace LangtonsAnt.StripRow

structure Face where
  up : Bool
  mid : Bool
  left : Bool
  right : Bool

def Face.edge (a : Face) : Bool := a.up != a.mid

def Face.out (a : Face) : Bool := (if a.edge then a.right else a.left) == a.edge

def Face.next (a : Face) : Face :=
  ⟨!a.out,!a.mid,if a.edge then a.left else !a.left,if a.edge then !a.right else a.right⟩

def face (X Y : Int) (s : State) (up : Bool) : Face :=
  ⟨up,s.board (X,Y),s.board (X-1,Y),s.board (X+1,Y)⟩

def vertical (up : Bool) : Direction := if up then .north else .south

def ok (lo hi u : Bool) : Bool := if u then hi else lo

def quota (lo hi : Bool) : Nat := if lo then if hi then 5 else 3 else if hi then 3 else 1

def permits (lo hi : Bool) : Nat → Face → Memory → Bool
  | 0,_,_ => true
  | n+1,a,m => ok lo hi a.out && (m a.out != some a.edge) &&
      permits lo hi n a.next (remember m a.out a.edge)

private theorem exhausted :
    ∀ lo hi d c l r : Bool, permits lo hi (quota lo hi) ⟨d,c,l,r⟩ (fun _ => none) = false := by
  decide +kernel

variable {X Y : Int} {up lo hi : Bool} {s : State} {n : Nat}

set_option maxHeartbeats 800000 in
private theorem pair (hp : s.pos = (X,Y)) (hd : s.dir = vertical up) :
    let a := face X Y s up
    (run s 1).pos = (side a.edge X,Y) ∧
    (run s 2).pos.2 = side a.out Y ∧ face X Y (run s 2) (!a.out) = a.next := by
  have e₁ : X-1 ≠ X := by omega
  have e₂ : X+1 ≠ X := by omega
  have e₃ : X-1 ≠ X+1 := by omega
  cases up <;> cases hc : s.board (X,Y) <;>
    cases hl : s.board (X-1,Y) <;> cases hr : s.board (X+1,Y) <;>
    simp [run,step,turn,vertical,hp,hd,move,Direction.left,Direction.right,flip,
      face,Face.next,Face.edge,Face.out,side,hc,hl,hr,e₁,e₂,e₃,Ne.symm e₁,Ne.symm e₂,Ne.symm e₃]

private theorem unchanged (h : ∀ i, i<n → (run s i).pos.2 ≠ Y) (x : Int) :
    (run s n).board (x,Y) = s.board (x,Y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : (x,Y) ≠ (run s n).pos := fun he => h n (by omega) (congrArg Prod.snd he.symm)
    exact (flip_other _ hn).trans (ih (fun i hi => h i (by omega)))

def score (X Y : Int) (s : State) (n : Nat) : Nat :=
  ((List.range n).filter (fun i => (run s i).pos == (X,Y))).length

theorem score_add (X Y : Int) (s : State) (n k : Nat) :
    score X Y s (n+k) = score X Y s n + score X Y (run s n) k := by
  unfold score
  rw [List.range_add,List.filter_append,List.length_append]
  simp only [List.filter_map,List.length_map,Function.comp_def,run_add]

theorem score_single (X Y : Int) (s : State) :
    score X Y s 1 = if s.pos = (X,Y) then 1 else 0 := by
  by_cases he : s.pos=(X,Y) <;>
    simp [score,show List.range 1 = [0] by decide,he]

theorem score_pos (h : 0 < score X Y s n) :
    ∃ i, i<n ∧ (run s i).pos = (X,Y) := by
  unfold score at h
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h)
  obtain ⟨hm,he⟩ := List.mem_filter.mp hi
  exact ⟨i,List.mem_range.mp hm,eq_of_beq he⟩

theorem score_skip (k : Nat) (h : ∀ i, i<k → (run s i).pos ≠ (X,Y)) (hk : k ≤ n) :
    score X Y (run s k) (n-k) = score X Y s n := by
  have he : score X Y s k = 0 := by
    by_cases hl : 0 < score X Y s k
    · obtain ⟨i,hi,hp⟩ := score_pos hl; exact False.elim (h i hi hp)
    omega
  have := score_add X Y s k (n-k)
  rw [show k+(n-k)=n by omega,he,Nat.zero_add] at this
  exact this.symm

def Open (Y : Int) (lo hi : Bool) (s : State) (n : Nat) : Prop :=
  ∀ i, i<n → ∀ u, (run s i).pos.2 = side u Y → ok lo hi u = true

theorem Open.tail (h : Open Y lo hi s n) (k : Nat) : Open Y lo hi (run s k) (n-k) := by
  intro i hi'
  rw [← run_add]
  exact h _ (by omega)

private theorem first_hit {u : Bool} (hs : s.pos.2 = side u Y)
    (hf : 0 < score X Y s n) :
    ∃ k, k<n ∧ (run s k).pos.2 = Y ∧ (run s k).dir = vertical (!u) ∧
      ∀ i, i<k → (run s i).pos.2 ≠ Y := by
  obtain ⟨j,hj,hp⟩ := score_pos hf
  have hy := congrArg Prod.snd hp
  change (run s j).pos.2=Y at hy
  cases u with
  | false =>
    change s.pos.2=Y-1 at hs
    obtain ⟨k,_,hk,hy',hd,hn⟩ := StripTile.first_up (s:=s) (z:=Y)
      (show s.pos.2<Y by omega) (Int.le_of_eq hy.symm)
    exact ⟨k,by omega,hy',hd,fun i hi => Int.ne_of_lt (hn i hi)⟩
  | true =>
    change s.pos.2=Y+1 at hs
    obtain ⟨k,_,hk,hy',hd,hn⟩ := StripTile.first_down (s:=s) (z:=Y)
      (show Y<s.pos.2 by omega) (Int.le_of_eq hy)
    exact ⟨k,by omega,hy',hd,fun i hi => (Int.ne_of_lt (hn i hi)).symm⟩

private theorem align (hp : s.pos = (X,Y)) (hd : s.dir = vertical up) :
    axisParity s = (X+Y)%2 := by
  cases up <;> simp [axisParity,weight,hp,hd,vertical,Direction.horizontal]

private theorem center (ha : axisParity s = (X+Y)%2)
    (hb : X-1 ≤ s.pos.1 ∧ s.pos.1 ≤ X+1)
    (hy : s.pos.2 = Y) (hd : s.dir = vertical up) : s.pos = (X,Y) := by
  apply Prod.ext _ hy
  change s.pos.1=X
  cases up <;> simp [axisParity,weight,hy,hd,vertical,Direction.horizontal] at ha <;> omega

private theorem next_trip (hp : s.pos = (X,Y)) (hd : s.dir = vertical up)
    (hb : Band X s n) (hf : 2 ≤ score X Y s n) :
    let a := face X Y s up
    ∃ k, k<n ∧ Trip X Y s k a.edge a.out ∧
      (run s k).pos = (X,Y) ∧ (run s k).dir = vertical (!a.out) ∧
      face X Y (run s k) (!a.out) = a.next ∧
      score X Y s n = 1+score X Y (run s k) (n-k) := by
  let a := face X Y s up
  obtain ⟨h₁,h₂,h₃⟩ := pair hp hd
  have hlen : score X Y s n ≤ n := by
    unfold score
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  have hfirst : score X Y s 2 = 1 := by
    have hne : (run s 1).pos ≠ (X,Y) := by
      rw [h₁]
      simp only [Ne,Prod.mk.injEq]
      unfold side
      split <;> omega
    rw [score_add X Y s 1 1,score_single,score_single,ite_eq_left hp,ite_eq_right hne]
  have htail := score_add X Y s 2 (n-2)
  rw [show 2+(n-2)=n by omega,hfirst] at htail
  obtain ⟨j,hj,hy,hdir,haway⟩ := first_hit h₂
    (show 0 < score X Y (run s 2) (n-2) by omega)
  have hs := score_skip (X:=X) (Y:=Y) (s:=run s 2) (n:=n-2) j
    (fun i hi he => haway i hi (congrArg Prod.snd he)) (by omega)
  rw [← run_add,show n-2-j=n-(2+j) by omega] at hs
  rw [← run_add] at hy hdir
  have hpos := center ((axisParity_run s (2+j)).trans (align hp hd)) (hb _ (by omega)) hy hdir
  refine ⟨2+j,by omega,⟨by omega,hb.front (by omega),hp,h₁,h₂,?_,hy⟩,
    hpos,hdir,?_,by omega⟩
  · intro i hi hi'
    have := haway (i-2) (by omega)
    rw [← run_add,show 2+(i-2)=i by omega] at this
    exact this
  · rw [run_add]
    have hf' : face X Y (run (run s 2) j) (!a.out) = face X Y (run s 2) (!a.out) := by
      simp only [face,unchanged haway]
    exact hf'.trans h₃

private theorem recorded {mem : Memory} (hp : s.pos = (X,Y)) (hd : s.dir = vertical up)
    (hb : Band X s n) (ho : Open Y lo hi s n) (hm : Valid X Y s mem)
    (k : Nat) (hf : k < score X Y s n) :
    permits lo hi k (face X Y s up) mem = true := by
  induction k generalizing s n up mem with
  | zero => rfl
  | succ k ih =>
    obtain ⟨j,hj,ht,hpos,hdir,hface,he⟩ := next_trip hp hd hb (by omega)
    have hout := ho 2 (by have := ht.long; omega) _ ht.out
    have hall := ht.allowed (align hp hd) hm
    have hind := ih hpos hdir (hb.tail j) (ho.tail j) (ht.advance hm) (by omega)
    rw [hface] at hind
    rw [permits,hout,hind]
    simp [hall]

private theorem first_center (h : 0 < score X Y s n) :
    ∃ i, i<n ∧ (run s i).pos = (X,Y) ∧
      score X Y (run s i) (n-i) = score X Y s n := by
  have first {j : Nat} (hj : (run s j).pos = (X,Y)) :
      ∃ i, i≤j ∧ (run s i).pos = (X,Y) ∧ ∀ k, k<i → (run s k).pos ≠ (X,Y) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases he : ∃ i, i<j ∧ (run s i).pos = (X,Y)
      · obtain ⟨i,hi,ht⟩ := he
        obtain ⟨k,hk,hu,hv⟩ := ih i hi ht
        exact ⟨k,by omega,hu,hv⟩
      exact ⟨j,by omega,hj,fun i hi ht => he ⟨i,hi,ht⟩⟩
  obtain ⟨j,hj,hp⟩ := score_pos h
  obtain ⟨i,hi,hpos,hn⟩ := first hp
  exact ⟨i,by omega,hpos,score_skip i hn (by omega)⟩

theorem aligned_score (ha : axisParity s = (X+Y)%2)
    (hb : Band X s n) (ho : Open Y lo hi s n) : score X Y s n ≤ quota lo hi := by
  by_cases h : quota lo hi < score X Y s n
  · obtain ⟨i,hi',hp,he⟩ := first_center (show 0 < score X Y s n by omega)
    have haxis := (axisParity_run s i).trans ha
    have hv : ∃ up, (run s i).dir = vertical up := by
      cases hd : (run s i).dir
      · exact ⟨true,rfl⟩
      · simp [axisParity,weight,hp,hd,Direction.horizontal] at haxis; omega
      · exact ⟨false,rfl⟩
      · simp [axisParity,weight,hp,hd,Direction.horizontal] at haxis; omega
    obtain ⟨up,hd⟩ := hv
    have he' := recorded hp hd (hb.tail i) (ho.tail i)
      (mem:=fun _ => none) (by intro d b h; contradiction) (quota lo hi) (by omega)
    unfold face at he'
    rw [exhausted] at he'
    contradiction
  omega

end LangtonsAnt.StripRow
