import SnowFareWord

/-!
# All valid read prefixes, without a list of every board

At a fresh query follow both bits. At a repeat, the local
parity rule prunes exactly the wrong extension. Keep a word
of maximum nonnegative excess, comparing every prefix,
including the empty word, not just leaves at the last depth.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Fare.Word
open Ink Review Survey

variable {xs ys : List Bool} {s : State} {p q a C K N : Nat}

theorem counts (hx : Shows s xs) :
    volume xs=reach s xs.length ∧ ink xs+white s xs.length=reach s xs.length := by
  have hf (i : Nat) (hi : i<xs.length) : unused xs i=Survey.fresh s i :=
    Bool.eq_iff_iff.mpr ((first_live (knows hx) (Nat.le_of_lt hi)).trans fresh_iff.symm)
  constructor
  · unfold volume visits reach arrivals
    rw [List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro i hi
    simp only [Bool.and_true,hf i (List.mem_range.mp hi)]
  have h₀ : ink xs=(trim s xs.length).black.length := by
    change ((((List.range xs.length).filter (unused xs)).filter (bits xs)).map (atSite xs)).length=
      (arrivals s s.board xs.length).length
    unfold arrivals
    rw [List.length_map,List.length_map,List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,hf i hi,knows hx i hi]
    constructor
    · rintro ⟨hb,hf'⟩
      exact ⟨hf', (fresh_iff.mp hf').ink.symm.trans hb⟩
    · rintro ⟨hf',hb⟩
      exact ⟨(fresh_iff.mp hf').ink.trans hb,hf'⟩
  rw [h₀]
  exact trim_length s xs.length

theorem position (h : parity xs=true) (i : Nat) (hi : i≤xs.length) :
    (run (seed xs).toState i).pos=atSite xs i := by
  rw [(frame_position _ _).1,located (knows (build h)) hi]
  change addPoint (0,0) (rotatePoint .north (wordPos (readColor (seed xs).toState) i))=_
  simp [rotatePoint,addPoint]

theorem covered (h : parity xs=true) :
    ∀ z, z∈(seed xs).black → Seen (seed xs).toState xs.length z := by
  intro z hz
  obtain ⟨i,hi,_,_,he⟩ := exactly.mp hz
  exact ⟨i,hi,(position h i (Nat.le_of_lt hi)).trans he⟩

theorem local_seed (h : parity xs=true) : Local (seed xs).toState (xs.length/2) := by
  intro z hz
  have hm : z∈(seed xs).black := of_decide_eq_true hz
  obtain ⟨i,hi,rfl⟩ := covered h z hm
  exact Chord.Tripod.close (T:=0) (P:=xs.length) (i:=0) (j:=i)
    (seed xs).toState (by omega) (by omega) (by omega) (by omega)

theorem replay (hx : Shows s xs) :
    (seed xs).black.Nodup ∧ Local (seed xs).toState (xs.length/2) ∧
    Shows (seed xs).toState xs ∧
    reach (seed xs).toState xs.length=reach s xs.length ∧
    ink xs=reach s xs.length-white s xs.length := by
  have hp := accepts hx
  have h := build hp
  obtain ⟨hv,hc⟩ := counts hx
  have hh := (counts h).1
  exact ⟨nodup xs,local_seed hp,h,hh.symm.trans hv,by omega⟩

def score (p q a : Nat) (xs : List Bool) := q*volume xs-(p*xs.length+a*ink xs)

def select (p q a : Nat) (xs ys : List Bool) :=
  if score p q a xs<score p q a ys then ys else xs

def pick (p q a : Nat) : Nat → List Bool → List Bool
  | 0, xs => xs
  | k+1, xs =>
    let f := fun b => if parity (xs++[b]) then pick p q a k (xs++[b]) else xs
    select p q a xs (select p q a (f false) (f true))

def child (p q a k : Nat) (xs : List Bool) (b : Bool) :=
  if parity (xs++[b]) then pick p q a k (xs++[b]) else xs

theorem more (p q a k : Nat) (xs : List Bool) :
    pick p q a (k+1) xs=select p q a xs
      (select p q a (child p q a k xs false) (child p q a k xs true)) := by
  rw [pick] <;> rfl

theorem better (p q a : Nat) (xs ys : List Bool) :
    score p q a xs≤score p q a (select p q a xs ys) ∧
    score p q a ys≤score p q a (select p q a xs ys) := by
  unfold select
  split <;> omega

def Safe (N : Nat) (xs : List Bool) := parity xs=true ∧ xs.length≤N

theorem select_safe (p q a : Nat) (hx : Safe N xs) (hy : Safe N ys) :
    Safe N (select p q a xs ys) := by
  unfold select
  split
  · exact hy
  · exact hx

theorem bounded (p q a K : Nat) (h : parity xs=true) (hk : xs.length+K≤N) :
    Safe N (pick p q a K xs) := by
  induction K generalizing xs with
  | zero => exact ⟨h,hk⟩
  | succ k ih =>
    have hs : Safe N xs := ⟨h,by omega⟩
    have hc (b : Bool) : Safe N (child p q a k xs b) := by
      unfold child
      split
      next he => exact ih he (by simp;omega)
      next => exact hs
    rw [more]
    exact select_safe _ _ _ hs (select_safe _ _ _ (hc false) (hc true))

private theorem initial (h : Shows s (xs++ys)) : Shows s xs := by
  intro i hi
  have he := h i (by simp;omega)
  rwa [List.getElem?_append_left hi] at he

theorem below (p q a K : Nat) (hx : Shows s (xs++ys)) (hk : ys.length≤K) :
    score p q a (xs++ys)≤score p q a (pick p q a K xs) := by
  induction K generalizing xs ys with
  | zero =>
    have he : ys=[] := List.length_eq_zero_iff.mp (by omega)
    rw [he,List.append_nil,pick]
    exact Nat.le_refl _
  | succ k ih =>
    rw [more]
    cases ys with
    | nil =>
      rw [List.append_nil]
      exact (better _ _ _ _ _).1
    | cons b zs =>
      have ht : xs++b::zs=xs++[b]++zs := by simp
      rw [ht] at hx ⊢
      have he := accepts (initial hx)
      have hi := ih hx (by simp at hk;omega)
      have hc : child p q a k xs b=pick p q a k (xs++[b]) := ite_eq_left he
      rw [←hc] at hi
      apply Nat.le_trans hi
      apply Nat.le_trans _ (better _ _ _ _ _).2
      cases b
      · exact (better _ _ _ _ _).1
      · exact (better _ _ _ _ _).2

def champion (p q a N : Nat) := pick p q a N []
def maximum (p q a N : Nat) := score p q a (champion p q a N)

theorem champion_safe (p q a N : Nat) : Safe N (champion p q a N) :=
  bounded p q a N (xs:=[]) rfl (by simp)

theorem dominates (p q a : Nat) (h : Shows s xs) (hn : xs.length≤N) :
    score p q a xs≤maximum p q a N :=
  below p q a N (xs:=[]) (ys:=xs) (s:=s) h hn

def tape (s : State) (n : Nat) := (List.range n).map (readColor s)

theorem displays (s : State) (n : Nat) : Shows s (tape s n) := by
  intro i hi
  simp only [tape,List.length_map,List.length_range] at hi
  simp [tape,List.getElem?_range hi]

theorem controls :
    maximum p q a N≤C ↔ ∀ s n, n≤N →
      q*reach s n≤p*n+a*(reach s n-white s n)+C := by
  constructor
  · intro hc s n hn
    have hh := displays s n
    have hl : (tape s n).length=n := by simp [tape]
    have hv := counts hh
    have hm := Nat.le_trans (dominates p q a hh (N:=N) (by rw [hl];exact hn)) hc
    unfold score at hm
    rw [hl] at hv hm
    rw [hv.1,show ink (tape s n)=reach s n-white s n by omega] at hm
    omega
  · intro h
    let zs := champion p q a N
    obtain ⟨hs,hl⟩ := champion_safe p q a N
    have hv := counts (build hs)
    have ht := h (seed zs).toState zs.length hl
    change score p q a zs≤C
    unfold score
    change volume zs=reach (seed zs).toState zs.length ∧
      ink zs+white (seed zs).toState zs.length=reach (seed zs).toState zs.length at hv
    rw [hv.1,show ink zs=reach (seed zs).toState zs.length-white (seed zs).toState zs.length by omega]
    omega

#print axioms counts
#print axioms covered
#print axioms local_seed
#print axioms replay
#print axioms bounded
#print axioms below
#print axioms champion_safe
#print axioms dominates
#print axioms controls
end LangtonsAnt.Oblique.Clock.Snow.Winding.Fare.Word
