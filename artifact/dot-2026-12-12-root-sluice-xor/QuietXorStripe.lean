import QuietHueEnergy

/-!
# A pair of equal signed changes in a crossed stripe

Use the full XOR support relative to the original board. The
support is finite for every snapshot even on an infinite initial
board. A crossed stripe contains two distinct changes of the
same signed checker dye. Their checker signs agree whenever
their original colors agree.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.XorArea
open BoardTrace (coord dye change delta stripe)
open Loans (Cross)

def support (s : State) (m : Nat) :=
  HueArea.changes s (unique ((List.range m).map (fun i => (run s i).pos))) m

def bucket (s : State) (b : Bool) (X : Int) (m : Nat) :=
  (support s m).filter (fun p => decide (coord b p=X))

def select (c : Bool) (xs : List Point) (s : State) :=
  xs.filter (fun p => decide (s.board p=c))

def tint (b : Bool) (X k : Int) (a c : Board) (xs : List Point) :=
  xs.filter (fun p => decide (dye b X a c p=k))

variable {s : State} {n m : Nat} {p q : Point} {b : Bool} {X : Int} {xs : List Point}

theorem support_mem : p∈support s n ↔ s.board p≠(run s n).board p := by
  rw [support,HueArea.member,mem_unique,List.mem_map]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨i,_,hi,he⟩ := HueArea.contact (Nat.zero_le n) h
    exact ⟨⟨i,List.mem_range.mpr hi,he⟩,h⟩

theorem nodup (s : State) (n : Nat) : (support s n).Nodup :=
  (nodup_unique _).filter _

theorem member :
    p∈bucket s b X n ↔ s.board p≠(run s n).board p ∧ coord b p=X := by
  simp [bucket,support_mem]

theorem values (b : Bool) (X : Int) (a c : Board) (p : Point) :
    dye b X a c p=0 ∨ dye b X a c p=1 ∨ dye b X a c p= -1 := by
  by_cases hx : coord b p=X
  · rcases checkerSign_eq_one_or_neg_one p with h|h <;>
      cases ha : a p <;> cases hc : c p <;> simp [dye,change,delta,hx,h,ha,hc]
  simp [dye,delta,hx]

theorem balance (b : Bool) (X : Int) (a c : Board) (xs : List Point) :
    stripe b X a c xs=
      ((tint b X 1 a c xs).length:Int)-(tint b X (-1) a c xs).length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change dye b X a c p + stripe b X a c xs=_
    rw [ih]
    rcases values b X a c p with h|h|h <;> simp [tint,h] <;> omega

theorem pick (hd : xs.Nodup) (hl : 2≤xs.length) : ∃ p∈xs, ∃ q∈xs, p≠q := by
  cases xs with
  | nil => contradiction
  | cons p ps =>
    have hp := (List.nodup_cons.mp hd).1
    rw [List.length_cons] at hl
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil ps (List.length_pos_iff.mp (by omega))
    exact ⟨p,List.mem_cons_self ..,q,List.mem_cons_of_mem _ hq,fun he => hp (he ▸ hq)⟩

theorem pair (h : Cross s b X n) :
    ∃ p∈bucket s b X n, ∃ q∈bucket s b X n,
      p≠q ∧ (s.board p=s.board q → checkerSign p=checkerSign q) := by
  have hd := nodup s n
  have ht := BoardTrace.crossed_residue b X s n hd (fun _ he => support_mem.mpr he) h
  rw [balance] at ht
  let c := (run s n).board
  obtain ⟨k,hk,hb⟩ :
      ∃ k : Int, k≠0 ∧ 2≤(tint b X k s.board c (support s n)).length := by
    by_cases hh : 2≤(tint b X 1 s.board c (support s n)).length
    · exact ⟨1,by decide,hh⟩
    exact ⟨-1,by decide,by unfold c at *;omega⟩
  obtain ⟨p,hp,q,hq,hne⟩ := pick (hd.filter _) hb
  have he (r : Point) (hr : r∈tint b X k s.board c (support s n)) :
      r∈bucket s b X n ∧ dye b X s.board c r=k := by
    obtain ⟨hm,hd'⟩ := List.mem_filter.mp hr
    have hw : dye b X s.board c r=k := of_decide_eq_true hd'
    refine ⟨List.mem_filter.mpr ⟨hm,decide_eq_true ?_⟩,hw⟩
    apply Classical.byContradiction
    intro hn
    exact hk (hw.symm.trans (by simp [dye,delta,hn]))
  obtain ⟨h₁,h₂⟩ := he p hp
  obtain ⟨h₃,h₄⟩ := he q hq
  refine ⟨p,h₁,q,h₃,hne,?_⟩
  intro hh
  have hb := h₂.trans h₄.symm
  obtain ⟨ha,hx⟩ := member.mp h₁
  obtain ⟨hu,hy⟩ := member.mp h₃
  unfold c at hb
  cases hv : s.board q <;> rw [hv] at hh <;>
    cases hq : (run s n).board q <;> cases hp : (run s n).board p <;>
    simp [dye,change,delta,hx,hy,hv,hh,hq,hp] at ha hu hb <;> omega

end LangtonsAnt.BlackCountBound.Sluice.XorArea
