import BasinOctScene

/-!
# Single-island launch test

A form allows a set of entrance heights and two separate regions:
the active region in which a launch may query, and the possibly
smaller region where returned ink can remain. A table certifies
both, and certifies that each launch either returns west or queries
one of the forbidden heights. Neither a second island nor a global
bound on its distance is part of a table.
-/
namespace LangtonsAnt.Basin.Oct

structure Form where
  height : Nat
  hole : Int
  spill : Nat
  east : Bool
  broad : Bool

def Form.door (u : Form) (j : Int) := 0≤j ∧ j<u.height ∧ j≠u.hole
instance (u : Form) (j : Int) : Decidable (u.door j) := by unfold Form.door;infer_instance

def Form.stop (u : Form) (j : Int) :=
  ¬u.door j ∧ -(u.spill:Int)≤j ∧ j<(u.height:Int)+u.spill
instance (u : Form) (j : Int) : Decidable (u.stop j) := by unfold Form.stop;infer_instance

def Form.space (u : Form) (k : Int) (p : Point) :=
  if p.1=0 then u.door p.2 else
    u.east=true ∧ (u.broad=true ∨ -k≤p.2 ∧ p.2<u.height+k)
instance (u : Form) (k : Int) (p : Point) : Decidable (u.space k p) := by
  unfold Form.space; split <;> infer_instance

def marked (u : Form) (m : Nat) : Bool :=
  (List.range 12).all fun i => (List.range 16).all fun j =>
    let p : Point := (i,(j:Int)-3)
    !(m.testBit (cell p)) || decide (u.space 0 p)

def march (u : Form) (bank : List Nat) : Nat → Nat → Point → Direction → Bool
  | 0, _, _, _ => false
  | k+1, m, p, d =>
    if p.1<0 then bank.contains m
    else if p.1=0 ∧ u.stop p.2 then true
    else decide (room p ∧ u.space 1 p) &&
      let e := turn (m.testBit (cell p)) d
      march u bank k (m ^^^ 2^cell p) (move p e) e

def Valid (u : Form) (a : Int) (m : Nat) (bank : List Nat) :=
  marked u m && bank.contains 0 && bank.all fun z =>
    decide (z &&& m=z) && (List.range u.height).all fun i =>
      if (i:Int)%2=a ∧ (i:Int)≠u.hole then march u bank 140 z (0,(i:Int)) .east else true

def Ready (u : Form) := ∀ a : Int, 0≤a → a≤1 → ∃ m bank, Valid u a m bank=true

def Blend (r : Int) (m n : Nat) (b : Board) :=
  ∀ p : Point, 0≤p.1 → b p=(ink m p || ink n (p.1,p.2+r))

def Layers (X Y Z : Int) (A B : List Nat) (b : Board) :=
  ∃ m ∈ A, ∃ n ∈ B, Blend (Y-Z) m n (view b X Y)

def Apart (u v : Form) (Y Z : Int) :=
  ∀ p : Point, u.space 1 p → ¬v.space 0 (p.1,p.2+(Y-Z))

variable {s : State} {N t m n z k : Nat} {X Y Z a r : Int} {b : Board}
  {p q : Point} {d : Direction} {A B : List Nat} {u v : Form}

theorem marked.sound (h : marked u m=true) (hp : room p) (hb : m.testBit (cell p)=true) :
    u.space 0 p := by
  simp only [marked,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at h
  unfold room at hp
  have hw := h p.1.toNat (by omega) (p.2+3).toNat (by omega)
  have heq : ((p.1.toNat:Int),((p.2+3).toNat:Int)-3)=p := by
    apply Prod.ext <;> dsimp <;> omega
  rw [heq,hb] at hw
  exact hw.resolve_left (by decide)

theorem Valid.ink (h : Valid u a m A=true) (hz : z∈A) (hx : ¬u.space 0 p) :
    Oct.ink z p=false := by
  simp only [Valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  unfold Oct.ink
  split
  · rename_i hp
    apply Bool.eq_false_iff.mpr
    intro hh
    have hk := congrArg (fun j : Nat => j.testBit (cell p)) (h.2 z hz).1
    simp [Nat.testBit_and,hh] at hk
    exact hx (marked.sound h.1.1 hp hk)
  · rfl

theorem Valid.enter (h : Valid u a m A=true) (hz : z∈A) (hj : u.door r)
    (ha : r%2=a) : march u A 140 z (0,r) .east=true := by
  simp only [Valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  unfold Form.door at hj
  have hw := (h.2 z hz).2 r.toNat (by omega)
  rwa [show (r.toNat:Int)=r by omega,ite_eq_left (And.intro ha hj.2.2)] at hw

theorem Blend.change (h : Blend r m n b) (hp : room p)
    (hd : ink n (p.1,p.2+r)=false) :
    Blend r (m ^^^ 2^cell p) n (flip b p) := by
  have hu := plane.change (b:=ink m) (m:=m) (fun _ _ => rfl) hp
  intro q hq
  rw [←hu q hq,flip,flip,h q hq]
  by_cases he : q=p
  · simp [he,hd]
  · simp [he]

theorem Layers.symm (h : Layers X Y Z A B b) : Layers X Z Y B A b := by
  obtain ⟨m,hm,n,hn,hb⟩ := h
  refine ⟨n,hn,m,hm,?_⟩
  intro q hq
  have hh := hb (q.1,q.2+(Z-Y)) hq
  have h1 : vec X Y (q.1,q.2+(Z-Y))=vec X Z q := by simp [vec]; omega
  have h2 : q.2+(Z-Y)+(Y-Z)=q.2 := by omega
  simp only [view,h1,h2] at hh
  rw [Bool.or_comm] at hh
  exact hh

end LangtonsAnt.Basin.Oct
