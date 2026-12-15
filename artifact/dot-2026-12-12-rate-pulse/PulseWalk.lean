import PulseTag

/-!
# Soundness of the branching traversal

No knowledge of unqueried interior cells is assumed. A successful
physical path picks a successor at each branch, flips the cell in the
packed model, and reaches a terminal code that the checker rejects.
-/
namespace LangtonsAnt.FinitePassage.Pulse

def code : Direction → Nat
  | .east => 0
  | .south => 1
  | .west => 2
  | .north => 3

theorem hop_move {X Y : Int} {x y x' y' : Nat} {d : Direction}
    (h : move (point X Y x y) d=point X Y x' y') :
    hop (slot x y) (code d)=slot x' y' := by
  have h₀ (j : Nat) : hop j 0=j+63-64 := rfl
  have h₁ (j : Nat) : hop j 1=j+0-64 := rfl
  have h₂ (j : Nat) : hop j 2=j+65-64 := rfl
  have h₃ (j : Nat) : hop j 3=j+128-64 := rfl
  cases d <;> simp only [move,point,Prod.mk.injEq] at h <;>
    simp only [slot,code,h₀,h₁,h₂,h₃] <;> omega

theorem color_step {w j n : Nat} {c : Bool} {d : Direction}
    (h : Admits w j c) (hg : gate (n+1) j=true)
    (hs : scan (n+1) j (code d) w=true) :
    let e := code (turn c d)
    scan n (hop j e) e (paint w j (if c then 2 else 1))=true := by
  rw [scan,fork,hg,Bool.not_true,Bool.false_or] at hs
  dsimp only at hs ⊢
  cases c with
  | false =>
    have hn := (Bool.and_eq_true _ _).mp hs |>.1
    have he : Nat.beq (tag w j) 1=false := Bool.eq_false_iff.mpr (by intro h';rw [Nat.beq_eq] at h';exact h.white h')
    rw [he,Bool.false_or] at hn
    have hr : code (turn false d)=Nat.mod (Nat.add (code d) 1) 4 := by cases d <;> rfl
    rw [hr];exact hn
  | true =>
    have hn := (Bool.and_eq_true _ _).mp hs |>.2
    rw [h.black,Bool.false_or] at hn
    have hl : code (turn true d)=Nat.mod (Nat.add (code d) 3) 4 := by cases d <;> rfl
    rw [hl];exact hn

def InBounds (X Y : Int) (n : Nat) (p : Point) : Prop :=
  ∃ x y : Nat, x<64 ∧ p=point X Y x y ∧ (n=0 → y=1) ∧
    (0<n → gate n (slot x y)=true)

private theorem InBounds.test {X Y : Int} {n x y : Nat} {p : Point}
    (h : InBounds X Y n p) (hp : p=point X Y x y) :
    (n=0 → y=1) ∧ (0<n → gate n (slot x y)=true) := by
  obtain ⟨r,q,_,he,hz,hg⟩ := h
  have hq := (Prod.mk.inj (hp.symm.trans he))
  obtain ⟨rfl,rfl⟩ : x=r ∧ y=q := by omega
  exact ⟨hz,hg⟩

theorem scan_sound {s : State} {X Y : Int} {n w x y : Nat}
    (h : ∀ i≤n, InBounds X Y (n-i) (run s i).pos)
    (hf : Fits X Y s.board w) (hx : x<64) (hp : s.pos=point X Y x y) :
    scan n (slot x y) (code s.dir) w=true → False := by
  induction n generalizing s w x y with
  | zero =>
    have ht := (h 0 (Nat.le_refl _)).test hp |>.1 rfl
    subst y
    have hm : Nat.div (slot x 1) 64=1 := by change (64*1+x)/64=1;omega
    rw [scan,hm];decide
  | succ n ih =>
    intro hs
    have hg := (h 0 (Nat.zero_le _)).test hp |>.2 (Nat.succ_pos n)
    have hc := hf x y hx
    rw [←hp] at hc
    have hn := color_step hc hg hs
    obtain ⟨r,q,hr,he,_,_⟩ := h 1 (by omega)
    change move s.pos (turn (s.board s.pos) s.dir)=point X Y r q at he
    have hm : move (point X Y x y) (turn (s.board s.pos) s.dir)=point X Y r q := by
      rw [←hp];exact he
    dsimp only at hn
    rw [hop_move hm] at hn
    have hf' := hf.flip (y:=y) hx
    rw [←hp] at hf'
    refine ih (s:=step s) ?_ hf' hr he hn
    intro i hi
    have hu := h (1+i) (by omega)
    rw [run_add,show n+1-(1+i)=n-i by omega] at hu
    exact hu

end LangtonsAnt.FinitePassage.Pulse

#print axioms LangtonsAnt.FinitePassage.Pulse.hop_move
#print axioms LangtonsAnt.FinitePassage.Pulse.color_step
#print axioms LangtonsAnt.FinitePassage.Pulse.scan_sound
