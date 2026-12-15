import RippleDrive

/-!
# Recovering a board from a successful search

A recursive child returns a realizing board for the subsequent pose
plus two lists paying for the colors on previously unknown sites.
Rewind one flip. The initial color at this step is forced by the
child's memory entry, so the parent has the advertised next pose.
-/
namespace LangtonsAnt.Ripple.Hunt

def Pays (p : Point) (c : Bool) (X Y : List Point) :=
  if price p c then p∈X else p∈Y

def Witness (n : Nat) (p : Point) (d : Direction) (L : Memory) (A B : Nat) :=
  ∃ C : Board, (∀ q c, peek q L=some c → C q=c) ∧
    ∃ X Y : List Point, X.length≤A ∧ Y.length≤B ∧
    ∀ i, i<n → ∀ q, (run ⟨C,p,d⟩ i).pos=q → peek q L=none → Pays q (C q) X Y

def add (p : Point) (fresh : Prop) [Decidable fresh] (X : List Point) :=
  if fresh then p::X else X

theorem add_mem {p q : Point} {h : Prop} [Decidable h] {X : List Point} (hx : q∈X) :
    q ∈ add p h X := by
  unfold add; split
  · exact List.mem_cons_of_mem _ hx
  · exact hx

variable {p : Point} {d : Direction} {L : Memory} {n a b A B : Nat} {c : Bool}

theorem rewind (hc : ∀ r, peek p L=some r → r=c)
    (ha : a+(if peek p L=none ∧ price p c=true then 1 else 0) ≤ A)
    (hb : b+(if peek p L=none ∧ price p c=false then 1 else 0) ≤ B)
    (h : Witness n (move p (turn c d)) (turn c d) ((p,!c)::L) a b) :
    Witness (n+1) p d L A B := by
  obtain ⟨C,hC,X,Y,hX,hY,hq⟩ := h
  have ht : (LangtonsAnt.flip C p) p = c := by
    rw [flip_same,hC p (!c) (by simp [peek]),Bool.not_not]
  have hs : step ⟨LangtonsAnt.flip C p,p,d⟩=⟨C,move p (turn c d),turn c d⟩ := by
    have hf : LangtonsAnt.flip (LangtonsAnt.flip C p) p=C := by
      funext q
      by_cases e : q=p <;> simp [LangtonsAnt.flip,e]
    simp only [step,ht,hf]
  let X' := add p (peek p L=none ∧ price p c=true) X
  let Y' := add p (peek p L=none ∧ price p c=false) Y
  refine ⟨LangtonsAnt.flip C p,?_,X',Y',?_,?_,?_⟩
  · intro q r hr
    by_cases he : q=p
    · subst q; exact ht.trans (hc r hr).symm
    · rw [flip_other _ he,hC q r (by simp [peek,he,hr])]
  · unfold X' add; split <;> (try simp only [List.length_cons]) <;> split at ha <;> first | contradiction | omega
  · unfold Y' add; split <;> (try simp only [List.length_cons]) <;> split at hb <;> first | contradiction | omega
  · intro i hi q he hq'
    by_cases eq : q=p
    · rw [eq] at hq' ⊢
      rw [ht]
      cases hh : price p c <;> simp [Pays,X',Y',add,hq',hh]
    cases i with
    | zero => exact False.elim (eq he.symm)
    | succ i =>
      rw [Nat.add_comm,run_add,show run _ 1= _ from hs] at he
      have hh := hq i (by omega) q he (by simp [peek,eq,hq'])
      rw [flip_other _ eq]
      unfold Pays at *
      split at hh <;> split <;> first | contradiction | exact add_mem hh

end LangtonsAnt.Ripple.Hunt
