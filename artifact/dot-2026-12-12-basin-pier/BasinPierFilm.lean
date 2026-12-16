import BasinPierPorts

/-!
# Exact visit timeline at the junction

Zero, one or two white events suffice to describe every contact.
In the two-event case there is exactly one black between the
two white events. There may also be one trailing black.
-/
namespace LangtonsAnt.Basin.Pier
open Grid Cone Cape

variable {s : State} {q : Bool} {x y : Int} {i j k : Nat}

def Ending (s : State) (q : Bool) (x y : Int) (i : Nat) : Prop :=
  (∀ n, Touch s q x (y+1) n → n≤i) ∨
    ∃ n, i<n ∧ Hit s q x y n true ∧ ∀ m, i<m → Touch s q x (y+1) m → m=n

structure Film (s : State) (q : Bool) (x y : Int) (i k j : Nat) : Prop where
  ordered : i<k ∧ k<j
  white : ∀ n, Hit s q x y n false ↔ n=i ∨ n=j
  black : ∀ n, n≤j → (Hit s q x y n true ↔ n=k)
  via : North s q x y k ∧ Right s q x y k
  cross : (South s q x y i ∧ West s q x y j) ∨ (West s q x y i ∧ South s q x y j)
  ends : Ending s q x y j

theorem ending (h : ∀ n, Hit s q x y n false → n≤i) : Ending s q x y i := by
  by_cases hh : ∃ n, i<n ∧ Touch s q x (y+1) n
  · obtain ⟨n,hn,he⟩ := hh
    have late (m : Nat) (hm : i<m) (hp : Touch s q x (y+1) m) : Hit s q x y m true := by
      refine ⟨hp,?_⟩
      cases hc : readColor s m
      · have := h m ⟨hp,hc⟩
        omega
      rfl
    have unique (u v : Nat) (hu : i<u) (ha : Hit s q x y u true)
        (hb : Hit s q x y v true) (he : u<v) : False := by
      obtain ⟨t,ht,_,hw⟩ := ha.between hb he
      have := h t hw
      omega
    have hf := late n hn he
    right
    refine ⟨n,hn,hf,?_⟩
    intro m hm hp
    have g := late m hm hp
    exact Nat.le_antisymm (Nat.le_of_not_gt (unique _ _ hn hf g)) (Nat.le_of_not_gt (unique _ _ hm g hf))
  exact .inl (fun n hp => Nat.le_of_not_gt fun hn => hh ⟨n,hn,hp⟩)

theorem Station.single (h : Station s q x y)
    (one : ∀ n, Hit s q x y n false → n=i) :
    (∀ n, Touch s q x (y+1) n → i≤n) ∧ Ending s q x y i := by
  refine ⟨?_,ending (fun n p => Nat.le_of_eq (one n p))⟩
  intro n hn
  obtain ⟨m,hm,hp⟩ := Hit.fresh (b:=readColor s n) ⟨hn,rfl⟩ h.clear
  rw [one m hp] at hm
  exact hm

theorem Station.matching (h : Station s q x y) (a : Hit s q x y i false)
    (b : Hit s q x y j false) (lt : i<j) :
    ((South s q x y i ∧ West s q x y j) ∨ (West s q x y i ∧ South s q x y j)) ∧
    (∀ n, Hit s q x y n false ↔ n=i ∨ n=j) := by
  have v : (South s q x y i ∧ West s q x y j) ∨ (West s q x y i ∧ South s q x y j) := by
    rcases (h.ports a.here).1.mp a.color with u|u <;>
      rcases (h.ports b.here).1.mp b.color with w|w
    · have := h.unique_south a b u w;omega
    · exact .inl ⟨u,w⟩
    · exact .inr ⟨u,w⟩
    have := h.unique_west a b u w;omega
  refine ⟨v,?_⟩
  intro n
  constructor
  · intro c
    rcases (h.ports c.here).1.mp c.color with u|u <;> rcases v with ⟨r,t⟩|⟨r,t⟩
    · exact .inl (h.unique_south c a u r)
    · exact .inr (h.unique_south c b u t)
    · exact .inr (h.unique_west c b u t)
    exact .inl (h.unique_west c a u r)
  rintro (rfl|rfl) <;> assumption

theorem Station.film (h : Station s q x y) (a : Hit s q x y i false)
    (b : Hit s q x y j false) (lt : i<j) : ∃ k, Film s q x y i k j := by
  obtain ⟨v,u⟩ := h.matching a b lt
  obtain ⟨k,hk,hl,he⟩ := a.between b lt
  refine ⟨k,⟨hk,hl⟩,u,?_,h.black he,v,ending ?_⟩
  · have separate (m n : Nat) (hm : i<m) (hn : n<j)
        (p : Hit s q x y m true) (r : Hit s q x y n true) (he : m<n) : False := by
      obtain ⟨t,ht,hv,hw⟩ := p.between r he
      have := (u t).mp hw
      omega
    intro n hn
    constructor
    · intro p
      obtain ⟨m,hm,hp⟩ := p.fresh h.clear
      have := (u m).mp hp
      have := a.diff p
      have := b.diff p
      exact Nat.le_antisymm (Nat.le_of_not_gt (separate _ _ hk (by omega) he p))
        (Nat.le_of_not_gt (separate _ _ (by omega) hl p he))
    intro eq
    rw [eq]
    exact he
  intro n p
  have := (u n).mp p
  omega

end LangtonsAnt.Basin.Pier
