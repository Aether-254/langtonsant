import BasinShelfWindow

/-!
# Finite, prefix-local cone slopes

For a pair of columns x≤t only the samples from x through t+11
need be thin. The proof descends by one or two columns, independent
of the order of the two recorded poses. At the left endpoint the
opposite corner saves a unit without requiring a plateau in range.
-/
namespace LangtonsAnt.Basin.Cone.Shelf
open Grid

def BandGap (s : State) (N : Nat) (x t : Int) : Prop :=
  ∃ i j, i<j ∧ j<N ∧ x≤(run s i).pos.1 ∧ (run s i).pos.1<t+12 ∧
    (run s i).pos.1=(run s j).pos.1 ∧ 9≤((run s j).pos.2-(run s i).pos.2).natAbs

structure Band (s : State) (N : Nat) (A B : Int) : Prop where
  side : s.pos.1<A
  blank : Clear s A
  target : B+12≤(run s N).pos.1
  small : ¬BandGap s N A B

variable {s : State} {N : Nat} {A B x y z t : Int} {q : Bool}

theorem Band.no_gap (h : Band s N A B) (hx : A≤x) (hx' : x≤B) : ¬Gap s N x := by
  rintro ⟨i,j,hi,hj,hl,hr,hp⟩
  exact h.small ⟨i,j,hi,hj,by omega,by omega,hp⟩

theorem Band.narrow (h : Band s N A B) (hx : A≤x) (hx' : x≤B) :
    Narrow s N x := narrow_of_no_gap (h.no_gap hx hx')

theorem Band.previous (h : Band s N A B) (tab : Closed 8 q)
    (hx : A≤x) (hx' : x<B) (hy : Sample s N q (x+1) y) :
    ∃ z, Sample s N q x z ∧ z≤y+2 := by
  have hs := h.side
  have he := h.target
  have hh := (alternative tab (by omega) (fun p hp => h.blank _ (by omega))
    (by omega) hy).resolve_right (h.no_gap (by omega) (by omega))
  rwa [Nearby,show x+1-1=x by omega] at hh

theorem Band.double (h : Band s N A B) (tab : Closed 8 q)
    (hx : A≤x) (hx' : x<B) (hz : Sample s N q (x+1) z)
    (hm : ∀ y, Sample s N q x y → z+2≤y) :
    Sample s N q (x-1) (z+2) ∧ ∀ y, Sample s N q x y → y≤z+9 := by
  have hs := h.side
  have he := h.target
  have hw {a} (ha : A≤a) : Clear s a := fun p hp => h.blank _ (by omega)
  have h₁ : Mark s q (x+1) z := by
    apply mark hz (by omega) (hw (by omega)) (by omega)
    · intro hu
      obtain ⟨a,ha,hu⟩ := h.previous tab hx hx' hu
      have := hm a ha
      omega
    rw [show x+1-1=x by omega]
    exact fun hu => by have := hm _ hu;omega
  obtain ⟨a,ha,hu⟩ := h.previous tab hx hx' hz
  have := hm a ha
  rw [show a=z+2 by omega] at ha
  constructor
  · apply Classical.byContradiction
    intro hn
    apply h₁.before.1
    exact mark ha (by omega) (hw hx) (by omega) (fun hu => by have := hm _ hu;omega) hn
  intro y hy
  have ht := h.narrow hx (by omega)
  have ht' := h.narrow (x:=x+1) (by omega) (by omega)
  have := ht.signed ha hy
  by_cases hh : y=z+10
  · rw [hh] at hy
    apply False.elim
    apply h₁.before.2
    exact corner hy (by omega) (hw hx) (by omega)
      (.inr ⟨fun hu => by have := ht.signed ha hu;omega,
        fun hu => by have := ht'.signed hz hu;omega⟩)
  omega

theorem Band.slope (h : Band s N A B) (tab : Closed 8 q)
    (hx : A≤x) (hu : x≤t) (hr : t≤B) (hy : Sample s N q x y)
    (hz : Sample s N q t z) : x+y≤t+z+8 := by
  generalize he : (t-x).toNat=n
  induction n using Nat.strongRecOn generalizing t z with
  | ind n ih =>
    by_cases hh : x=t
    · subst t
      have := (h.narrow hx hr).signed hz hy
      omega
    let b := t-1
    have hb : x≤b := by unfold b;omega
    rw [show t=b+1 by unfold b;omega] at hz
    by_cases hm : ∃ a, Sample s N q b a ∧ a≤z+1
    · obtain ⟨a,ha,hz⟩ := hm
      have := ih (b-x).toNat (by unfold b;omega) hb (by unfold b;omega) ha rfl
      unfold b at *;omega
    have hm' (a) (ha : Sample s N q b a) : z+2≤a :=
      Int.le_of_not_gt fun hh => hm ⟨a,ha,by omega⟩
    obtain ⟨hw,he'⟩ := h.double tab (by omega) (by unfold b;omega) hz hm'
    by_cases heq : x=b
    · rw [heq] at hy
      have := he' _ hy
      unfold b at *;omega
    have := ih (b-1-x).toNat (by unfold b;omega)
      (show x≤b-1 by omega) (by unfold b;omega) hw rfl
    unfold b at *;omega

end LangtonsAnt.Basin.Cone.Shelf
