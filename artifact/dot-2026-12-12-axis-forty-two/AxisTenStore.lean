import AxisTenMachine
import EightStore

/-! Each passive component tracks a normalized bitmap and two
non-overlapping ledgers of crossings. The active cell addressing
and the disjoint touched-site invariant use the eight-launch frame. -/

namespace LangtonsAnt.FreshPieces.Tenth

def ink (X Y : Int) (g : Nat) (r : Point) : Prop :=
  let q := rel X Y r
  0 ≤ q.1 ∧ q.1 < 16 ∧ -12 ≤ q.2 ∧ q.2 ≤ 9 ∧
    g.testBit (16*(q.2+12).toNat+q.1.toNat) = true

theorem live_place (X Y Z : Int) (g : Nat) (r : Point) (h : -52 ≤ Z-Y) :
    Eight.live X Y (place g (Z-Y)) r ↔ ink X Z g r := by
  simp only [Eight.live,Eight.Frame,ink,rel,place,Eight.cell,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,hx',hy⟩,hl,hu,hbit⟩
    refine ⟨hx,hx',by omega,by omega,?_⟩
    have he : 16*(r.2-Y+64).toNat+(r.1-X).toNat-16*(52+(Z-Y)).toNat =
        16*(r.2-Z+12).toNat+(r.1-X).toNat := by omega
    rwa [he] at hbit
  · rintro ⟨hx,hx',hl,hu,hbit⟩
    refine ⟨⟨hx,hx',by omega⟩,by omega,by omega,?_⟩
    have he : 16*(r.2-Y+64).toNat+(r.1-X).toNat-16*(52+(Z-Y)).toNat =
        16*(r.2-Z+12).toNat+(r.1-X).toNat := by omega
    rwa [he]

inductive Stash (X parity : Int) : Nat → Nat → Nat → Ink → Prop
  | nil : Stash X parity 0 0 0 (fun _ => False)
  | cons {k n r₂ r₅ g : Nat} {Y : Int} {P : Ink}
      (hk : 0 < k) (hg : Stored k g) (hy : (X+Y+1)%2 = parity)
      (hd : ∀ r, ink X Y (bits g) r → ¬ P r) (ht : Stash X parity n r₂ r₅ P) :
      Stash X parity (k+n) (two g+r₂) (five g+r₅) (fun r => ink X Y (bits g) r ∨ P r)

variable {n r₂ r₅ : Nat} {X Y parity : Int} {P : Ink} {p : Point}

theorem Stash.take (h : Stash X parity n r₂ r₅ P) (hp : P p) :
    ∃ (k m f₂ f₅ g : Nat) (Y : Int) (Q : Ink),
      0 < k ∧ k+m=n ∧ two g+f₂=r₂ ∧ five g+f₅=r₅ ∧ Stored k g ∧ (X+Y+1)%2=parity ∧
      ink X Y (bits g) p ∧ (∀ r, P r ↔ ink X Y (bits g) r ∨ Q r) ∧
      (∀ r, ink X Y (bits g) r → ¬ Q r) ∧ Stash X parity m f₂ f₅ Q := by
  induction h with
  | nil => contradiction
  | @cons k n r₂ r₅ g Y P hk hg hy hd ht ih =>
    rcases hp with hp|hp
    · exact ⟨k,n,r₂,r₅,g,Y,P,hk,rfl,rfl,rfl,hg,hy,hp,fun _ => Iff.rfl,hd,ht⟩
    · obtain ⟨j,m,f₂,f₅,b,Z,Q,hj,hm,hf₂,hf₅,hb,hz,hp,hq,hdis,ht'⟩ := ih hp
      refine ⟨j,k+m,two g+f₂,five g+f₅,b,Z,fun r => ink X Y (bits g) r ∨ Q r,hj,
        by omega,by omega,by omega,hb,hz,hp,?_,?_,.cons hk hg hy ?_ ht'⟩
      · intro r
        dsimp only
        rw [hq r]
        exact or_left_comm
      · intro r hr h
        rcases h with h|h
        · exact hd r h ((hq r).mpr (.inl hr))
        · exact hdis r hr h
      · intro r hr hr'
        exact hd r hr ((hq r).mpr (.inr hr'))

structure Linked (X Y parity : Int) (n r₂ r₅ : Nat) (s : State) (b : Nat) (P : Ink) : Prop where
  stash : Stash X parity n r₂ r₅ P
  disj : ∀ r, Eight.live X Y b r → ¬ P r
  board : ∀ r, X ≤ r.1 → (s.board r = true ↔ Eight.live X Y b r ∨ P r)

variable {s : State} {b : Nat}

theorem Linked.read (a : Linked X Y parity n r₂ r₅ s b P)
    (hf : Eight.Frame (rel X Y s.pos)) (hp : ¬ P s.pos) :
    s.board s.pos = b.testBit (Eight.cell (rel X Y s.pos)) := by
  have hx : X ≤ s.pos.1 := by simp only [Eight.Frame,rel] at hf; omega
  have h := a.board _ hx
  simp only [Eight.live,hf,true_and,hp,or_false] at h
  exact Bool.eq_iff_iff.mpr h

theorem Linked.step (a : Linked X Y parity n r₂ r₅ s b P) (hf : Eight.Frame (rel X Y s.pos))
    (hp : ¬ P s.pos) :
    Linked X Y parity n r₂ r₅ (LangtonsAnt.step s) (b ^^^ 2^Eight.cell (rel X Y s.pos)) P := by
  refine ⟨a.stash, ?_, ?_⟩
  · intro r hr
    rw [Eight.live_xor hf] at hr
    split at hr
    · subst r; exact hp
    · exact a.disj r hr
  · intro r hr
    change flip s.board s.pos r = true ↔ _
    rw [Eight.live_xor hf]
    by_cases he : r=s.pos
    · subst r
      have h := a.board _ hr
      simp only [hp,or_false] at h
      simp [flip_same,hp,←h]
    · rw [ite_eq_right he,flip_other _ he]
      exact a.board r hr

theorem Linked.merge {Z : Int} {g m f₂ f₅ : Nat} {Q : Ink}
    (a : Linked X Y parity n r₂ r₅ s b P) (hz : -52 ≤ Z-Y)
    (hq : ∀ r, P r ↔ ink X Z g r ∨ Q r)
    (hd : ∀ r, ink X Z g r → ¬ Q r) (ht : Stash X parity m f₂ f₅ Q) :
    Linked X Y parity m f₂ f₅ s (place g (Z-Y) ||| b) Q := by
  refine ⟨ht,?_,?_⟩
  · intro r hr
    rw [Eight.live_or,live_place X Y Z g r hz] at hr
    rcases hr with hr|hr
    · exact hd _ hr
    · exact fun h => a.disj _ hr ((hq r).mpr (.inr h))
  · intro r hr
    rw [a.board _ hr,hq,Eight.live_or,live_place X Y Z g r hz,or_assoc]
    exact or_left_comm


variable {u : Nat}

theorem split_piece {g : Nat} {Z : Int} {Q : Ink}
    (h : Eight.Clear X Y u P) (a : Linked X Y parity n r₂ r₅ s b P) (hz : -52 ≤ Z-Y)
    (hq : ∀ r, P r ↔ ink X Z g r ∨ Q r) :
    place g (Z-Y) &&& (b ||| u) = 0 ∧ Eight.Clear X Y u Q := by
  constructor
  · refine Eight.disj_zero X Y ?_
    intro r hr hr'
    have hp := (hq r).mpr (.inl ((live_place X Y Z g r hz).mp hr))
    rcases (Eight.live_or X Y b u r).mp hr' with hl|hl
    · exact a.disj r hl hp
    · exact h r hl hp
  · intro r hr hr'
    exact h _ hr ((hq r).mpr (.inr hr'))

#print axioms Stash.take
#print axioms Linked.step
#print axioms split_piece

end LangtonsAnt.FreshPieces.Tenth
