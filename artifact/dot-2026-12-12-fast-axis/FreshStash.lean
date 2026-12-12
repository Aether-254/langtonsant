import FreshMachine

namespace LangtonsAnt.FreshPieces

abbrev Ink := Point → Prop

def rel (X Y : Int) (p : Point) : Point := (p.1-X,p.2-Y)

def ink (X Y : Int) (g : Nat) (r : Point) : Prop :=
  let q := rel X Y r
  0 ≤ q.1 ∧ q.1 < 8 ∧ -10 ≤ q.2 ∧ q.2 ≤ 9 ∧
    g.testBit (8*(q.2+10).toNat+q.1.toNat) = true

def Frame (q : Point) : Prop := 0 ≤ q.1 ∧ q.1 < 8 ∧ -32 ≤ q.2

def live (X Y : Int) (b : Nat) (r : Point) : Prop :=
  Frame (rel X Y r) ∧ b.testBit (cell (rel X Y r)) = true

inductive Stash (lib : Pool) (X parity : Int) : Nat → Ink → Prop
  | nil : Stash lib X parity 0 (fun _ => False)
  | cons {k n : Nat} {g : Nat} {Y : Int} {P : Ink}
      (hk : 0 < k) (hg : g ∈ lib k) (hy : (X+Y+1)%2 = parity)
      (hd : ∀ r, ink X Y g r → ¬ P r) (ht : Stash lib X parity n P) :
      Stash lib X parity (k+n) (fun r => ink X Y g r ∨ P r)

variable {lib : Pool} {n k c : Nat} {X Y parity : Int} {P : Ink} {p : Point}

theorem Stash.take (h : Stash lib X parity n P) (hp : P p) :
    ∃ (k m : Nat) (g : Nat) (Y : Int) (Q : Ink),
      0 < k ∧ k+m=n ∧ g ∈ lib k ∧ (X+Y+1)%2=parity ∧ ink X Y g p ∧
      (∀ r, P r ↔ ink X Y g r ∨ Q r) ∧
      (∀ r, ink X Y g r → ¬ Q r) ∧ Stash lib X parity m Q := by
  induction h with
  | nil => contradiction
  | @cons k n g Y P hk hg hy hd ht ih =>
    rcases hp with hp|hp
    · exact ⟨k,n,g,Y,P,hk,rfl,hg,hy,hp,fun _ => Iff.rfl,hd,ht⟩
    · obtain ⟨j,m,b,Z,Q,hj,hm,hb,hz,hp,hq,hdis,ht'⟩ := ih hp
      refine ⟨j,k+m,b,Z,fun r => ink X Y g r ∨ Q r,hj,by omega,hb,hz,hp,?_,?_,
        .cons hk hg hy ?_ ht'⟩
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


theorem live_place (X Y Z : Int) (g : Nat) (r : Point) (h : -22 ≤ Z-Y) :
    live X Y (place g (Z-Y)) r ↔ ink X Z g r := by
  simp only [live,Frame,ink,rel,place,cell,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,hx',hy⟩,hl,hu,hbit⟩
    refine ⟨hx,hx',by omega,by omega,?_⟩
    have he : 8*(r.2-Y+32).toNat+(r.1-X).toNat-8*(22+(Z-Y)).toNat =
        8*(r.2-Z+10).toNat+(r.1-X).toNat := by omega
    rwa [he] at hbit
  · rintro ⟨hx,hx',hl,hu,hbit⟩
    refine ⟨⟨hx,hx',by omega⟩,by omega,by omega,?_⟩
    have he : 8*(r.2-Y+32).toNat+(r.1-X).toNat-8*(22+(Z-Y)).toNat =
        8*(r.2-Z+10).toNat+(r.1-X).toNat := by omega
    rwa [he]

theorem live_or (X Y : Int) (a b : Nat) (r : Point) :
    live X Y (a ||| b) r ↔ live X Y a r ∨ live X Y b r := by
  simp only [live,Nat.testBit_or,Bool.or_eq_true,and_or_left]

theorem disj_zero (X Y : Int) {a b : Nat}
    (hd : ∀ r, live X Y a r → ¬ live X Y b r) : a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  let r : Point := (X+(i%8:Nat),Y+(i/8:Nat)-32)
  have hf : Frame (rel X Y r) := by simp only [r,Frame,rel]; omega
  have hi : cell (rel X Y r) = i := by simp only [r,cell,rel]; omega
  have h : ¬(a.testBit i = true ∧ b.testBit i = true) := by
    rintro ⟨ha,hb⟩
    exact hd r ⟨hf,hi.symm ▸ ha⟩ ⟨hf,hi.symm ▸ hb⟩
  simp [Nat.testBit_and,←Bool.not_eq_true,h]

theorem cell_inj {p q : Point} (hp : Frame p) (hq : Frame q) :
    cell p = cell q ↔ p=q := by
  unfold Frame at *
  unfold cell
  rw [Prod.ext_iff]
  omega

structure Linked (lib : Pool) (X Y parity : Int) (n : Nat) (s : State) (b : Nat) (P : Ink) : Prop where
  stash : Stash lib X parity n P
  disj : ∀ r, live X Y b r → ¬ P r
  board : ∀ r, X ≤ r.1 → (s.board r = true ↔ live X Y b r ∨ P r)

variable {s : State} {b : Nat}

theorem rel_inj (X Y : Int) (p q : Point) : rel X Y p = rel X Y q ↔ p = q := by
  simp [rel,Prod.ext_iff]

theorem live_xor {r : Point} (hf : Frame (rel X Y p)) :
    live X Y (b ^^^ 2^cell (rel X Y p)) r ↔
      if r=p then ¬ live X Y b p else live X Y b r := by
  by_cases he : r=p
  · subst r
    simp [live,hf,Nat.testBit_xor]
  · by_cases hr : Frame (rel X Y r)
    · have hne : cell (rel X Y p) ≠ cell (rel X Y r) := by
        intro h
        exact he ((rel_inj X Y _ _).mp ((cell_inj hf hr).mp h)).symm
      simp [he,live,Nat.testBit_xor,hne]
    · simp [he,live,hr]

theorem Linked.read (a : Linked lib X Y parity n s b P)
    (hf : Frame (rel X Y s.pos)) (hp : ¬ P s.pos) :
    s.board s.pos = b.testBit (cell (rel X Y s.pos)) := by
  have hx : X ≤ s.pos.1 := by simp only [Frame,rel] at hf; omega
  have h := a.board _ hx
  simp only [live,hf,true_and,hp,or_false] at h
  exact Bool.eq_iff_iff.mpr h

theorem Linked.step (a : Linked lib X Y parity n s b P) (hf : Frame (rel X Y s.pos))
    (hp : ¬ P s.pos) :
    Linked lib X Y parity n (LangtonsAnt.step s) (b ^^^ 2^cell (rel X Y s.pos)) P := by
  refine ⟨a.stash, ?_, ?_⟩
  · intro r hr
    rw [live_xor hf] at hr
    split at hr
    · subst r; exact hp
    · exact a.disj r hr
  · intro r hr
    change flip s.board s.pos r = true ↔ _
    rw [live_xor hf]
    by_cases he : r=s.pos
    · subst r
      have h := a.board _ hr
      simp only [hp,or_false] at h
      simp [flip_same,hp,←h]
    · rw [ite_eq_right he,flip_other _ he]
      exact a.board r hr

theorem Linked.merge {Z : Int} {g m : Nat} {Q : Ink}
    (a : Linked lib X Y parity n s b P) (hz : -22 ≤ Z-Y)
    (hq : ∀ r, P r ↔ ink X Z g r ∨ Q r)
    (hd : ∀ r, ink X Z g r → ¬ Q r) (ht : Stash lib X parity m Q) :
    place g (Z-Y) &&& b = 0 ∧ Linked lib X Y parity m s (place g (Z-Y) ||| b) Q := by
  constructor
  · refine disj_zero X Y ?_
    intro r hr hr'
    exact a.disj _ hr' ((hq r).mpr (.inl ((live_place X Y Z g r hz).mp hr)))
  refine ⟨ht,?_,?_⟩
  · intro r hr
    rw [live_or,live_place X Y Z g r hz] at hr
    rcases hr with hr|hr
    · exact hd _ hr
    · exact fun h => a.disj _ hr ((hq r).mpr (.inr h))
  · intro r hr
    rw [a.board _ hr,hq,live_or,live_place X Y Z g r hz,or_assoc]
    exact or_left_comm

theorem Linked.choose (a : Linked lib X Y parity n s b P)
    (hy : (X+Y+1)%2=parity) (hc : c+n ≤ 6) (hf : Frame (rel X Y s.pos))
    (hl : -12 ≤ s.pos.2-Y) :
    ∃ (k m x : Nat) (Q : Ink), c ≤ k ∧ k+m = c+n ∧
      Linked lib X Y parity m s x Q ∧ ¬ Q s.pos ∧
      ∀ next, attachments lib c b (rel X Y s.pos) next = true → next k x = true := by
  by_cases h : P s.pos
  · obtain ⟨j,m,g,Z,Q,hj,hm,hg,hz,hp,hq,hd,ht⟩ := a.stash.take h
    have hh := hp
    simp only [ink,rel] at hh
    obtain ⟨_,_,hlo,hhi,hbit⟩ := hh
    obtain ⟨hdis,hlinked⟩ := a.merge (by omega) hq hd ht
    refine ⟨c+j,m,place g (Z-Y) ||| b,Q,by omega,by omega,hlinked,hd _ hp,?_⟩
    intro next ha
    have hn : b.testBit (cell (rel X Y s.pos)) = false := by
      exact Bool.eq_false_iff.mpr (fun hb => a.disj _ ⟨hf,hb⟩ h)
    simp only [attachments,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,hn,
      show c ≠ 6 by omega, Bool.false_eq_true,false_or] at ha
    have h₁ := List.all_eq_true.mp ha.1 (j-1) (List.mem_range.mpr (by omega))
    rw [show j-1+1=j by omega] at h₁
    have h₂ := List.all_eq_true.mp h₁ g hg
    let i := ((s.pos.2-Z+10)/2).toNat
    have hi : i<10 := by dsimp [i]; omega
    have hy' : 2*(i:Int)+(s.pos.2-Y)%2-10=s.pos.2-Z := by dsimp [i]; omega
    have h₃ := List.all_eq_true.mp h₂ i (List.mem_range.mpr hi)
    simp only [rel,hy',show s.pos.2-Y-(s.pos.2-Z) = Z-Y by omega,hbit,hdis] at h₃
    exact h₃
  · exact ⟨c,n,b,P,Nat.le_refl _,rfl,a,h,fun _ ha => (Bool.and_eq_true_iff.mp ha).2⟩

theorem Linked.close (a : Linked lib X Y parity n s b P)
    (hy : (X+Y+1)%2=parity) (hc : 0<c) (hg : ∃ g, g ∈ lib c ∧ b=place g 0) :
    ∃ Q, Stash lib X parity (c+n) Q ∧
      ∀ r, X ≤ r.1 → (s.board r=true ↔ Q r) := by
  obtain ⟨g,hg,heq⟩ := hg
  have hv (r : Point) : live X Y b r ↔ ink X Y g r := by
    rw [heq]
    simpa only [Int.sub_self] using live_place X Y Y g r (by omega)
  exact ⟨_,.cons hc hg hy (fun r hr => a.disj r ((hv r).mpr hr)) a.stash,
    fun r hr => (a.board r hr).trans (or_congr (hv r) Iff.rfl)⟩

#print axioms Linked.choose
#print axioms Linked.close

end LangtonsAnt.FreshPieces
