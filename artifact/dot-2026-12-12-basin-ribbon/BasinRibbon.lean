import BasinBlock

/-!
# Tracking eight specified rows of the following column

The current column permits six heights starting at Y. The target
rows at the next column start at Y+a−1, where a is the entrance
parity relative to Y. Replays stop if all eight marked queries
have occurred, or on a contradiction of the current band.
-/
namespace LangtonsAnt.Basin.Ribbon

def room (p : Point) : Prop := 0≤p.1 ∧ p.1<9 ∧ -3≤p.2 ∧ p.2≤8
instance (p : Point) : Decidable (room p) := by unfold room;infer_instance

def cell (p : Point) : Nat := 9*(p.2+3).toNat+p.1.toNat
def ink (m : Nat) (p : Point) := if room p then m.testBit (cell p) else false
def BoardOK (b : Board) (m : Nat) : Prop := ∀ p : Point, 0≤p.1 → b p=ink m p

def mark (a : Int) (u : Nat) (p : Point) :=
  if p.1=1 ∧ 0≤p.2+1-a ∧ p.2+1-a<8 then u ||| 2^(p.2+1-a).toNat else u

def Paid (s : State) (N : Nat) (X Y a : Int) (u : Nat) :=
  ∀ j : Nat, j<8 → u.testBit j=true → Hit s N (X+1) (Y+a-1+j)

def Eight (s : State) (N : Nat) (X Y a : Int) :=
  ∀ j : Nat, j<8 → Hit s N (X+1) (Y+a-1+j)

abbrev Bank := List (Nat × Nat)

def Table (s : State) (N : Nat) (X Y a : Int) (bank : Bank) (b : Board) :=
  ∃ m u, (m,u)∈bank ∧ BoardOK (view b X Y) m ∧ Paid s N X Y a u

def travel (bank : Bank) (a : Int) : Nat → Nat → Nat → Point → Direction → Bool
  | 0, _, _, _, _ => false
  | k+1, m, u, p, d =>
    if u=255 then true
    else if p.1<0 then bank.contains (m,u)
    else if p.1=0 ∧ (p.2<0 ∨ 5<p.2) then true
    else decide (room p) &&
      let e := turn (m.testBit (cell p)) d
      travel bank a k (m ^^^ 2^cell p) (mark a u p) (move p e) e

def accepts (bank : Bank) (a : Int) (z : Nat × Nat) :=
  (List.range 6).all fun i =>
    if (i:Int)%2=a then travel bank a 140 z.1 z.2 (0,(i:Int)) .east else true

def Valid (bank : Bank) (a : Int) :=
  bank.contains (0,0) && bank.all (accepts bank a)

variable {s : State} {N t m u k : Nat} {X Y a : Int} {b : Board} {p q : Point}
  {d : Direction} {bank : Bank}

theorem room_eq (hp : room p) (hq : room q) : cell p = cell q ↔ q=p := by
  unfold room at hp hq
  unfold cell
  constructor
  · intro h; apply Prod.ext <;> omega
  · rintro rfl; rfl

theorem BoardOK.change (h : BoardOK b m) (hp : room p) :
    BoardOK (flip b p) (m ^^^ 2^cell p) := by
  intro q hq
  rw [flip,h q hq]
  by_cases hi : room q
  · simp only [ink,ite_eq_left hi,Nat.testBit_xor,Nat.testBit_two_pow,room_eq hp hi]
    by_cases he : q=p <;> simp [he]
  · have hne : q≠p := fun he => hi (he.symm ▸ hp)
    simp [ink,hi,hne]

theorem Paid.step (h : Paid s N X Y a u) (hh : Log s N X Y t p d b)
    (he : X+9≤(run s N).pos.1) (hp : room p) : Paid s N X Y a (mark a u p) := by
  intro j hj hw
  rw [mark] at hw
  split at hw
  · rename_i hrow
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hw
    rcases hw with h'|h'
    · exact h j hj h'
    · refine ⟨t,hh.before he hp.2.1,?_⟩
      rw [hh.here,vec]
      simp only [Prod.mk.injEq]
      omega
  · exact h j hj hw

theorem Paid.all (h : Paid s N X Y a 255) : Eight s N X Y a := by
  intro j hj
  apply h j hj
  have : ∀ i : Fin 8, (255:Nat).testBit i.val=true := by decide
  exact this ⟨j,hj⟩

theorem sound (he : X+9≤(run s N).pos.1) (hs : Band s N X Y 5)
    (no : ¬Eight s N X Y a) (hk : travel bank a k m u p d=true)
    (h : Log s N X Y t p d b) (hb : BoardOK b m) (hu : Paid s N X Y a u) :
    Return s N X (Table s N X Y a bank) t := by
  induction k generalizing t m u p d b with
  | zero => simp [travel] at hk
  | succ k ih =>
    rw [travel] at hk
    split at hk
    · rename_i hu'; rw [hu'] at hu; exact False.elim (no hu.all)
    split at hk
    · rename_i hw
      refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,u,by simpa using hk,?_,hu⟩
      exact fun q hq => (h.ink q).trans (hb q hq)
    split at hk
    · rename_i ho
      have hh := hs _ (h.hit he ho.1)
      omega
    rw [Bool.and_eq_true,decide_eq_true_eq] at hk
    have hm := hk.1
    have hc : b p=m.testBit (cell p) := by rw [hb p hm.1,ink,ite_eq_left hm]
    obtain ⟨j,hj,ht,hw,hr⟩ :=
      ih hk.2 (h.on he hc hm.2.1) (hb.change hm) (hu.step h he hm)
    exact ⟨j,by omega,ht,hw,hr⟩

theorem guaranteed (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (hi : Band s N X Y 5) (ha : (axisParity s-X-Y-1)%2=a)
    (hv : Valid bank a=true) : Eight s N X Y a := by
  apply Classical.byContradiction
  intro no
  simp only [Valid,Bool.and_eq_true,List.all_eq_true,accepts,List.mem_range] at hv
  apply blockade hs he (Table s N X Y a bank)
  · refine ⟨0,0,by simpa using hv.1,?_,?_⟩
    · intro q hq
      have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
      simp [view,hc _ hx,ink]
    · intro j _ hj; simp at hj
  · rintro a b ⟨m,u,hm,ha',hu⟩ hab
    refine ⟨m,u,hm,?_,hu⟩
    intro q hq
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    rw [view,←hab _ hx]
    exact ha' q hq
  · rintro t ht hx hd ⟨m,u,hm,hb,hu⟩
    let j := (run s t).pos.2-Y
    have hh : Log s N X Y t (0,j) .east (view (run s t).board X Y) := by
      refine ⟨ht,?_,hd,fun _ => rfl⟩
      apply Prod.ext <;> dsimp [vec,j] <;> omega
    have hj := hi _ (hh.hit he rfl)
    dsimp only at hj
    have hm' := east_parity hx hd
    have hj' : (j.toNat:Int)=j := by omega
    have hp : j%2=a := by unfold j; omega
    have hk := hv.2 (m,u) hm j.toNat (by omega)
    rw [hj',ite_eq_left hp] at hk
    exact sound he hi no hk hh hb hu

end LangtonsAnt.Basin.Ribbon
