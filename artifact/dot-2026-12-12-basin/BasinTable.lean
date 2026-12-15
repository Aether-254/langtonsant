import BasinFour

/-!
# A five-height fixed-window machine

A launch is replayed until a checked return west, or a query outside
the permitted five heights in column X. The 9×11 frame is a constraint
on every internal step of every replay, not a hypothesis on the orbit.
-/
namespace LangtonsAnt.Basin

def slot (p : Point) : Nat := 9*(p.2+2).toNat+p.1.toNat

def Frame (p : Point) : Prop := 0≤p.1 ∧ p.1<9 ∧ -2≤p.2 ∧ p.2≤8

instance (p : Point) : Decidable (Frame p) := by unfold Frame; infer_instance

def tint (m : Nat) (p : Point) : Bool := if Frame p then m.testBit (slot p) else false

def Field (b : Board) (m : Nat) : Prop := ∀ p : Point, 0≤p.1 → b p=tint m p

def Stored (X Y : Int) (bank : List Nat) (a : Board) :=
  ∃ m ∈ bank, Field (view a X Y) m

def Inside (s : State) (N : Nat) (X Y : Int) :=
  ∀ z, Hit s N X z → Y≤z ∧ z≤Y+4

def roll (bank : List Nat) : Nat → Nat → Point → Direction → Bool
  | 0, _, _, _ => false
  | k+1, m, p, d =>
    if p.1<0 then bank.contains m
    else if p.1=0 ∧ (p.2<0 ∨ 4<p.2) then true
    else decide (Frame p) &&
      let e := turn (m.testBit (slot p)) d
      roll bank k (m ^^^ 2^slot p) (move p e) e

variable {s : State} {N t m f : Nat} {X Y : Int} {b : Board} {p q : Point}
  {d : Direction} {bank : List Nat}

theorem frame_eq (hp : Frame p) (hq : Frame q) : slot p = slot q ↔ q=p := by
  unfold Frame at hp hq
  unfold slot
  constructor
  · intro h; apply Prod.ext <;> omega
  · rintro rfl; rfl

theorem Field.update (h : Field b m) (hp : Frame p) :
    Field (flip b p) (m ^^^ 2^slot p) := by
  intro q hq
  rw [flip,h q hq]
  by_cases hi : Frame q
  · simp only [tint,ite_eq_left hi,Nat.testBit_xor,Nat.testBit_two_pow,frame_eq hp hi]
    by_cases he : q=p <;> simp [he]
  · have hne : q≠p := fun he => hi (he.symm ▸ hp)
    simp [tint,hi,hne]

theorem rollback (he : X+9≤(run s N).pos.1) (hs : Inside s N X Y)
    (hk : roll bank f m p d=true)
    (h : Log s N X Y t p d b) (hb : Field b m) :
    Return s N X (Stored X Y bank) t := by
  induction f generalizing t m p d b with
  | zero => simp [roll] at hk
  | succ f ih =>
    rw [roll] at hk
    split at hk
    · rename_i hw
      refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,by simpa using hk,?_⟩
      exact fun q hq => (h.ink q).trans (hb q hq)
    split at hk
    · rename_i ho
      have hh := hs _ (h.hit he ho.1)
      omega
    rw [Bool.and_eq_true,decide_eq_true_eq] at hk
    have hm := hk.1
    have hc : b p=m.testBit (slot p) := by rw [hb p hm.1,tint,ite_eq_left hm]
    obtain ⟨u,hu,ht,hw,hr⟩ := ih hk.2 (h.on he hc hm.2.1) (hb.update hm)
    exact ⟨u,by omega,ht,hw,hr⟩

def Valid (bank : List Nat) (a : Int) : Bool :=
  bank.contains 0 && bank.all fun m => (List.range 5).all fun i =>
    if (i:Int)%2=a then roll bank 126 m (0,(i:Int)) .east else true

theorem narrow (hs : s.pos.1<X) (hc : Clear s X) (he : X+9≤(run s N).pos.1)
    (hi : Inside s N X Y) (hv : Valid bank ((axisParity s-X-Y-1)%2)=true) : False := by
  simp only [Valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  apply blockade hs he (Stored X Y bank)
  · refine ⟨0,by simpa using hv.1,?_⟩
    intro q hq
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    simp [view,hc _ hx,tint]
  · rintro a b ⟨m,hm,ha⟩ hab
    refine ⟨m,hm,?_⟩
    intro q hq
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    rw [view,←hab _ hx]
    exact ha q hq
  · rintro t ht hx hd ⟨m,hm,hb⟩
    let j := (run s t).pos.2-Y
    have hh : Log s N X Y t (0,j) .east (view (run s t).board X Y) := by
      refine ⟨ht,?_,hd,fun _ => rfl⟩
      apply Prod.ext <;> dsimp [vec,j] <;> omega
    have hj := hi _ (hh.hit he rfl)
    dsimp only at hj
    have ha := east_parity hx hd
    have hj' : (j.toNat:Int)=j := by omega
    have hp : j%2=(axisParity s-X-Y-1)%2 := by unfold j; omega
    have hk := hv.2 m hm j.toNat (by omega)
    rw [hj',ite_eq_left hp] at hk
    exact rollback he hi hk hh hb

end LangtonsAnt.Basin
