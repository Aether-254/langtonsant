import BasinTierPair

/-!
# A three-column prefix of the real coloring

The finite machine reuses the nine-column bit numbering but commits
only to the first three columns. Every simulated read satisfies
0≤x<3, or ends as a return west or a contradiction of the four-row
hypothesis in the first column. No farther color is assumed white.
-/
namespace LangtonsAnt.Basin.Tier

def Local (b : Board) (m : Nat) : Prop :=
  ∀ p : Point, 0≤p.1 → p.1<3 → b p=tint m p

def Stored (X Y : Int) (bank : List Nat) (a : Board) :=
  ∃ m ∈ bank, Local (view a X Y) m

def Narrow (s : State) (N : Nat) (X Y : Int) :=
  ∀ z, Hit s N X z → Y≤z ∧ z≤Y+3

def chase (bank : List Nat) : Nat → Nat → Point → Direction → Bool
  | 0, _, _, _ => false
  | k+1, m, p, d =>
    if p.1<0 then bank.contains m
    else if p.1=0 ∧ (p.2<0 ∨ 3<p.2) then true
    else decide (Frame p ∧ p.1<3) &&
      let e := turn (m.testBit (slot p)) d
      chase bank k (m ^^^ 2^slot p) (move p e) e

variable {s : State} {N t m f : Nat} {X Y : Int} {b : Board} {p q : Point}
  {d : Direction} {bank : List Nat}

theorem Local.update (h : Local b m) (hp : Frame p) :
    Local (flip b p) (m ^^^ 2^slot p) := by
  intro q hq hq'
  rw [flip,h q hq hq']
  exact Field.update (b:=tint m) (m:=m) (fun _ _ => rfl) hp q hq

theorem rollback (he : X+3≤(run s N).pos.1) (hs : Narrow s N X Y)
    (hk : chase bank f m p d=true)
    (h : Log s N X Y t p d b) (hb : Local b m) :
    Return s N X (Stored X Y bank) t := by
  induction f generalizing t m p d b with
  | zero => simp [chase] at hk
  | succ f ih =>
    rw [chase] at hk
    split at hk
    · rename_i hw
      refine ⟨t,Nat.le_refl _,h.time,h.west hw,m,by simpa using hk,?_⟩
      exact fun q hq hq' => (h.ink q).trans (hb q hq hq')
    split at hk
    · rename_i ho
      have hh := hs _ (mark h (by omega) ho.1)
      omega
    rw [Bool.and_eq_true,decide_eq_true_eq] at hk
    have hm := hk.1.1
    have hh := hk.1.2
    have hc : b p=m.testBit (slot p) := by rw [hb p hm.1 hh,tint,ite_eq_left hm]
    obtain ⟨u,hu,ht,hw,hr⟩ := ih hk.2 (tick h (by omega) hc) (hb.update hm)
    exact ⟨u,by omega,ht,hw,hr⟩

def Valid (bank : List Nat) (a : Int) : Bool :=
  bank.contains 0 && bank.all fun m => (List.range 4).all fun i =>
    if (i:Int)%2=a then chase bank 14 m (0,(i:Int)) .east else true

theorem narrow (hs : s.pos.1<X) (hc : Slab s X 3) (he : X+3≤(run s N).pos.1)
    (hi : Narrow s N X Y) (hv : Valid bank ((axisParity s-X-Y-1)%2)=true) : False := by
  simp only [Valid,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hv
  apply sweep (N:=N) hs (by omega) (Stored X Y bank)
  · refine ⟨0,by simpa using hv.1,?_⟩
    intro q hq hq'
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    simp [view,hc _ hx (by dsimp [vec];omega),tint]
  · rintro a b ⟨m,hm,ha⟩ hab
    refine ⟨m,hm,?_⟩
    intro q hq hq'
    have hx : X≤(vec X Y q).1 := by dsimp [vec]; omega
    rw [view,←hab _ hx]
    exact ha q hq hq'
  · rintro t ht hx hd ⟨m,hm,hb⟩
    let j := (run s t).pos.2-Y
    have hh : Log s N X Y t (0,j) .east (view (run s t).board X Y) := by
      refine ⟨ht,?_,hd,fun _ => rfl⟩
      apply Prod.ext <;> dsimp [vec,j] <;> omega
    have hj := hi _ (mark hh (by omega) rfl)
    dsimp only at hj
    have ha := east_parity hx hd
    have hj' : (j.toNat:Int)=j := by omega
    have hp : j%2=(axisParity s-X-Y-1)%2 := by unfold j; omega
    have hk := hv.2 m hm j.toNat (by omega)
    rw [hj',ite_eq_left hp] at hk
    exact rollback he hi hk hh hb


def low : List Nat := [0x0,0x1008000000,0x403008000000]

def high : List Nat := [0x0,0x8040000,0x201000000000,0x2018040000,0x201008040000,
  0x203018040000,0x200000040000,0x202010040000]

theorem low_valid : Valid low 0=true := by decide +kernel
theorem high_valid : Valid high 1=true := by decide +kernel

theorem escapes_four (hs : s.pos.1<X) (hc : Slab s X 3)
    (he : X+3≤(run s N).pos.1) : ¬Narrow s N X Y := by
  intro hi
  rcases show (axisParity s-X-Y-1)%2=0 ∨ (axisParity s-X-Y-1)%2=1 by omega with h|h
  · exact narrow (bank:=low) hs hc he hi (by rw [h]; exact low_valid)
  · exact narrow (bank:=high) hs hc he hi (by rw [h]; exact high_valid)

end LangtonsAnt.Basin.Tier
