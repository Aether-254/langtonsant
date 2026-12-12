import ElevenFrame

/-! Soundness of a packed horizontal / vertical pair. -/

namespace LangtonsAnt.Oblique.Eleven
namespace Frame
variable {F : Frame} {s : State} {b : Nat} {e n : Bool}

def horiz (east : Bool) : Direction := if east then .east else .west
def vert (north : Bool) : Direction := if north then .north else .south

theorem vertical (hx : F.X ≤ s.pos.1) (hp : F.fits s.pos)
    (hb : F.Tracks s.board b) (hd : s.dir = horiz e) :
    let x := (s.pos.1-F.X).toNat
    let z := (F.z s.pos).toNat
    let n := rise e b x z
    (step s).dir = vert n ∧ (step s).pos.1 = s.pos.1 ∧
    (F.z (step s).pos).toNat = vz n z ∧ F.Tracks (step s).board (bump b x z) := by
  have hl := limits hp
  have he : (step s).dir = vert (rise e b (s.pos.1-F.X).toNat (F.z s.pos).toNat) := by
    change turn (s.board s.pos) s.dir = vert (e == b.testBit (F.lane s.pos))
    rw [←hb s.pos hx hp,hd]
    cases e <;> cases s.board s.pos <;> rfl
  refine ⟨he,?_,?_,hb.flip_at hx hp⟩
  · change (move s.pos (step s).dir).1 = _
    rw [he]
    unfold vert
    split <;> rfl
  · change (F.z (move s.pos (step s).dir)).toNat = _
    rw [he]
    generalize rise e b (s.pos.1-F.X).toNat (F.z s.pos).toNat = a
    unfold z rank at hl ⊢
    cases a <;> simp only [vert,vz,↓reduceIte,Bool.false_eq_true,move] <;> omega

theorem horizontal (hx : F.X ≤ s.pos.1) (hp : F.fits s.pos)
    (hb : F.Tracks s.board b) (hd : s.dir = vert n) :
    let x := (s.pos.1-F.X).toNat
    let z := (F.z s.pos).toNat
    let e := along n b x z
    (step s).dir = horiz e ∧ (step s).pos.1 = s.pos.1 + (if e then 1 else -1) ∧
    (F.z (step s).pos).toNat = hz F.q e z ∧ F.Tracks (step s).board (bump b x z) := by
  have hl := limits hp
  have he : (step s).dir = horiz (along n b (s.pos.1-F.X).toNat (F.z s.pos).toNat) := by
    change turn (s.board s.pos) s.dir = horiz (n != b.testBit (F.lane s.pos))
    rw [←hb s.pos hx hp,hd]
    cases n <;> cases s.board s.pos <;> rfl
  refine ⟨he,?_,?_,hb.flip_at hx hp⟩
  · change (move s.pos (step s).dir).1 = _
    rw [he]
    generalize along n b (s.pos.1-F.X).toNat (F.z s.pos).toNat = a
    cases a <;> simp [horiz,move] <;> omega
  · change (F.z (move s.pos (step s).dir)).toNat = _
    rw [he]
    generalize along n b (s.pos.1-F.X).toNat (F.z s.pos).toNat = a
    unfold z rank at hl ⊢
    cases a <;> cases hq : F.q <;> simp [horiz,hz,move,hq] at hl ⊢ <;> omega

theorem pair (hx : F.X ≤ s.pos.1) (hp : F.fits s.pos) (hv : F.fits (step s).pos)
    (hb : F.Tracks s.board b) (hd : s.dir = horiz e) :
    let x := (s.pos.1-F.X).toNat
    let z := (F.z s.pos).toNat
    let n := rise e b x z
    let v := vz n z
    let c := bump b x z
    let a := along n c x v
    (step s).pos.1 = s.pos.1 ∧ (F.z (step s).pos).toNat = v ∧
    (step (step s)).dir = horiz a ∧
    (step (step s)).pos.1 = s.pos.1 + (if a then 1 else -1) ∧
    (F.z (step (step s)).pos).toNat = hz F.q a v ∧
    F.Tracks (step (step s)).board (bump c x v) := by
  obtain ⟨hn,he,hr,hc⟩ := vertical hx hp hb hd
  have ht := horizontal (by rw [he]; exact hx : F.X ≤ (step s).pos.1) hv hc hn
  dsimp only at ht
  rw [he,hr] at ht
  exact ⟨he,hr,ht⟩

end Frame
end LangtonsAnt.Oblique.Eleven
