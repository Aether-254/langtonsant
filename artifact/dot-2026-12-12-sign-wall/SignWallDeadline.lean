import SignWallRect

/-!
# An explicit deadline for the last return

The deadline includes T plus the capacity of the padded
rectangle. A contact at b would occupy b−T+1 ticket slots
including both T and b. Thus at the deadline itself and
thereafter the head is already outside the original rectangle.
-/

namespace LangtonsAnt.SignTrace.Wall

def deadline (B : Rect) (T P : Nat) := T+copies P*B.area P

variable {s : State} {R : Board} {c : Bool} {X : List Point}
variable {T P a b i : Nat} {B : Rect}

theorem interval (h : Driven s X T P) (ha : T≤a) (hx : B.Covers X)
    (hl : B.Has (run s a).pos) (hr : B.Has (run s b).pos) (hab : a≤b) :
    b-a+1≤copies P*B.area P := by
  let I := (List.range (b-a+1)).map (a+·)
  have hd : I.Nodup := by
    apply List.pairwise_map.mpr
    exact List.nodup_range.imp (fun hh he => hh (Nat.add_left_cancel he))
  have ht : ∀ i∈I, T≤i ∧ (run s i).pos∈(B.pad P).grid := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := List.mem_range.mp hj
    exact ⟨by omega,grid_mem (control h ha hx hl hr (by omega) (by omega))⟩
  have hh := congestion h hd ht
  rw [size h hl] at hh
  simpa only [I,List.length_map,List.length_range] using hh

theorem last_return (h : Driven s X T P) (hx : B.Covers X)
    (ht : B.Has (run s T).pos) (hb : T≤b) (hr : B.Has (run s b).pos) :
    b<deadline B T P := by
  have := interval h (Nat.le_refl T) hx ht hr hb
  unfold deadline
  omega

theorem departed (h : Driven s X T P) (hx : B.Covers X)
    (ht : B.Has (run s T).pos) (hi : deadline B T P≤i) :
    ¬B.Has (run s i).pos := by
  have hh : T≤i := by unfold deadline at hi;omega
  exact fun hp => Nat.not_lt_of_ge hi (last_return h hx ht hh hp)

theorem aligned (hoff : Apart R plain X c) (hs : Repeats (signal R s) T P)
    (hp : 0<P) (hx : B.Covers X) (ht : B.Has (run s T).pos) (hi : deadline B T P≤i) :
    (signal R s i ^^ c)=readColor s i := by
  rw [←reads]
  exact outside hoff (fun hh => departed ⟨hp,R,c,hoff,hs⟩ hx ht hi (hx _ hh))

theorem highway (hoff : Apart R plain X c) (hs : Repeats (signal R s) T P)
    (hp : 0<P) (hx : B.Covers X) (ht : B.Has (run s T).pos) :
    ∃ v, HighwayFrom s (deadline B T P) P v := by
  apply highwayFrom_iff_reads.mpr
  intro i hi
  have hh : T≤i := by unfold deadline at hi;omega
  rw [←aligned hoff hs hp hx ht (by omega : deadline B T P≤i+P),
    ←aligned hoff hs hp hx ht hi,hs _ hh]

theorem explicit (h : Driven s X T P) (B : Rect) :
    deadline B T P=T+(if P%4=0 then P/2 else P)*(B.width+P)*(B.height+P) := by
  rw [deadline,cost_cases h,Rect.area,Nat.mul_assoc]

end LangtonsAnt.SignTrace.Wall
