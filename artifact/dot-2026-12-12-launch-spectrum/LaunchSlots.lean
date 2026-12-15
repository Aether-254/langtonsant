import LaunchBill

/-!
# Computing the off-path cells in two boxes

The standard future is a union of 104 arithmetic rays. Given a site
and a phase j, the horizontal coordinate determines the only possible
ray index. Thus live membership, even though defined with an unbounded
time quantifier, is decidable. The remaining common area in two squares
is computed as a finite duplicate-free list.
-/
namespace LangtonsAnt.Onset.Cost

def indexFor (j : Nat) (p : Point) := ((dial j).1-p.1).toNat/2

def RayHit (i : Nat) (p : Point) :=
  ∃ j : Fin 104, i≤j.val+indexFor j.val p*104 ∧ place j.val (indexFor j.val p)=p

instance (i : Nat) (p : Point) : Decidable (RayHit i p) := by unfold RayHit;infer_instance

theorem ray_iff (i : Nat) (p : Point) : RayHit i p ↔ Active i p := by
  constructor
  · rintro ⟨j,hj,he⟩
    let k := j.val+indexFor j.val p*104-i
    refine ⟨k,?_⟩
    rw [show i+k=j.val+indexFor j.val p*104 by unfold k;omega,coordinate j.isLt]
    exact he
  · rintro ⟨k,hk⟩
    let j := (i+k)%104
    let m := (i+k)/104
    have hj : j<104 := by unfold j;omega
    have he : i+k=j+m*104 := by unfold j m;omega
    rw [he,coordinate hj m] at hk
    have hm : indexFor j p=m := by
      rw [← hk]
      simp only [indexFor,dial]
      omega
    refine ⟨⟨j,hj⟩,?_⟩
    change i≤j+indexFor j p*104 ∧ place j (indexFor j p)=p
    rw [hm]
    exact ⟨by omega,hk⟩

def axis (a : Int) (r : Nat) :=
  (List.range (2*r+1)).map (fun (k : Nat) => a-r+(k:Int))

theorem axis_mem (a x : Int) (r : Nat) :
    x ∈ axis a r ↔ a-r≤x ∧ x≤a+r := by
  rw [axis,List.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rw [List.mem_range] at hk
    omega
  · intro h
    exact ⟨(x-a+r).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem axis_nodup (a : Int) (r : Nat) : (axis a r).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j h he
  exact h (by omega)

def square (p : Point) (r : Nat) :=
  (axis p.1 r).flatMap fun x => (axis p.2 r).map (fun y => (x,y))

theorem square_mem (p q : Point) (r : Nat) : q ∈ square p r ↔ Near p q r := by
  rw [square,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,hm⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    obtain ⟨a,b⟩ := (axis_mem _ _ _).mp hx
    exact ⟨a,b,(axis_mem _ _ _).mp hy⟩
  · rintro ⟨a,b,h⟩
    exact ⟨q.1,(axis_mem _ _ _).mpr ⟨a,b⟩,
      List.mem_map.mpr ⟨q.2,(axis_mem _ _ _).mpr h,rfl⟩⟩

theorem square_nodup (p : Point) (r : Nat) : (square p r).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (axis_nodup p.2 r)
    intro i j h he
    exact h (congrArg Prod.snd he)
  · apply List.Pairwise.imp _ (axis_nodup p.1 r)
    intro i j h x hx y hy he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact h (congrArg Prod.fst he)

def slots (i R S : Nat) : List Point :=
  (square (dial i) R).filter fun p =>
    decide (Near (dial (i+1)) p S ∧ ¬ RayHit i p)

theorem slots_mem (i R S : Nat) (p : Point) :
    p ∈ slots i R S ↔ Near (dial i) p R ∧ Near (dial (i+1)) p S ∧ ¬ Active i p := by
  rw [slots,List.mem_filter,square_mem,decide_eq_true_iff,ray_iff]

theorem slots_nodup (i R S : Nat) : (slots i R S).Nodup :=
  (square_nodup _ _).filter _

def Whole (s : State) (m r : Nat) : Prop :=
  ∃ l : List Point, l.Nodup ∧ l.length=m ∧ (∀ p, p ∈ l ↔ s.board p=true) ∧
    ∀ p ∈ l, Near s.pos p r

theorem Whole.fits {s : State} {m r : Nat} (h : Whole s m r) : Fits s m r := by
  obtain ⟨l,_,he,hb,hr⟩ := h
  exact ⟨l,⟨Nat.le_of_eq he,hr⟩,fun p hp => (hb p).mpr hp⟩

def Both (s : State) (t : Nat) (b : Caps) :=
  Whole (run s t) b.m₀ b.r₀ ∧ Whole (run s (t+1)) b.m₁ b.r₁

def Realized (t g : Nat) (b : Caps) :=
  ∃ s : State, FiniteSupport s.board ∧ Physical s (t+1) ∧ Canonical s (t+1+g) ∧ Both s t b

def Excess (g : Nat) (b : Caps) (k : Nat) :=
  b.m₀=(tariff g).m₀+k ∧ b.m₁=(tariff g).m₁+k ∧
  (tariff g).r₀≤b.r₀ ∧ (tariff g).r₁≤b.r₁ ∧ k≤(slots (103-g) b.r₀ b.r₁).length

instance (g : Nat) (b : Caps) (k : Nat) : Decidable (Excess g b k) := by
  unfold Excess;infer_instance

end LangtonsAnt.Onset.Cost
