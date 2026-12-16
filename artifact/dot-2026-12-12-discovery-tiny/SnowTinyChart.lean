import SnowTinyPrice

/-!
# Exact maximizing pairs for the first three budgets

A pair records the query count n and the number V of different
queried cells. Different boards can have the same winning pair.
For p/q ≥ 7/11 the chart includes every tie, even at p/q = 1.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Tiny

def Best (B p q n V : Nat) : Prop :=
  Realized B n V ∧ ∀ i U, Realized B i U → q*U+p*n≤p*i+q*V

def Chart (B p q n V : Nat) : Prop :=
  if b B*p<a B*q then n=t B ∧ V=m B
  else if b B*p=a B*q then Joint B n V
  else if p<q then n=z B ∧ V=z B
  else if p=q then n=V ∧ n≤z B
  else n=0 ∧ V=0

variable {B p q n V i U : Nat}

private theorem exposed (h : Realized B i U)
    (hu : ∀ j W, Realized B j W → q*W+p*i≤p*j+q*U) :
    Best B p q n V ↔ Realized B n V ∧ q*V+p*i=p*n+q*U := by
  constructor
  · rintro ⟨hv,he⟩
    have := hu n V hv
    have := he i U h
    exact ⟨hv,by omega⟩
  · rintro ⟨hv,he⟩
    refine ⟨hv,fun j W hj => ?_⟩
    have := hu j W hj
    omega

theorem unique_late (hb : B≤2) (hq : 0<q) (hl : 7*q≤11*p) (hh : b B*p<a B*q) :
    Best B p q n V ↔ n=t B ∧ V=m B := by
  have h := Nat.le_of_lt hh
  rw [exposed (p:=p) (q:=q) (last B) (fun _ _ hj => (left hb hq hl h hj).1)]
  constructor
  · rintro ⟨hr,he⟩
    rcases (left hb hq hl h hr).2.mp he with hx|⟨hy,_⟩
    · exact hx
    omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨last B,by omega⟩

theorem breakpoint (hb : B≤2) (hq : 0<q) (hl : 7*q≤11*p) (hh : b B*p=a B*q) :
    Best B p q n V ↔ Joint B n V := by
  have h := Nat.le_of_eq hh
  rw [exposed (p:=p) (q:=q) (last B) (fun _ _ hj => (left hb hq hl h hj).1)]
  constructor
  · rintro ⟨hr,he⟩
    rcases (left hb hq hl h hr).2.mp he with hx|⟨_,hy⟩
    · exact .inl hx
    exact hy
  · intro hj
    have hr := ((joint hb).mpr hj).1
    exact ⟨hr,(left hb hq hl h hr).2.mpr (.inr ⟨hh,hj⟩)⟩

theorem unique_early (hb : B≤2) (hq : 0<q) (hl : a B*q<b B*p) (hh : p<q) :
    Best B p q n V ↔ n=z B ∧ V=z B := by
  have h := Nat.le_of_lt hl
  have hu := Nat.le_of_lt hh
  rw [exposed (p:=p) (q:=q) (first hb) (fun _ _ hj => (right hb hq h hu hj).1)]
  constructor
  · rintro ⟨hr,he⟩
    rcases (right hb hq h hu hr).2.mp he with hx|⟨hy,_⟩|⟨hy,_⟩
    · exact hx
    · omega
    · omega
  · rintro ⟨rfl,rfl⟩
    exact ⟨first hb,by omega⟩

private theorem empty (hb : B≤2) : Realized B 0 0 :=
  (diagonal_iff hb).mpr (Nat.zero_le _)

private theorem past (hh : q≤p) (h : Realized B n V) :
    q*V+p*0≤p*n+q*0 := by
  obtain ⟨f,_,_,rfl⟩ := h
  have := Nat.mul_le_mul hh (size f.toState n)
  rw [Nat.mul_zero,Nat.mul_zero]
  omega

theorem unit (hb : B≤2) (hq : 0<q) :
    Best B q q n V ↔ n=V ∧ n≤z B := by
  rw [exposed (p:=q) (q:=q) (empty hb) (fun _ _ hj => past (Nat.le_refl q) hj)]
  constructor
  · rintro ⟨hr,he⟩
    have hx : n=V := Nat.eq_of_mul_eq_mul_left hq (by omega)
    subst V
    exact ⟨rfl,(diagonal_iff hb).mp hr⟩
  · rintro ⟨rfl,hn⟩
    exact ⟨(diagonal_iff hb).mpr hn,rfl⟩

theorem after (hb : B≤2) (hh : q<p) : Best B p q n V ↔ n=0 ∧ V=0 := by
  rw [exposed (p:=p) (q:=q) (empty hb) (fun _ _ hj => past (Nat.le_of_lt hh) hj)]
  constructor
  · rintro ⟨⟨f,_,_,rfl⟩,he⟩
    rw [Nat.mul_zero,Nat.mul_zero] at he
    have hv := size f.toState n
    have hn : n=0 := by
      by_cases ha : n=0
      · exact ha
      have := Nat.mul_lt_mul_of_pos_right hh (Nat.pos_of_ne_zero ha)
      have := Nat.mul_le_mul_left q hv
      omega
    exact ⟨hn,by omega⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨empty hb,by omega⟩

theorem chart (hb : B≤2) (hq : 0<q) (hl : 7*q≤11*p) :
    Best B p q n V ↔ Chart B p q n V := by
  unfold Chart
  split
  next h => exact unique_late hb hq hl h
  next h =>
    split
    next he => exact breakpoint hb hq hl he
    next he =>
      split
      next hh => exact unique_early hb hq (by omega) hh
      next hh =>
        split
        next hq' => subst p;exact unit hb hq
        next hq' => exact after hb (by omega)

theorem two_marks :
    Best 2 2 3 n V ↔
      (n=19 ∧ V=16) ∨ (n=10 ∧ V=10) ∨ (n=13 ∧ V=12) := by
  rw [breakpoint (B:=2) (p:=2) (q:=3) (by decide) (by decide) (by decide) (by decide)]
  simp [Joint,t,m,z,Center.time,Center.count]

#print axioms unique_late
#print axioms breakpoint
#print axioms unique_early
#print axioms unit
#print axioms after
#print axioms chart
#print axioms two_marks
end LangtonsAnt.Oblique.Clock.Snow.Tiny
