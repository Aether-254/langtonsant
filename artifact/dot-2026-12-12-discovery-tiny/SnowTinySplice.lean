import SnowTinyChart

/-!
# Joining the small-budget chart to the old lower-slope interval

Above 3/5, the chart is an unconditional list of exactly the
attainable maximizing pairs. At 3/5 keep the realizability
condition: the offset formula tests already measured pairs.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Tiny
open Survey

variable {B p q n V C : Nat}

private theorem supported (hl : 3*q≤5*p) (hr : 11*p≤7*q) :
    Best B p q n V ↔
      ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
        reach f.toState n=V ∧ q*reach f.toState n=p*n+Snow.price p q B := by
  have hh : q*m B=p*t B+Snow.price p q B := Center.tariff hr B
  constructor
  · rintro ⟨⟨f,hd,hf,rfl⟩,hu⟩
    have := hu (t B) (m B) (last B)
    have hc := Glaze.ceiling_at hl hr f n
    rw [hf] at hc
    exact ⟨f,hd,hf,rfl,by omega⟩
  · rintro ⟨f,hd,hf,rfl,he⟩
    refine ⟨⟨f,hd,hf,rfl⟩,?_⟩
    rintro i _ ⟨g,_,hg,rfl⟩
    have hc := Glaze.ceiling_at hl hr g i
    rw [hg] at hc
    omega

theorem above (hb : B≤2) (hq : 0<q) (hl : 3*q<5*p) :
    Best B p q n V ↔ Chart B p q n V := by
  by_cases hr : 7*q≤11*p
  · exact chart hb hq hr
  have hh : b B*p<a B*q := by
    unfold b a
    split <;> omega
  rw [supported (Nat.le_of_lt hl) (by omega),Center.simultaneous hl (by omega),
    Chart,ite_eq_left hh]
  rfl

theorem three_five :
    Best B 3 5 n V ↔ Realized B n V ∧ ∃ j, n=t B+5*j ∧ V=m B+3*j := by
  rw [supported (p:=3) (q:=5) (by decide) (by decide)]
  constructor
  · rintro ⟨f,hd,rfl,rfl,he⟩
    exact ⟨⟨f,hd,rfl,rfl⟩,(Center.late f n).mp he⟩
  · rintro ⟨⟨f,hd,rfl,rfl⟩,hx⟩
    exact ⟨f,hd,rfl,rfl,(Center.late f n).mpr hx⟩

def cost (B p q : Nat) := max (q*m B-p*t B) (q*z B-p*z B)

theorem cost_iff (hb : B≤2) (hq : 0<q) (hl : 3*q≤5*p) (C : Nat) :
    (∀ f : FiniteState, f.black.Nodup → f.black.length=B →
      ∀ n, q*reach f.toState n≤p*n+C) ↔ cost B p q≤C := by
  unfold cost
  by_cases hr : 7*q≤11*p
  · rw [fixed hb hq hr C]
    omega
  rw [Glaze.fixed hl (by omega)]
  have hh : q*m B=p*t B+Snow.price p q B := Center.tariff (by omega) B
  obtain ⟨f,_,hf,hv⟩ := first hb
  have ha := Glaze.ceiling_at hl (by omega) f (z B)
  rw [hf,hv] at ha
  omega

#print axioms above
#print axioms three_five
#print axioms cost_iff
end LangtonsAnt.Oblique.Clock.Snow.Tiny
