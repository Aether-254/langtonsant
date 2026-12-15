import Duo

namespace LangtonsAnt.RangePower.Root.Duo
open Phase (inside outside)

example : Adaptive.Valid 2 24 5 134 := base
example : ¬ Adaptive.Valid 2 24 5 133 := by
  rw [exact_pair (by decide)]
  decide
example {p q : Point} (h : Off p q) (s : State) (n : Nat) :
    24*inside [p,q] s n≤5*n+105 :=
  (exact_off (by decide)).mpr (by decide) _ _ h _ _
example {p q : Point} (h : Far p q) (s : State) (n : Nat) :
    24*inside [p,q] s n≤5*n+60 :=
  (exact_far (by decide)).mpr (by decide) _ _ h _ _
example {n : Nat} : (∃ p q s, Pace p q s 2 9 n) ↔ n≤108 := by
  rw [profile_exact (by decide),show deadline 2 9=108 by decide]
example {A : List Point} (h : A.length≤11) (s : State) (n : Nat) :
    n≤24*outside A s n+48 := at_eleven h s n

#print axioms part0
#print axioms part1
#print axioms part2
#print axioms part3
#print axioms part4
#print axioms part5
#print axioms part6
#print axioms part7
#print axioms part8
#print axioms part9
#print axioms part10
#print axioms part11
#print axioms part12
#print axioms part13
#print axioms part14
#print axioms part15
#print axioms part16
#print axioms part17
#print axioms part18
#print axioms part19
#print axioms part20
#print axioms part21
#print axioms part22
#print axioms part23
#print axioms part24
#print axioms part25
#print axioms part26
#print axioms part27
#print axioms part28
#print axioms part29
#print axioms part30
#print axioms part31
#print axioms part32
#print axioms part33
#print axioms part34
#print axioms part35
#print axioms part36
#print axioms part37
#print axioms part38
#print axioms part39
#print axioms part40
#print axioms part41
#print axioms part42
#print axioms part43
#print axioms part44
#print axioms part45
#print axioms part46
#print axioms part47
#print axioms checked
#print axioms fees
#print axioms fee_eq
#print axioms span_code
#print axioms mark_eq
#print axioms delay_eq
#print axioms elapsed_step
#print axioms count_step
#print axioms before
#print axioms positive
#print axioms Ledger.next
#print axioms Ledger.grow
#print axioms shaped_ok
#print axioms pass_bounds
#print axioms Bounds.weaken
#print axioms Ledger.done
#print axioms scan_bounds
#print axioms seek_bounds
#print axioms Row.both
#print axioms Row.forced
#print axioms OpenRow.both
#print axioms OpenRow.forced
#print axioms OpenRow.end_step
#print axioms swap
#print axioms reflected
#print axioms toll_symm
#print axioms toll_flip
#print axioms toll_rotate
#print axioms toll_shift
#print axioms bleach
#print axioms normalize_sites
#print axioms at_first
#print axioms pace_bounds
#print axioms Peak.lift
#print axioms peak_bound
#print axioms envelope_of
#print axioms toll_le
#print axioms offset_iff
#print axioms interpolate_all
#print axioms two_sites
#print axioms affine_of
#print axioms Admits.mono
#print axioms single
#print axioms play_spec
#print axioms realized
#print axioms select_ok
#print axioms select_max
#print axioms horizon_upper
#print axioms horizon_lower
#print axioms horizon_of
#print axioms peak_lower
#print axioms peak_of
#print axioms off_toll
#print axioms far_toll
#print axioms off_cost
#print axioms far_cost
#print axioms off_lines
#print axioms far_lines
#print axioms off_of
#print axioms far_of
#print axioms HueClock.freq_one
#print axioms HueClock.freq_add
#print axioms HueClock.cycle
#print axioms HueClock.congruent
#print axioms HueClock.tariff
#print axioms HueClock.touched
#print axioms HueClock.tight
#print axioms HueClock.charge
#print axioms HueClock.floor_of
#print axioms HueClock.escape_of
#print axioms samples
#print axioms necessary
#print axioms spatial_samples
#print axioms off_needed
#print axioms far_needed
#print axioms window
#print axioms exact_pair
#print axioms exact_side
#print axioms exact_off
#print axioms exact_diag
#print axioms exact_far
#print axioms exact_knight
#print axioms base
#print axioms strict_uniform
#print axioms profile_exact
#print axioms profile_finite
#print axioms exact_peak
#print axioms peak_finite
#print axioms quarter
#print axioms fifth_above
#print axioms same_class
#print axioms escape
#print axioms at_eleven

end LangtonsAnt.RangePower.Root.Duo
