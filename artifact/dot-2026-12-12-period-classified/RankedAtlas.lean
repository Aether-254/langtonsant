import RankedExplore

/-!
# Candidate signatures for cheap prefixes

Each lookup key is 22 times the even crossing cost plus the odd cost.
The table is only a list of suggestions; all its required coverage
will be checked by the same verified transition system.
-/

namespace LangtonsAnt.RankPorts

def atlas : Atlas := fun s d e o =>
  let k := e*22+o
  match s, d with
  | true, 0 =>
    if k == 0 then [⟨0,0,0,0⟩] else
    []
  | true, 1 =>
    if k == 22 then [⟨0,1,1,0⟩,⟨1,0,0,1⟩] else
    if k == 44 then [⟨1,1,1,1⟩] else
    []
  | true, 2 =>
    if k < 48 then
      if k < 24 then
        if k == 23 then [⟨0,1,0,1⟩,⟨1,0,1,0⟩] else
        []
      else
        if k == 24 then [⟨0,2,1,1⟩,⟨1,1,0,2⟩,⟨1,1,2,0⟩,⟨2,0,1,1⟩] else
        if k == 25 then [⟨1,2,1,2⟩,⟨2,1,2,1⟩] else
        []
    else
      if k < 49 then
        if k == 48 then [⟨2,2,2,2⟩] else
        []
      else
        if k == 49 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
        if k == 50 then [⟨3,3,3,3⟩] else
        []
  | true, 3 =>
    if k < 159 then
      if k < 135 then
        if k < 91 then
          if k == 69 then [⟨0,2,2,0⟩,⟨2,0,0,2⟩] else
          if k == 90 then [⟨1,2,1,2⟩,⟨2,1,2,1⟩] else
          []
        else
          if k < 112 then
            if k == 91 then [⟨0,3,3,0⟩,⟨3,0,0,3⟩] else
            []
          else
            if k == 112 then [⟨1,3,2,2⟩,⟨3,1,2,2⟩] else
            if k == 116 then [⟨1,2,2,1⟩,⟨2,1,1,2⟩] else
            []
      else
        if k < 138 then
          if k < 136 then
            if k == 135 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
            []
          else
            if k == 136 then [⟨2,2,2,2⟩] else
            if k == 137 then [⟨0,4,3,1⟩,⟨4,0,1,3⟩] else
            []
        else
          if k < 157 then
            if k == 138 then [⟨2,2,2,2⟩] else
            []
          else
            if k == 157 then [⟨2,4,4,2⟩,⟨3,3,3,3⟩,⟨4,2,2,4⟩] else
            if k == 158 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
            []
    else
      if k < 225 then
        if k < 182 then
          if k < 179 then
            if k == 159 then [⟨0,5,4,1⟩,⟨5,0,1,4⟩] else
            []
          else
            if k == 179 then [⟨3,4,4,3⟩,⟨4,3,3,4⟩] else
            if k == 180 then [⟨3,3,3,3⟩] else
            []
        else
          if k < 203 then
            if k == 182 then [⟨1,5,5,1⟩,⟨5,1,1,5⟩] else
            []
          else
            if k == 203 then [⟨3,4,3,4⟩,⟨4,3,4,3⟩] else
            if k == 204 then [⟨1,6,6,1⟩,⟨2,5,5,2⟩,⟨5,2,2,5⟩,⟨6,1,1,6⟩] else
            []
      else
        if k < 270 then
          if k < 226 then
            if k == 225 then [⟨3,5,4,4⟩,⟨4,4,3,5⟩,⟨4,4,5,3⟩,⟨5,3,4,4⟩] else
            []
          else
            if k == 226 then [⟨2,6,6,2⟩,⟨6,2,2,6⟩] else
            if k == 247 then [⟨4,5,4,5⟩,⟨5,4,5,4⟩] else
            []
        else
          if k < 292 then
            if k == 270 then [⟨5,5,5,5⟩] else
            []
          else
            if k == 292 then [⟨5,6,6,5⟩,⟨6,5,5,6⟩] else
            if k == 314 then [⟨6,6,6,6⟩] else
            []
  | true, 4 =>
    if k < 124 then
      if k < 99 then
        if k < 94 then
          if k < 75 then
            if k == 73 then [⟨1,3,1,3⟩,⟨3,1,3,1⟩] else
            if k == 74 then [⟨1,4,2,3⟩,⟨2,3,1,4⟩,⟨3,2,4,1⟩,⟨4,1,3,2⟩] else
            []
          else
            if k == 75 then [⟨2,4,2,4⟩,⟨4,2,4,2⟩] else
            if k == 93 then [⟨1,2,2,1⟩,⟨2,1,1,2⟩] else
            []
        else
          if k < 97 then
            if k == 94 then [⟨1,3,3,1⟩,⟨2,2,2,2⟩,⟨3,1,1,3⟩] else
            if k == 95 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
            []
          else
            if k == 97 then [⟨2,5,5,2⟩,⟨5,2,2,5⟩] else
            if k == 98 then [⟨2,5,2,5⟩,⟨2,6,6,2⟩,⟨3,5,5,3⟩,⟨5,2,5,2⟩,⟨5,3,3,5⟩,⟨6,2,2,6⟩] else
            []
      else
        if k < 120 then
          if k < 118 then
            if k == 99 then [⟨2,6,3,5⟩,⟨3,5,2,6⟩,⟨3,6,6,3⟩,⟨5,3,6,2⟩,⟨6,2,5,3⟩,⟨6,3,3,6⟩] else
            if k == 100 then [⟨3,6,3,6⟩,⟨6,3,6,3⟩] else
            []
          else
            if k == 118 then [⟨3,3,2,4⟩,⟨3,3,4,2⟩] else
            if k == 119 then [⟨3,4,3,4⟩,⟨3,4,5,2⟩,⟨4,3,2,5⟩,⟨4,3,4,3⟩] else
            []
        else
          if k < 122 then
            if k == 120 then [⟨1,3,4,0⟩,⟨3,1,0,4⟩,⟨4,4,3,5⟩,⟨4,4,5,3⟩] else
            if k == 121 then [⟨1,4,5,0⟩,⟨4,1,0,5⟩] else
            []
          else
            if k == 122 then [⟨3,7,6,4⟩,⟨7,3,4,6⟩] else
            if k == 123 then [⟨3,4,3,4⟩,⟨3,8,7,4⟩,⟨4,3,4,3⟩,⟨4,7,6,5⟩,⟨7,4,5,6⟩,⟨8,3,4,7⟩] else
            []
    else
      if k < 147 then
        if k < 143 then
          if k < 141 then
            if k == 124 then [⟨3,5,4,4⟩,⟨4,4,3,5⟩,⟨4,4,5,3⟩,⟨4,8,7,5⟩,⟨5,3,4,4⟩,⟨8,4,5,7⟩] else
            if k == 125 then [⟨4,5,4,5⟩,⟨5,4,5,4⟩] else
            []
          else
            if k == 141 then [⟨3,3,2,4⟩,⟨3,3,4,2⟩] else
            if k == 142 then [⟨3,4,3,4⟩,⟨4,3,4,3⟩] else
            []
        else
          if k < 145 then
            if k == 143 then [⟨2,4,1,5⟩,⟨4,2,5,1⟩] else
            if k == 144 then [⟨1,5,5,1⟩,⟨2,5,2,5⟩,⟨3,4,1,6⟩,⟨4,3,6,1⟩,⟨5,1,1,5⟩,⟨5,2,5,2⟩] else
            []
          else
            if k == 145 then [⟨1,6,6,1⟩,⟨2,5,5,2⟩,⟨3,5,2,6⟩,⟨3,7,6,4⟩,⟨5,2,2,5⟩,⟨5,3,6,2⟩,⟨6,1,1,6⟩,⟨7,3,4,6⟩] else
            if k == 146 then [⟨2,6,6,2⟩,⟨3,8,7,4⟩,⟨6,2,2,6⟩,⟨8,3,4,7⟩] else
            []
      else
        if k < 168 then
          if k < 166 then
            if k == 147 then [⟨2,8,5,5⟩,⟨8,2,5,5⟩] else
            if k == 165 then [⟨3,5,3,5⟩,⟨4,4,4,4⟩,⟨5,3,5,3⟩] else
            []
          else
            if k == 166 then [⟨3,6,4,5⟩,⟨4,5,3,6⟩,⟨4,5,5,4⟩,⟨5,4,4,5⟩,⟨5,4,6,3⟩,⟨6,3,5,4⟩] else
            if k == 167 then [⟨4,6,4,6⟩,⟨5,5,5,5⟩,⟨6,4,6,4⟩] else
            []
        else
          if k < 188 then
            if k == 168 then [⟨3,6,2,7⟩,⟨6,3,7,2⟩] else
            if k == 187 then [⟨3,5,6,2⟩,⟨5,3,2,6⟩] else
            []
          else
            if k < 210 then
              if k == 188 then [⟨3,6,7,2⟩,⟨6,3,2,7⟩] else
              []
            else
              if k == 210 then [⟨3,4,4,3⟩,⟨4,3,3,4⟩] else
              if k == 252 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
              []
  | true, 5 =>
    if k < 229 then
      if k < 205 then
        if k < 183 then
          if k == 140 then [⟨1,2,3,0⟩,⟨2,1,0,3⟩] else
          if k == 162 then [⟨1,3,4,0⟩,⟨2,2,1,3⟩,⟨2,2,3,1⟩,⟨3,1,0,4⟩] else
          []
        else
          if k < 184 then
            if k == 183 then [⟨0,5,5,0⟩,⟨5,0,0,5⟩] else
            []
          else
            if k == 184 then [⟨2,3,4,1⟩,⟨3,2,1,4⟩] else
            if k == 188 then [⟨1,3,3,1⟩,⟨3,1,1,3⟩] else
            []
      else
        if k < 209 then
          if k < 207 then
            if k == 205 then [⟨0,6,6,0⟩,⟨6,0,0,6⟩] else
            []
          else
            if k == 207 then [⟨2,4,4,2⟩,⟨4,2,2,4⟩] else
            if k == 208 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
            []
        else
          if k < 210 then
            if k == 209 then [⟨0,5,4,1⟩,⟨5,0,1,4⟩] else
            []
          else
            if k == 210 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
            if k == 228 then [⟨0,7,6,1⟩,⟨1,6,7,0⟩,⟨2,5,4,3⟩,⟨5,2,3,4⟩,⟨6,1,0,7⟩,⟨7,0,1,6⟩] else
            []
    else
      if k < 251 then
        if k < 231 then
          if k == 229 then [⟨2,5,5,2⟩,⟨3,4,4,3⟩,⟨4,3,3,4⟩,⟨5,2,2,5⟩] else
          if k == 230 then [⟨2,4,4,2⟩,⟨3,3,3,3⟩,⟨4,2,2,4⟩] else
          []
        else
          if k < 249 then
            if k == 231 then [⟨0,6,5,1⟩,⟨6,0,1,5⟩] else
            []
          else
            if k == 249 then [⟨3,5,5,3⟩,⟨5,3,3,5⟩] else
            if k == 250 then [⟨0,8,7,1⟩,⟨1,7,6,2⟩,⟨1,7,8,0⟩,⟨2,6,5,3⟩,⟨2,6,7,1⟩,⟨3,5,4,4⟩,⟨5,3,4,4⟩,⟨6,2,1,7⟩,⟨6,2,3,5⟩,⟨7,1,0,8⟩,⟨7,1,2,6⟩,⟨8,0,1,7⟩] else
            []
      else
        if k < 272 then
          if k < 252 then
            if k == 251 then [⟨3,5,5,3⟩,⟨5,3,3,5⟩] else
            []
          else
            if k == 252 then [⟨3,4,4,3⟩,⟨4,3,3,4⟩] else
            if k == 271 then [⟨3,6,6,3⟩,⟨4,5,5,4⟩,⟨5,4,4,5⟩,⟨6,3,3,6⟩] else
            []
        else
          if k < 273 then
            if k == 272 then [⟨1,8,7,2⟩,⟨2,7,8,1⟩,⟨3,6,5,4⟩,⟨6,3,4,5⟩,⟨7,2,1,8⟩,⟨8,1,2,7⟩] else
            []
          else
            if k == 273 then [⟨2,4,3,3⟩,⟨4,2,3,3⟩] else
            if k == 293 then [⟨4,6,6,4⟩,⟨6,4,4,6⟩] else
            []
  | true, 6 =>
    if k == 147 then [⟨3,4,6,1⟩,⟨4,3,1,6⟩] else
    []
  | false, 0 =>
    if k == 0 then [⟨0,0,0,0⟩] else
    []
  | false, 1 =>
    if k == 22 then [⟨0,1,1,0⟩,⟨1,0,0,1⟩] else
    if k == 44 then [⟨1,1,1,1⟩] else
    []
  | false, 2 =>
    if k < 48 then
      if k < 24 then
        if k == 23 then [⟨0,1,0,1⟩,⟨1,0,1,0⟩] else
        []
      else
        if k == 24 then [⟨0,2,1,1⟩,⟨1,1,0,2⟩,⟨1,1,2,0⟩,⟨2,0,1,1⟩] else
        if k == 25 then [⟨1,2,1,2⟩,⟨2,1,2,1⟩] else
        []
    else
      if k < 49 then
        if k == 48 then [⟨2,2,2,2⟩] else
        []
      else
        if k == 49 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
        if k == 50 then [⟨3,3,3,3⟩] else
        []
  | false, 3 =>
    if k < 179 then
      if k < 136 then
        if k < 112 then
          if k == 90 then [⟨1,2,1,2⟩,⟨2,1,2,1⟩] else
          if k == 94 then [⟨1,1,1,1⟩] else
          []
        else
          if k < 116 then
            if k == 112 then [⟨1,3,2,2⟩,⟨3,1,2,2⟩] else
            []
          else
            if k == 116 then [⟨1,2,2,1⟩,⟨2,1,1,2⟩] else
            if k == 135 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
            []
      else
        if k < 157 then
          if k < 137 then
            if k == 136 then [⟨2,2,2,2⟩] else
            []
          else
            if k == 137 then [⟨1,3,4,0⟩,⟨3,1,0,4⟩] else
            if k == 138 then [⟨2,2,2,2⟩] else
            []
        else
          if k < 158 then
            if k == 157 then [⟨2,4,4,2⟩,⟨3,3,3,3⟩,⟨4,2,2,4⟩] else
            []
          else
            if k == 158 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
            if k == 159 then [⟨1,4,5,0⟩,⟨4,1,0,5⟩] else
            []
    else
      if k < 225 then
        if k < 182 then
          if k == 179 then [⟨3,4,4,3⟩,⟨4,3,3,4⟩] else
          if k == 180 then [⟨3,3,3,3⟩] else
          []
        else
          if k < 203 then
            if k == 182 then [⟨1,5,5,1⟩,⟨5,1,1,5⟩] else
            []
          else
            if k == 203 then [⟨3,4,3,4⟩,⟨4,3,4,3⟩] else
            if k == 204 then [⟨1,6,6,1⟩,⟨2,5,5,2⟩,⟨5,2,2,5⟩,⟨6,1,1,6⟩] else
            []
      else
        if k < 270 then
          if k < 226 then
            if k == 225 then [⟨3,5,4,4⟩,⟨4,4,3,5⟩,⟨4,4,5,3⟩,⟨5,3,4,4⟩] else
            []
          else
            if k == 226 then [⟨2,6,6,2⟩,⟨6,2,2,6⟩] else
            if k == 247 then [⟨4,5,4,5⟩,⟨5,4,5,4⟩] else
            []
        else
          if k < 292 then
            if k == 270 then [⟨5,5,5,5⟩] else
            []
          else
            if k == 292 then [⟨5,6,6,5⟩,⟨6,5,5,6⟩] else
            if k == 314 then [⟨6,6,6,6⟩] else
            []
  | false, 4 =>
    if k < 144 then
      if k < 116 then
        if k < 98 then
          if k < 95 then
            if k == 93 then [⟨1,2,2,1⟩,⟨2,1,1,2⟩] else
            if k == 94 then [⟨1,3,3,1⟩,⟨2,2,2,2⟩,⟨3,1,1,3⟩] else
            []
          else
            if k == 95 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩] else
            if k == 97 then [⟨2,5,5,2⟩,⟨5,2,2,5⟩] else
            []
        else
          if k < 100 then
            if k == 98 then [⟨2,2,2,2⟩,⟨2,6,6,2⟩,⟨3,5,5,3⟩,⟨5,3,3,5⟩,⟨6,2,2,6⟩] else
            if k == 99 then [⟨2,3,3,2⟩,⟨3,2,2,3⟩,⟨3,6,6,3⟩,⟨6,3,3,6⟩] else
            []
          else
            if k == 100 then [⟨3,3,3,3⟩] else
            if k == 115 then [⟨0,3,2,1⟩,⟨3,0,1,2⟩] else
            []
      else
        if k < 122 then
          if k < 119 then
            if k == 116 then [⟨0,4,3,1⟩,⟨4,0,1,3⟩] else
            if k == 118 then [⟨3,3,2,4⟩,⟨3,3,4,2⟩] else
            []
          else
            if k == 119 then [⟨0,7,6,1⟩,⟨3,4,3,4⟩,⟨3,4,5,2⟩,⟨4,3,2,5⟩,⟨4,3,4,3⟩,⟨7,0,1,6⟩] else
            if k == 120 then [⟨0,8,7,1⟩,⟨4,4,3,5⟩,⟨4,4,5,3⟩,⟨8,0,1,7⟩] else
            []
        else
          if k < 124 then
            if k == 122 then [⟨3,7,6,4⟩,⟨7,3,4,6⟩] else
            if k == 123 then [⟨3,4,3,4⟩,⟨3,8,7,4⟩,⟨4,3,4,3⟩,⟨4,7,6,5⟩,⟨7,4,5,6⟩,⟨8,3,4,7⟩] else
            []
          else
            if k < 125 then
              if k == 124 then [⟨3,5,4,4⟩,⟨4,4,3,5⟩,⟨4,4,5,3⟩,⟨4,8,7,5⟩,⟨5,3,4,4⟩,⟨8,4,5,7⟩] else
              []
            else
              if k == 125 then [⟨4,5,4,5⟩,⟨5,4,5,4⟩] else
              if k == 143 then [⟨1,5,2,4⟩,⟨5,1,4,2⟩] else
              []
    else
      if k < 182 then
        if k < 162 then
          if k < 146 then
            if k == 144 then [⟨1,6,3,4⟩,⟨2,5,2,5⟩,⟨5,2,5,2⟩,⟨6,1,4,3⟩] else
            if k == 145 then [⟨2,5,5,2⟩,⟨2,6,3,5⟩,⟨5,2,2,5⟩,⟨6,2,5,3⟩] else
            []
          else
            if k == 146 then [⟨2,6,6,2⟩,⟨5,5,5,5⟩,⟨6,2,2,6⟩] else
            if k == 147 then [⟨5,5,2,8⟩,⟨5,5,8,2⟩,⟨5,6,6,5⟩,⟨6,5,5,6⟩] else
            []
        else
          if k < 166 then
            if k == 162 then [⟨0,5,3,2⟩,⟨5,0,2,3⟩] else
            if k == 163 then [⟨0,6,4,2⟩,⟨6,0,2,4⟩] else
            []
          else
            if k < 167 then
              if k == 166 then [⟨0,9,7,2⟩,⟨4,5,3,6⟩,⟨5,4,6,3⟩,⟨9,0,2,7⟩] else
              []
            else
              if k == 167 then [⟨0,10,8,2⟩,⟨10,0,2,8⟩,⟨2,7,6,3⟩,⟨3,6,7,2⟩,⟨4,6,4,6⟩,⟨6,3,2,7⟩,⟨6,4,6,4⟩,⟨7,2,3,6⟩] else
              if k == 168 then [⟨2,7,3,6⟩,⟨2,8,7,3⟩,⟨3,7,6,4⟩,⟨3,7,8,2⟩,⟨4,6,7,3⟩,⟨6,4,3,7⟩,⟨7,2,6,3⟩,⟨7,3,2,8⟩,⟨7,3,4,6⟩,⟨8,2,3,7⟩] else
              []
      else
        if k < 187 then
          if k < 184 then
            if k == 182 then [⟨1,2,1,2⟩,⟨2,1,2,1⟩] else
            if k == 183 then [⟨1,3,2,2⟩,⟨2,2,1,3⟩,⟨2,2,3,1⟩,⟨3,1,2,2⟩] else
            []
          else
            if k == 184 then [⟨2,3,2,3⟩,⟨3,2,3,2⟩] else
            if k == 186 then [⟨1,6,5,2⟩,⟨2,5,6,1⟩,⟨5,2,1,6⟩,⟨6,1,2,5⟩] else
            []
        else
          if k < 189 then
            if k == 187 then [⟨1,7,6,2⟩,⟨2,6,5,3⟩,⟨2,6,7,1⟩,⟨3,5,6,2⟩,⟨5,3,2,6⟩,⟨6,2,1,7⟩,⟨6,2,3,5⟩,⟨7,1,2,6⟩] else
            if k == 188 then [⟨2,7,6,3⟩,⟨3,6,7,2⟩,⟨4,4,4,4⟩,⟨6,3,2,7⟩,⟨7,2,3,6⟩] else
            []
          else
            if k < 210 then
              if k == 189 then [⟨1,8,8,1⟩,⟨4,5,5,4⟩,⟨5,4,4,5⟩,⟨8,1,1,8⟩] else
              []
            else
              if k == 210 then [⟨3,4,4,3⟩,⟨4,3,3,4⟩] else
              if k == 231 then [⟨2,4,5,1⟩,⟨4,2,1,5⟩] else
              []
  | false, 5 =>
    if k < 251 then
      if k < 205 then
        if k < 183 then
          if k < 159 then
            if k == 137 then [⟨1,1,0,2⟩,⟨1,1,2,0⟩] else
            []
          else
            if k == 159 then [⟨1,2,1,2⟩,⟨2,1,2,1⟩] else
            if k == 182 then [⟨1,3,1,3⟩,⟨2,2,2,2⟩,⟨3,1,3,1⟩] else
            []
        else
          if k < 203 then
            if k == 183 then [⟨1,3,4,0⟩,⟨3,1,0,4⟩] else
            []
          else
            if k == 203 then [⟨1,4,5,0⟩,⟨4,1,0,5⟩] else
            if k == 204 then [⟨1,4,2,3⟩,⟨2,3,1,4⟩,⟨2,3,3,2⟩,⟨3,2,2,3⟩,⟨3,2,4,1⟩,⟨4,1,3,2⟩] else
            []
      else
        if k < 230 then
          if k < 225 then
            if k == 205 then [⟨1,4,5,0⟩,⟨4,1,0,5⟩] else
            []
          else
            if k == 225 then [⟨1,5,6,0⟩,⟨2,4,5,1⟩,⟨4,2,1,5⟩,⟨5,1,0,6⟩] else
            if k == 226 then [⟨2,4,2,4⟩,⟨3,3,3,3⟩,⟨4,2,4,2⟩] else
            []
        else
          if k < 249 then
            if k == 230 then [⟨2,3,2,3⟩,⟨3,2,3,2⟩] else
            if k == 247 then [⟨2,5,6,1⟩,⟨5,2,1,6⟩] else
            []
          else
            if k == 249 then [⟨3,4,3,4⟩,⟨4,3,4,3⟩] else
            if k == 250 then [⟨2,4,3,3⟩,⟨4,2,3,3⟩] else
            []
    else
      if k < 292 then
        if k < 271 then
          if k < 252 then
            if k == 251 then [⟨2,4,6,0⟩,⟨3,3,1,5⟩,⟨3,3,5,1⟩,⟨4,2,0,6⟩] else
            []
          else
            if k == 252 then [⟨2,4,3,3⟩,⟨4,2,3,3⟩] else
            if k == 270 then [⟨2,6,6,2⟩,⟨3,5,7,1⟩,⟨5,3,1,7⟩,⟨6,2,2,6⟩] else
            []
        else
          if k < 272 then
            if k == 271 then [⟨1,7,8,0⟩,⟨3,5,4,4⟩,⟨4,4,3,5⟩,⟨4,4,5,3⟩,⟨5,3,4,4⟩,⟨7,1,0,8⟩] else
            []
          else
            if k == 272 then [⟨2,5,4,3⟩,⟨3,4,3,4⟩,⟨4,3,4,3⟩,⟨5,2,3,4⟩] else
            if k == 273 then [⟨3,4,6,1⟩,⟨4,3,1,6⟩] else
            []
      else
        if k < 313 then
          if k < 293 then
            if k == 292 then [⟨2,7,7,2⟩,⟨3,6,6,3⟩,⟨3,6,8,1⟩,⟨4,5,7,2⟩,⟨5,4,2,7⟩,⟨6,3,1,8⟩,⟨6,3,3,6⟩,⟨7,2,2,7⟩] else
            []
          else
            if k == 293 then [⟨1,8,9,0⟩,⟨4,5,4,5⟩,⟨5,4,5,4⟩,⟨8,1,0,9⟩] else
            if k == 294 then [⟨3,5,4,4⟩,⟨5,3,4,4⟩] else
            []
        else
          if k < 335 then
            if k == 313 then [⟨2,7,5,4⟩,⟨7,2,4,5⟩] else
            if k == 314 then [⟨3,7,7,3⟩,⟨4,6,8,2⟩,⟨6,4,2,8⟩,⟨7,3,3,7⟩] else
            []
          else
            if k == 335 then [⟨2,8,6,4⟩,⟨3,7,5,5⟩,⟨7,3,5,5⟩,⟨8,2,4,6⟩] else
            if k == 357 then [⟨3,8,6,5⟩,⟨8,3,5,6⟩] else
            []
  | false, 6 =>
    if k < 168 then
      if k < 143 then
        if k == 141 then [⟨1,3,4,0⟩,⟨3,1,0,4⟩] else
        if k == 142 then [⟨1,4,5,0⟩,⟨2,3,4,1⟩,⟨3,2,1,4⟩,⟨4,1,0,5⟩] else
        []
      else
        if k < 166 then
          if k == 143 then [⟨2,4,5,1⟩,⟨4,2,1,5⟩] else
          []
        else
          if k == 166 then [⟨2,5,5,2⟩,⟨5,2,2,5⟩] else
          if k == 167 then [⟨2,6,6,2⟩,⟨3,5,5,3⟩,⟨5,3,3,5⟩,⟨6,2,2,6⟩] else
          []
    else
      if k < 189 then
        if k == 168 then [⟨3,6,6,3⟩,⟨6,3,3,6⟩] else
        if k == 188 then [⟨2,4,4,2⟩,⟨4,2,2,4⟩] else
        []
      else
        if k < 210 then
          if k == 189 then [⟨2,5,5,2⟩,⟨3,4,4,3⟩,⟨4,3,3,4⟩,⟨5,2,2,5⟩] else
          []
        else
          if k == 210 then [⟨0,6,5,1⟩,⟨6,0,1,5⟩] else
          if k == 231 then [⟨1,4,4,1⟩,⟨4,1,1,4⟩] else
          []
  | _, _ => []

def scan (s cheap : Bool) : Scan := ⟨atlas,s,cheap⟩

end LangtonsAnt.RankPorts
