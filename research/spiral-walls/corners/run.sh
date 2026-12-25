#!/bin/bash
# all forward searches, one after the other (about 55 minutes): ./run.sh DIRECTORY_WITH_BINARIES
G=$1; R=results; S=101
fwd(){ kind=$1; sec=$2; shift 2; while [ $# -gt 0 ]; do nice -n 10 $G/grow $1 $2 $kind $sec $S > $R/${kind}_$1_$2.txt; shift 2; done; }
[ -s $R/convex_24_24.txt ] || fwd convex 480 24 24
[ -s $R/convex_right_right.txt ] || fwd convex 240 right right
fwd convex 240 three three  line line
fwd convex 150 three 24  line 24  V 24
fwd concave 20 V V  24 24  three three  line line  right right  line three  three line  24 line  line 24  24 three  three 24  V 24  24 V  V line  line V  V three  three V  48 48  48 V  V 48  48 24  24 48  48 three  three 48  48 line  line 48
fwd convex 60 V V  24 three  24 V  24 line  three line  line three  three V  line V  V three  V line  48 24
fwd convex 30 24 48  48 48  48 V  V 48  48 three  three 48  48 line  line 48
S=202; fwd2(){ nice -n 10 $G/grow $1 $2 convex $3 $S > $R/convex_$1_$2_seed$S.txt; }
EXTRA=700 fwd2 24 24 240; fwd2 three three 200; fwd2 line line 200; fwd2 right right 200; fwd2 line 24 200; fwd2 V V 200; S=5; fwd2 V V 90
