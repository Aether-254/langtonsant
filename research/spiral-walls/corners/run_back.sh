#!/bin/bash
# exhaustive backward searches (m = 1): ./run_back.sh DIRECTORY_WITH_BINARIES [STATECAP]; about 2 GB of memory
G=$1; C=${2:-6000000}; ulimit -v 3000000
b(){ A=$1; B=$2; K=$3; shift 3; for w in $*; do nice -n 10 $G/back $A $B $K ${w/,/ } $C; done; }
b V V concave 3,10 4,8            # control: must find the known 27-step corner
b three three concave 3,10 4,8
b right right concave 3,10 4,8
b right right convex 3,16 4,12 5,9 6,6
b three three convex 3,16 4,12 5,8 6,6
b 24 three convex 3,16 4,12 5,8 6,6
b line line convex 3,16 4,12 5,8 6,6
b three line convex 9,8 10,6 11,5 12,4
b line three convex 9,8 9,5 10,4
b line 24 convex 9,8 9,5 10,4
b line line concave 3,12 4,8 5,6
b line three concave 9,8 10,4
b three line concave 9,8 10,4
b 24 line concave 9,8 10,4
b three 24 concave 3,10 4,8
# smaller windows, chosen so that most of them finish
b three three convex 3,14 4,10 5,7 7,5
b right right convex 3,13 4,10 5,7 6,5
b 24 three convex 3,14 4,10 5,7 6,5 7,4
b line line convex 3,14 4,10 5,7 6,5 7,4
b three line convex 10,5 13,3
b line three convex 9,4 10,3 11,3 12,2
b line 24 convex 9,4 10,3 11,3 12,2
b line line concave 5,5 6,4
b line three concave 9,4 10,3
b three line concave 9,4 10,3
b 24 line concave 9,4 10,3
